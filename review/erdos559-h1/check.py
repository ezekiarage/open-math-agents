#!/usr/bin/env python3
"""Rebuild the review sources and compare their Lean axiom reports."""

import os
from pathlib import Path
import re
import subprocess
import tempfile


PACKAGE = Path(__file__).resolve().parent
SOURCE = PACKAGE / "source"
UPSTREAM = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PARENT = "OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(
    r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    re.MULTILINE,
)


def reports(text):
    return [
        (name, {axiom.strip() for axiom in axioms.split(",") if axiom.strip()})
        for name, axioms in AUDIT.findall(text)
    ]


def build_order(sources):
    ordered = {}
    active = set()

    def visit(name):
        if name in ordered:
            return
        if name in active:
            raise SystemExit(f"Cyclic import through {name}")
        active.add(name)
        path = sources[name]
        for dependency in re.findall(r"^import (\S+)$", path.read_text(), re.MULTILINE):
            if dependency in sources:
                visit(dependency)
            elif dependency not in (PARENT, "Mathlib") and not dependency.startswith("Mathlib."):
                raise SystemExit(f"Unresolved import {dependency} in {path.name}")
        active.remove(name)
        ordered[name] = path

    for name in sorted(sources):
        visit(name)
    return ordered.values()


def main():
    lean_path = os.environ.get("LEAN_PATH")
    if not lean_path:
        raise SystemExit("Run this script with lake env from the pinned formal-conjectures checkout.")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if head != UPSTREAM:
        raise SystemExit(f"Expected formal-conjectures at {UPSTREAM}, found {head}")
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not re.search(r"\bversion 4\.33\.1\b", version):
        raise SystemExit(f"Expected Lean 4.33.1, found {version.strip()}")

    imports = [Path(path).resolve() for path in lean_path.split(os.pathsep) if path]
    parent_object = Path(*PARENT.split(".")).with_suffix(".olean")
    if not any((path / parent_object).is_file() for path in imports):
        raise SystemExit(f"Build {PARENT} first. See README.md for the bootstrap commands.")

    sections = re.split(r"^\[([A-Za-z0-9_]+\.lean)\]$", (PACKAGE / "lean-check.txt").read_text(), flags=re.MULTILINE)
    expected = {name: reports(body) for name, body in zip(sections[1::2], sections[2::2])}
    sources = {path.stem: path for path in SOURCE.glob("*.lean")}
    if set(expected) != {source.name for source in sources.values()}:
        raise SystemExit("Source files differ from the audited file list.")

    with tempfile.TemporaryDirectory(prefix="erdos559-h1-") as temp:
        objects = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (objects, *imports))))
        for path in build_order(sources):
            result = subprocess.run(
                ["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-o",
                 str(objects / path.with_suffix(".olean").name), path.name],
                cwd=SOURCE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            audited = reports(result.stdout)
            if result.returncode or not audited or audited != expected[path.name] or any(
                axioms - ALLOWED_AXIOMS for _, axioms in audited
            ):
                print(result.stdout, end="")
                raise SystemExit(f"Lean check or axiom audit failed for {path.name}")
            print(f"{path.name}: {len(audited)} audited declarations", flush=True)
    print(f"Checked {len(sources)} Lean files and {sum(map(len, expected.values()))} declarations.")


if __name__ == "__main__":
    main()
