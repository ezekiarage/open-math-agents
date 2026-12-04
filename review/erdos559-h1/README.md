# Erdős 559 cycle-embedding proofs

[`CycleCountingPartition.lean`](source/CycleCountingPartition.lean) reduces the cycle-embedding hypothesis of the [nested H2 reduction](../../reductions/Erdos559.erdos_559.variants.draganic_petrova.R2.H2.R2.lean) to `FixedPartitionLowerRegularCountingInput`. The reduction combines the long-cycle construction with the short-cycle partition and subset union bounds. The remaining input is the exponential short-cycle embedding estimate for a fixed equal partition of the vertices and lower-regular consecutive pairs. The supplemental files give checked exposure, counting, deletion, two-density, and overlap estimates toward that input. The [Lean audit](lean-check.txt) records 167 declarations across the 53 source files.

## Replay the local checks

Use Lean 4.33.1 and a writable [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures) at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache installed. From the companion branch's repository root, run the project checker to prepare the reduction modules, then build the nested import and replay the proof audits.

```sh
export OMA_FC=/absolute/path/to/formal-conjectures
repo=$(pwd)
tools/check.sh reductions/Erdos559.erdos_559.variants.draganic_petrova.R2.H2.R2.lean /tmp/erdos559-h2-verdict.json
cd "$OMA_FC"
lake build OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2
lake env python3 "$repo/review/erdos559-h1/check.py"
```

The replay compiles the review sources into a temporary directory, then compares each Lean axiom report with the saved audit. The nested hypotheses remain proof obligations.
