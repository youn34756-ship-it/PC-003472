# PC-3472 · A strict bound for both spins of a vacuum black lens

For the [four-rod problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3472) with nonzero integer n, the two dimensionless angular momenta obey

    |j₁| + |j₂| < √(1 + 1/|n|).

The argument allows a conical defect on the inner axis. Both finite rods have positive length. It requires neither balance nor a choice of sign for either spin or n. A collapsed horizon is outside this statement.

## What to check

1. [Proof and source equations](submission/Proof.md). The geometric input is the necessary rod system of Lucietti and Tomlinson, [arXiv:2008.12761](https://arxiv.org/pdf/2008.12761) and [arXiv:2012.00381](https://arxiv.org/pdf/2012.00381). The section on joins derives the transition order from continuity. Only the forward implication from spacetime to rod data is used.
2. [Rod.System](submission/Endpoint.lean) states the finite input, including symmetry and the pole signs. The [matrix calculation](submission/Matrix.lean) and [reduction](submission/Reduce.lean) turn it into a scalar problem. A [quadratic root estimate](submission/Roots.lean) and [spin estimate](submission/Diamond.lean) give the strict inequality.
3. [Lens.pc3472](submission/PC3472.lean) is the final Lean theorem. FourRod includes the existence of these necessary data with the correct mass normalization. Lean verifies the entire implication from these data. The derivation from the Einstein equations is cited physics. The [symbolic checks](translation.py) independently test the translation of the endpoint matrices.
4. [Work log](log.md) and [selected technical calls and outputs](trace/tools.jsonl) document the development. The early experiments in the trace include failed approaches.

## Reproduce

Use Bash and elan with the pinned Lean 4.35.0 toolchain. From the repository root run

    lake exe cache get
    lake env bash check.sh

The second command compiles all twelve files in a fresh temporary directory, prints axiom dependencies and replays the project declarations using Lean.Replay. [Local output](check_output.txt) starts with the Mathlib revision from the manifest. The two builds used locally available copies of the pinned dependencies. The replay driver is reused from our PC-2091 work. It is a separate executable and is never imported by the proof. The official task has no checker and requires expert review.

For the optional symbolic cross-check, run the following with Python 3 and SymPy 1.14.0, with assertions enabled.

    python3 translation.py

The twelve checks are exact rational-function identities. Numerical scans play no role in the result.
