# Factorial separation in Lean 4

[Read the pseudonymous PDF](Factorial_Separation_v2.pdf). The reading copy credits C. T. Terrapin. Its source links open the current branch. The printed commit identifier records the version used for verification. Its checksum is in [READING_COPY_SHA256SUMS.txt](READING_COPY_SHA256SUMS.txt).

**Theorem.** For every integer n ≥ 8 and integers m, k ≥ 2, the absolute difference |n! − mᵏ| is strictly greater than n.

**Corollary.** For nonnegative integers n and m, the equation n! + 1 = m² holds exactly for (4, 5), (5, 11) and (7, 71).

The main declaration in [Solution.lean](Solution.lean) is

```lean
theorem factorial_separation (n m k : ℕ) (hn : 8 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ) ^ k| :=
  Separation.of_height Separation.signed_height n m k hn hk
```

The enclosing namespace is `Arxiv.«2610.25661»`. The type matches the [Formal Conjectures question](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB2610.25661%C2%BB/FactorialSeparation/). The project has no import of the question or its proof stub. The underlying argument works even for bases 0 and 1. The statement keeps the base hypothesis to match the question exactly.

[Corollary.lean](Corollary.lean) proves `Separation.brocard_pairs` from this theorem, including the cases n = 0 and n = 1. It does not import Berish's final classification.

## Check the statements

The [comparison template](Challenge.lean) and the [proof entry points](RegistrySolution.lean) declare the same two propositions. The template alone has two intentional `sorry` bodies. Its imports contain only elementary mathlib material. The proved declarations live in a separate module and depend on neither template body. The [comparison configuration](comparator.json) permits just `propext`, `Quot.sound` and `Classical.choice`.

## Reproduce the verification

Start in a fresh copy of the repository on 64-bit Linux with [elan](https://github.com/leanprover/elan), Git, Bash and Python 3.9 or newer. Allow several gigabytes of disk space for Lean, mathlib, build products and exported terms. From this directory run

```bash
bash verify.sh
```

The script verifies the file hashes and downloads the mathlib cache for the imports used here. It compiles the 927 modules, prints the target types and axiom lists, and checks which declarations the proofs use. It exports the template and solution separately, runs Lake’s statement and axiom comparison functions, then checks the exported solution with Lean’s kernel. The default is two compilation jobs. Use `JOBS=1 bash verify.sh` to limit memory. Export and kernel checking can take a long time without any output.

After the build, the following optional command replays the proofs directly from the compiled modules in a new Lean kernel environment.

```bash
lake env lean -j1 --run review/Replay.lean
```

To run the full sandboxed comparison on a compatible Linux installation with Bubblewrap and a clean checkout, use `lake comparator --config comparator.json`. See the [submission instructions](https://palomar-registry.org/how-to-submit) for the separate hosted process.

## Follow the proof

1. [Shift.lean](Shift.lean) rules out equality with a perfect power by finding a prime with exponent one in n!. If d is a nonzero distance at most n, then d divides n! and the nearby power. Either d is prime in (n/2, n], or it is coprime to the remaining factor of the power, so d is itself a power of the same exponent.
2. [Assembly.lean](Assembly.lean) reduces k to a prime factor q. Each branch excludes both signs of the displacement. The cutoffs below belong to the formal proof.
3. [Height.lean](Height.lean) proves `Separation.signed_height` using the spectral inequality and cyclic comparison. [Conditional.lean](Conditional.lean) proves the implication from that estimate. [Solution.lean](Solution.lean) applies the implication to the proved estimate. No conjectural height input remains.
4. [Audit.lean](Audit.lean) restates the target by type with Nat and Int written out, checks the axiom sets and verifies 7! + 1 = 71². The subtraction is performed in the integers.

| Exponent | Finite range | Finite proof | Infinite range |
| --- | --- | --- | --- |
| q = 2 | 8 ≤ n < 49,152 | SquareCheck, SquareWindows, SquareSmall | SquareLocal, SquareLarge |
| q = 3 | 8 ≤ n < 131,072 | CubePrime, CubePower | CubeLarge |
| prime q ≥ 5 | 8 ≤ n < 2,048 | PrimeSmallCore, PrimeSmall, HighSmall | PrimeLarge |

For squares, [SquareLocal.lean](SquareLocal.lean) also excludes prime shifts at every index under consideration. The square computation checks both strict inequalities around every factorial in 96 contiguous batches. Each batch contains four subintervals. The kernel checks the factorial transitions starting with 8! and the inequalities for each proposed bracket. The candidate square root and factorial literals do not have to be trusted. Running [review/generate_windows.py](review/generate_windows.py) in a separate empty directory reproduces the 96 files and SquareSmall.lean from their endpoints alone. This optional script is never called by the proof.

The cubic proof uses a residue sieve for prime distances and factorizations of sums or differences of cubes for cubic distances. The higher-prime proof uses the necessary divisibility by the fifth power of a prime distance, and Euler's theorem with divisors supported on 2, 3 and 7 for power distances. The finite certificates are Lean proofs. No external search output or native evaluation is taken as an axiom.

## Verification record

The two local kernels checked the same solution export. The checks are reproducible from source. No compiled modules or large export files are needed in this repository.

- [Versions](verification/versions.txt) lists the compiler and pinned revisions. [Porting notes](PORTING.md) explain changes for Lean 4.36.0. [Build inventory](verification/build.txt) gives the source hash and warning count for each of the 927 modules at verification time. Since that build, only the credit comments in CubeLarge.lean, HighSmall.lean and SquareLarge.lean have changed in the Lean sources. The current checksums are in [SHA256SUMS](SHA256SUMS).
- [Original question](verification/statement.txt) records the theorem header, reference URL and hash of the retrieved question file. [Axiom audit](verification/audit.txt) shows the dependencies of the result, its corollary and the two public aliases. [Template diagnostics](verification/challenge.txt) apply only to the comparison template.
- [Dependency inspection](verification/dependencies.txt) checks the reachable declarations for unexpected axioms, unsafe declarations and partial declarations. It confirms that all 96 square batches are used.
- [Lean comparison and replay](verification/export.txt) and [independent replay with con-leche](verification/independent.txt) record the two local kernel checks. [Export hashes](verification/export-hashes.txt) identify this run. To repeat the independent check, use the Linux binary, checksum and command in the independent replay log.
- [Offline submission checks](verification/static-checks.txt) cover source requirements, metadata, toolchain compatibility, configuration and Git pins.

The local build used matching dependency sources with local paths. The distributed manifest gives the Git revisions. A fresh network checkout of the pins was outside this run. The host did not support the Bubblewrap sandbox. The comparison used Lake’s matching and axiom functions directly. The separate registry workflow, including its sandboxed checks, has yet to run. There is no independent human referee report.

The formal result gives the strict gap greater than n. It makes no general claim of a gap greater than n² or of any theorem about runs of Legendre symbols.

## Sources and disclosure

C. T. Terrapin is the human project author and responsible maintainer. He selected the problem and directed the work. OpenAI Codex agents developed the argument, generated and debugged the new Lean code, ran the checks and prepared this documentation. There is no claim to priority for the mathematical result or its formalization.

- Valmir Krasniqi, [The Factorial Separation Conjecture](https://arxiv.org/abs/2610.25661), Conjecture 1.1.
- Alex Berish, [A Lean 4 proof of the Brocard–Ramanujan problem (Erdős 398)](https://doi.org/10.5281/zenodo.25234335), and the [signed estimate and weight argument](https://github.com/alex-berish/maths/tree/main/brocard-ramanujan). See [NOTICE](NOTICE) for the precise adaptations.
- OpenAI, [mathematical formalizations](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean). Of the 806 supplied modules from Berish’s distribution, 43 have [compatibility edits](PORTING.md). The axiom audit and replay concern the reachable proof declarations.
- Kika Zen-U Hotta, [The Brocard–Ramanujan Equation and the Separation of Factorials from Perfect Powers](https://hexagonmath.org/2612.02559v1), Theorem 1.2, 15 December 2026. That preprint states the same separation result. It is a reference for mathematical context and is not imported as a proof.
