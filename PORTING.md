# Changes for Lean 4.36.0

The project moved from Lean 4.34.1 and its matching mathlib to Lean and mathlib 4.36.0. Git revisions appear in [lake-manifest.json](lake-manifest.json). The declarations in Solution, Corollary, Challenge and RegistrySolution are byte-for-byte unchanged from the 4.34.1 comparison draft.

## Project files

- SquareLocal uses the current name of the strong induction case.
- SquareCheck writes each large candidate factorial as a balanced sum of shifted parts. Splitting numerals into blocks of at most 8,192 bits makes decimal export faster. The recursive sweep checks the same two strict inequalities and the same factorial transitions starting from 8!. The statements, endpoints and all 96 generated files are unchanged.
- Audit checks both comparison aliases as well as the original statements. The build includes all 927 modules. The review scripts support dependency inspection, comparison of independent exports, and kernel replay.

## Upstream sources

The base is the OAI directory distributed with Alex Berish’s [version 1.0.0](https://doi.org/10.5281/zenodo.25234335). Of 806 modules, 763 remain byte-for-byte unchanged and 43 have version compatibility edits. Each changed file carries a port comment. Changes include explicit imports, qualified names, type annotations and updated proofs for revised APIs. Inspect the [unified diff](review/port.diff) for all OAI edits, including the changes to tactics.

- `OAI/NumberTheory/ABC/Witt/Basic.lean`
- `OAI/NumberTheory/Beal/Bose/Measure.lean`
- `OAI/NumberTheory/Beal/Bose/Newton.lean`
- `OAI/NumberTheory/Beal/Calibration/MoveCosts.lean`
- `OAI/NumberTheory/Beal/Cone/Batch.lean`
- `OAI/NumberTheory/Beal/Cone/Geometry.lean`
- `OAI/NumberTheory/Beal/Degree/Interpolation.lean`
- `OAI/NumberTheory/Beal/Degree/Multinomial.lean`
- `OAI/NumberTheory/Beal/Frobenius.lean`
- `OAI/NumberTheory/Beal/Jets/Cast.lean`
- `OAI/NumberTheory/Beal/Jets/FontaineWitt.lean`
- `OAI/NumberTheory/Beal/Jets/Valuation.lean`
- `OAI/NumberTheory/Beal/PrimeEstimate/Disk.lean`
- `OAI/NumberTheory/Beal/PrimeEstimate/Laplace.lean`
- `OAI/NumberTheory/Beal/PrimeEstimate/Right.lean`
- `OAI/NumberTheory/Beal/Profile/RasterInterpolation.lean`
- `OAI/NumberTheory/Beal/Segre/Grid.lean`
- `OAI/NumberTheory/Beal/Width/Shape.lean`
- `OAI/NumberTheory/Beal/Width/Sphere.lean`
- `OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Admissible.lean`
- `OAI/NumberTheory/Transcendence/Arith/Gauge/Exact.lean`
- `OAI/NumberTheory/Transcendence/Arith/Gauge/Minkowski.lean`
- `OAI/NumberTheory/Transcendence/Arith/Geometry/Count.lean`
- `OAI/NumberTheory/Transcendence/Arith/Geometry/Lattice.lean`
- `OAI/NumberTheory/Transcendence/Arith/Local/Adic.lean`
- `OAI/NumberTheory/Transcendence/Arith/Local/Basic.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Infinity.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Value.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/PiKronecker.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/Cube/Geodesic.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Boundary.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Basic.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Tensor.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Operator.lean`
- `OAI/NumberTheory/Transcendence/Shared/Batcher.lean`
- `OAI/NumberTheory/Transcendence/Shared/Compound.lean`
- `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean`
- `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Rigidity.lean`
- `OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean`
- `OAI/NumberTheory/Transcendence/Tensor/Tropical/Object.lean`
