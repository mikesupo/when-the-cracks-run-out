# When the Cracks Run Out

*The cost of one unavailable operation*  
[Michael S. Moniz](https://orcid.org/0009-0002-7869-5183) · Solo Artificial Intelligence Laboratory · 26 December 2026

[Read the paper](SAIL_When_the_Cracks_Run_Out_v1_1.pdf) · [Plain text](SAIL_When_the_Cracks_Run_Out_v1_1.txt) · [Original v1.0 DOI](https://doi.org/10.5281/zenodo.25508179) · [Proof archive](SAIL_When_the_Cracks_Run_Out_Proofs_v1_1.zip)

Two pools of 17 objects have the same lists of source sizes, workspaces and savings. They can reach exactly the same targets from every starting balance when all objects are available. What if the only 86-block source in each pool is locked?

| Minimum free blocks needed to reach 100 | Pool A | Pool B |
| --- | ---: | ---: |
| All objects available | 1 | 1 |
| Only the 86-block source locked | 1 | 66 |

Pool B loses the job that turns a single free block into 86. From a start of 65, all remaining early jobs together can only reach 84. Starting with 66 gets the pool to 85, enough to run one more job and reach 100.

Theorem 1 proves that the gap as a fraction of the target can approach one as the number of jobs grows. Theorem 2 gives an exact recovery test based on two lists of endpoints. The paper also gives a reserve formula for up to k unavailable jobs. The scheduler sees the surviving jobs before choosing an order.

## What changes at seven objects?

Version 1.1 adds pages 8–14. With zero drain and integer workspaces and gains from 1 to D − 1, the largest possible difference between the two worst-case starting reserves is floor((D − 3)/2) for each pool size from three through six and D ≥ 3. At D = 100 this is 48. Seven objects can give 54. The maximum at seven remains open.

The order of the comparison matters. With just three objects and a specified unique source locked, one example needs 1 versus 98 blocks. Taking each pool’s worst lock separately gives 97 versus 98 for the same pair.

## Reproduce the results

Use Lean 4.19.0 with Std, Python 3.10+ and Node.js 24.22.3. Run **python verify.py** from the repository root or unpack the proof ZIP and run it there. See the [guide](README.txt) for the five separate Node.js checks. [Replay11.txt](Replay11.txt) records the clean build, 27 selected axiom reports, finite checks and seven negative controls. The original per-module logs remain available for comparison.

| Result | Lean source |
| --- | --- |
| The gap can approach the entire target | [Scope](Scope.lean) |
| Intact recovery test | [Endpoints](Endpoints.lean) |
| Exact maximum for three through six, first crossing at seven | [SharpSix](SharpSix.lean), [SixBound](SixBound.lean), [Seven](Seven.lean), [Hundred](Hundred.lean) |
| Necessary job count and general construction | [FixedSize](FixedSize.lean) |
| Specified source lock | [Known](Known.lean), [Three](Three.lean) |

The model uses optional independent jobs in one sequential pool. The compression trials are synthetic. This AI-assisted preprint has not undergone external peer review. See page 15 for contributions. Historical priority remains open.

## Citation and licenses

Moniz, M. S. (2026). *When the Cracks Run Out: The Cost of One Unavailable Operation* (Version 1.1). [Release and files](https://github.com/mikesupo/when-the-cracks-run-out/releases/tag/v1.1).

[Interactive example](https://suposystem.ai/research/when-the-cracks-run-out/) · [Version 1.0](https://github.com/mikesupo/when-the-cracks-run-out/releases/tag/v1.0)

Copyright 2026 Michael S. Moniz. The manuscript and its plain text use [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). The verification code, logs and build configuration use the [Apache License 2.0](LICENSE).
