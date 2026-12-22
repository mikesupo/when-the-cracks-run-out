# When the Cracks Run Out

*The cost of one unavailable operation*  
[Michael S. Moniz](https://orcid.org/0009-0002-7869-5183) · Solo Artificial Intelligence Laboratory · 21 December 2026

[Read the paper](SAIL_When_the_Cracks_Run_Out_v1_0.pdf) · [Plain text](SAIL_When_the_Cracks_Run_Out_v1_0.txt) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25508179) · [Proof archive](SAIL_When_the_Cracks_Run_Out_Proofs_v1_0.zip)

Two pools of 17 objects have the same lists of source sizes, workspaces and savings. They can reach exactly the same targets from every starting balance when all objects are available. What if the only 86-block source in each pool is locked?

| Minimum free blocks needed to reach 100 | Pool A | Pool B |
| --- | ---: | ---: |
| All objects available | 1 | 1 |
| Only the 86-block source locked | 1 | 66 |

Pool B loses the job that turns a single free block into 86. From a start of 65, all remaining early jobs together can only reach 84. Starting with 66 gets the pool to 85, enough to run one more job and reach 100.

Theorem 1 proves that the gap as a fraction of the target can approach one as the number of jobs grows. Theorem 2 gives an exact recovery test based on two lists of endpoints. The paper also gives a reserve formula for up to k unavailable jobs. The scheduler sees the surviving jobs before choosing an order.

## Reproduce the results

Use Lean 4.19.0 with Std and Node.js 24.22.3. The [reproduction guide](README.txt) lists the commands in dependency order. Run the commands from the repository root or unpack the ZIP into an empty directory. Every file in the ZIP also appears here with identical bytes. The manifest covers the other 31 files in the ZIP.

- [Scope.lean](Scope.lean) contains the main statement. [Alert.lean](Alert.lean) treats the unique locked source.
- [Endpoints.lean](Endpoints.lean) proves the intact criterion. [Cracks.lean](Cracks.lean) defines reachability and robust recovery.
- [Methods.lean](Methods.lean) covers scaling and the rule for dropping the largest credits from a sorted list.

The discrete model has independent optional jobs in a single sequential pool. The compression trials are synthetic. This AI-assisted preprint has not undergone human peer review. Page 8 gives credit and scope. Historical priority remains open.

## Citation and licenses

Moniz, M. S. (2026). *When the Cracks Run Out: The Cost of One Unavailable Operation* (Version 1.0). Zenodo. https://doi.org/10.5281/zenodo.25508179

Copyright 2026 Michael S. Moniz. The manuscript and its plain text use [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). The verification archive, source files and build configuration use the [Apache License 2.0](LICENSE).
