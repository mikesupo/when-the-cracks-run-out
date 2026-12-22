WHEN THE CRACKS RUN OUT  |  Verification 1.0  |  21 December 2026
Michael S. Moniz  |  Solo Artificial Intelligence Laboratory
Open preprint. ORCID https://orcid.org/0009-0002-7869-5183

What to check first

Can the difference between the reserves exceed half of the common target
if every aggregate measurement in the note matches? For p >= 1, take
n = 4p, h = n+1. Pages 5 and 6 of the note give two pools with identical
intact feasibility for all starting balances and targets. The one-lock
reserve gap divided by the designated target is at least p/(p+1) and
strictly less than one. Each pool has 12p+2 jobs, as follows by counting the
rows. Both workspace and saving are positive and strictly below the
target. Source sizes can be larger. The construction assumes zero drain.

The same separation holds after an observer learns the size of the one
locked source. It has size 1+T in both pools, with no size ties at 1+T.
For the 100-block example h=14, n=5 and T=85, giving 1 versus 66 blocks.
The observer sees the three original lists and that size. The scheduler
knows the actual surviving jobs when it chooses a schedule.

Reproduction

Use Lean 4.19.0, Std only, and Node.js 24.22.3. No packages required.
In a fresh extraction, first verify SHA256SUMS.txt. It lists all other
files. For example, on Linux run sha256sum -c SHA256SUMS.txt.
In PowerShell set $env:LEAN_PATH=(Get-Location).Path
In a POSIX shell use export LEAN_PATH="$PWD"
Then run these commands in order in the extracted directory.

  lean -o Cracks.olean Cracks.lean
  lean -o Endpoints.olean Endpoints.lean
  lean -o Review.olean Review.lean
  lean -o Growth.olean Growth.lean
  lean -o Bounds.olean Bounds.lean
  lean -o Limits.olean Limits.lean
  lean -o Scope.olean Scope.lean
  lean Alert.lean
  lean Methods.lean
  node compare.cjs
  node trial.cjs
  node check.cjs
  node arena.cjs
  node growth.cjs

Compare stdout with lean.log, endpoints.log, review.log, growth.log,
bounds.log, limits.log, scope.log, alert.log, methods.log, compare.log,
trial.log, check.log, arena.log and growthcheck.log, respectively.
Ignore an initial UTF-8 byte order mark and line ending differences.

Guide to the proofs

  Cracks.lean       Reach, cut_iff, Remains, robust_iff, reserve.
                    The scheduler may skip a job or stop at the target.
                    The loss set is fixed before the schedule is chosen.
  Endpoints.lean    endpoint_test, endpoint_invariance, three-job proofs.
  Review.lean       Links between the two tests and the two-job result.
                    specific_lock concerns the earlier 17-block example.
  Growth.lean       Four jobs and matching lists for the growing family.
                    Same means three permutations with multiplicities.
  Bounds.lean       ladderA_iff and ladderB_iff for the exact thresholds.
  Limits.lean       four_exact, ladder_exact, ceiling, example100.
  Scope.lean        main_result includes the size bounds, intact agreement
                    and the normalized inequality with integer products.
  Alert.lean        same_alert certifies the two unique locked occurrences
                    and exact feasibility thresholds after their removal.
  Methods.lean      scaled and top_k. The latter assumes any permutation
                    in nonincreasing credit order. It does not verify a
                    particular sorting implementation.

In the family proofs l denotes the manuscript's h, pt l i is u(i), and
ladderA and ladderB store the triples in reverse index order. List order
does not constrain a schedule. The supremum statement on paper follows
from the quantified inequalities. There is no real-analysis dependency.

Computational checks

compare.cjs and check.cjs exercise the original finite grids. trial.cjs
and arena.cjs include earlier examples and synthetic byte tests.
growth.cjs computes least starts by conditioning on the last job of every
subset, without calling the cut formula. It compares maximum thresholds
and intact thresholds for 127 four-job pairs and 50 growing pairs.
The 2,470 cases count the intact and each single-lock subproblem for
each pool. It also checks that the unique 1+T lock achieves each stated
threshold in the 50 growing pairs. It runs byte trials at D=16 and 100
using synthetic run-length data, a bounded payload arena and known
output sizes. Bookkeeping and verification run outside the arena.
Lean verifies the discrete model. No production memory manager, GPU,
live LLM workload, concurrency or Internet adoption process is modeled.

Version history and credit

Michael S. Moniz posed the research question. Neon read an early draft.
Claude supplied the four-job construction in Review 01 of v0.3.
ChatGPT assisted with the growing family, drafting, proofs and tests.
Claude's Review 02 checked the v0.4 text and verification archive,
including all nine Lean modules. Its report gives a successful Linux
replay and no mathematical correction. It requested a static tomography
citation. These are AI-assisted checks. No journal review is implied.

The nine Lean files, five Node programs and fourteen logs are identical
to the reviewed v0.4 files. Version 1.0 adds license files and updates the
guide and manifest. Earlier version numbers in comments identify the
origin of each module. Code and mathematical statements are unchanged.
The v0.5 text clarifies the scope, count, boundary case, examples and
prior work. The bibliography now cites static discrete tomography and
integer line sums. It separates the known scheduling algorithms and
matching-list constructions from the extremal reserve question.
Priority is unresolved.

The parameter count, equality case in the chosen lower bound and
expository examples follow by arithmetic in the manuscript. The Lean
claims are scoped to the discrete model and the statements named above.
The reviewer correspondence and working notes are private and omitted.

Release and reuse

The paper and its plain text use CC BY-NC-SA 4.0.
https://creativecommons.org/licenses/by-nc-sa/4.0/

The verification files in this ZIP use the Apache License, Version 2.0.
See LICENSE and NOTICE. Michael S. Moniz, 2026.
