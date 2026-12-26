When the Cracks Run Out | Open preprint 1.1 | 26 December 2026
Michael S. Moniz | Solo Artificial Intelligence Laboratory

Manuscript.txt corresponds to the companion PDF, pages 1 through 15.
The published version 1.0 remains at https://doi.org/10.5281/zenodo.25508179.
That identifier belongs to the earlier version.

Reproducing the proofs and finite checks
Run python verify.py with Lean 4.19.0 on PATH, or supply the path to the
Lean 4.19.0 executable as the sole argument. Use Python 3.10 or later.
Only the standard libraries are needed. The verifier builds 29 modules in
a new temporary directory, audits 27 selected statements, runs five Python
checks and requires seven deliberately incorrect files to fail. Two of
the selected reports use no axioms. The other 25 use only a subset of
propext, Classical.choice and Quot.sound. Replay11.txt records the local
Windows run. The platform string may vary.

The integrated draft reviewed by Claude contained 28 modules, 26 selected
reports, four Python checks and six negative controls. Its Lean sources are
unchanged here. Version 1.1 adds ClaudeControls11.lean, check11_claude.py and
Neg07.lean from that review. The revised verifier runs all three.
The manuscript incorporates editorial clarifications and references [12]
and [13]. The mathematical claims of the reviewed draft remain unchanged.

Guide to the manuscript
1-7   Original model, construction and interpretation. Cracks, Endpoints,
      Review, Growth, Bounds, Limits, Scope, Alert and Methods are the nine
      original modules. The compression experiments are described below.
8     Fixed size, exact_six, jump100 and minimum7. Hundred checks the
      100-block example. Seven treats the earlier 51-block example.
      ClaudeControls11.range_needed tests the boundary using page 2.
9-10  CutCount, Frame, Tails and FixedSize. See threshold and ceiling_fixed.
11-12 Units, Weight, Edges, NoBig, Slice, SixBound and SharpSix.
      six_bound is the universal inequality. exact_six adds attainment.
13    Known and Three. known_bound is ordered. Exchange the pools to
      obtain an absolute difference. sharp_known gives the family.
14    FixedSize and TenShape. See attainable, Frame.shape and ten_shape.
15    Evidence, contributions and linked references.

The first two fixed-size reviews supplied ClaudeControls, ClaudeControls02,
Neg01 through Neg06, check_fsv_claude.py and check02_claude.py. Some
section numbers refer to those notes. Step II on page 12 is formally proved.
The sample in check02_claude.py did not encounter its H = 0 premise.
The finite checks supplement the proofs. They do not establish priority.

Original experiments
Run these separately from the extracted directory. The five programs and
their output match version 1.0, allowing for line endings. This replay used
Node.js 24.22.3. No npm packages are needed.
  node compare.cjs     compare.log
  node trial.cjs       trial.log
  node check.cjs       check.log
  node arena.cjs       arena.log
  node growth.cjs      growthcheck.log
Each left-hand command prints to the terminal. The right-hand filename
identifies the expected output. See compare.log for 4,805,031 decisions
and growthcheck.log for the 184 synthetic trials. These experiments use
known output sizes and bookkeeping outside the pool.

Reuse and integrity
The paper and Manuscript.txt use CC BY-NC-SA 4.0.
https://creativecommons.org/licenses/by-nc-sa/4.0/
The verification code and logs use Apache 2.0. See LICENSE and NOTICE.
References to draft reviews in code comments give provenance. The private
correspondence is excluded. This AI-assisted preprint has not undergone
external peer review. SHA256SUMS.txt covers every other archive entry.
