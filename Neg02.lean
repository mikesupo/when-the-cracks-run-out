import Three
open Cracks Cracks.Fixed
-- Deliberately wrong: Theorem C with d-4 in place of d-3. Must fail.
theorem bad (d : Nat) (hd : 4 ≤ d) :
    reserve (restB d) 0 d - reserve (restA d) 0 d ≤ d - 4 := by
  have := after_three d hd; omega
