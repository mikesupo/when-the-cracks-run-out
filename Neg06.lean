import Hundred
open Cracks Cracks.Fixed
-- Expected to FAIL: the bound (d-3)/2 cannot be lowered to (d-4)/2.
theorem neg06 (d : Nat) (hd : 3 ≤ d) : ∀ a b : List Job, Same a b → InRange d a →
    InRange d b → a.length ≤ 6 → delta a b d ≤ (d-4)/2 := by
  intro a b p ha hb n
  have := six_bound p ha hb n
  omega
