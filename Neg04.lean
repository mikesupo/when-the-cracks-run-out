import Hundred
open Cracks Cracks.Fixed
-- Expected to FAIL: six_bound does not extend to seven jobs.
theorem neg04 : ∀ a b : List Job, Same a b → InRange 100 a → InRange 100 b →
    a.length ≤ 7 → delta a b 100 ≤ 48 :=
  fun _ _ p ha hb n => six_bound p ha hb n
