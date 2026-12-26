import Hundred
import Limits
open Cracks Cracks.Fixed
-- Expected to FAIL: without the range condition the four-job pools at D = 100 have gap 49 > 48.
theorem neg07 : delta (fourA 50) (fourB 50) 100 ≤ 48 := by
  have h := four_exact 50 (by decide)
  unfold delta
  omega
