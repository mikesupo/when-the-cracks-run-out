import Hundred
open Cracks Cracks.Fixed
-- Expected to FAIL: the D = 100 six-job gap is 48, not 49.
set_option maxRecDepth 8000 in
theorem neg05 : delta (pad 100 (left3 100 49) 3) (pad 100 (right3 100 49) 3) 100 = 49 := by
  decide
