import Three
open Cracks Cracks.Fixed
set_option maxRecDepth 6000
-- Deliberately wrong: A's robust reserve is 15, not 14. Must fail.
example : reserve sevenA 1 51 = 14 := by decide
