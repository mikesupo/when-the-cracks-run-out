import Three
open Cracks Cracks.Fixed
-- Deliberately wrong: one gain of the seven-job B pool changed from 15 to 16. Must fail.
def sevenB' : List Job :=
  [⟨1,43,0⟩,⟨15,1,0⟩,⟨29,1,0⟩,⟨43,8,0⟩,⟨50,22,0⟩,⟨50,15,0⟩,⟨43,16,0⟩]
theorem bad : Same sevenA sevenB' := by
  unfold Same
  exact ⟨by decide, by decide, by decide⟩
