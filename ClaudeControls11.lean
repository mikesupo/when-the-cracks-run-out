import Hundred
import Limits
/-! Claude review of the Cracks v1.1 integrated draft: one statement-level control.
    Lean 4.19.0, Std only. Compiles against the 28 modules of the draft unchanged. -/
namespace Cracks.Fixed.ClaudeControls11
open Cracks Cracks.Fixed

/-- The range condition of Theorem 3 (page 8) cannot be dropped. The four-job pools of
    page 2 (target 2m) match, have four jobs, and their gap m-1 exceeds (2m-3)/2 by one.
    They use a workspace and a gain equal to the target, so they are not InRange. -/
theorem range_needed (m : Nat) (hm : 2 ≤ m) :
    Same (fourA m) (fourB m) ∧ (fourA m).length = 4 ∧
    delta (fourA m) (fourB m) (2*m) = m - 1 ∧
    delta (fourA m) (fourB m) (2*m) = (2*m - 3)/2 + 1 ∧
    ¬ InRange (2*m) (fourA m) ∧ ¬ InRange (2*m) (fourB m) := by
  have h := four_exact m hm
  refine ⟨four_match m, rfl, ?_, ?_, ?_, ?_⟩
  · unfold delta; omega
  · unfold delta; omega
  · intro r
    have := (r ⟨2*m, 1, 0⟩ (by simp [fourA, poolA])).2.2.1
    exact Nat.lt_irrefl _ this
  · intro r
    have := (r ⟨1, 2*m, 0⟩ (by simp [fourB, poolB])).2.2.2.2
    exact Nat.lt_irrefl _ this

#print axioms range_needed
end Cracks.Fixed.ClaudeControls11
