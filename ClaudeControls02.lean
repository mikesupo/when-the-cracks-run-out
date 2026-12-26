import Hundred
/-! Claude Review 02 controls for "How Many Objects Does One Lock Need?", private review 02.
    Statement-level checks on top of Astra's modules. Lean 4.19.0, Std only. -/
namespace Cracks.Fixed.ClaudeControls02
open Cracks Cracks.Fixed

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

/-- The length bound in six_bound cannot be raised to seven: the D = 100 pair of
    jump100 has seven jobs and gap 54 > 48. -/
theorem seven_breaks :
    ¬ ∀ a b : List Job, Same a b → InRange 100 a → InRange 100 b → a.length ≤ 7 →
      delta a b 100 ≤ 48 := by
  intro h
  obtain ⟨_, la, _, p, ra, rb, _, _, d⟩ := jump100
  have := h a100 b100 p ra rb (by omega)
  omega

/-- The even-target six-job example at D = 100, computed directly by the kernel
    (no use of pair_values or grow): reserves 50 and 98, gap 48 = (100-3)/2. -/
theorem even100_direct :
    reserve (pad 100 (left3 100 49) 3) 1 100 = 50 ∧
    reserve (pad 100 (right3 100 49) 3) 1 100 = 98 ∧
    (pad 100 (left3 100 49) 3).length = 6 := by
  decide

/-- Same check at D = 7 and D = 8 for every padding n = 0..3 (3 to 6 jobs). -/
theorem small_even_odd_direct :
    (∀ n : Fin 4, delta (pad 7 (left3 7 3) n.val) (pad 7 (right3 7 3) n.val) 7 = 2) ∧
    (∀ n : Fin 4, delta (pad 8 (left3 8 3) n.val) (pad 8 (right3 8 3) n.val) 8 = 2) := by
  decide

/-- At D = 3 and D = 4 the two witness pools are the same pool in another order,
    so the gap 0 = (D-3)/2 is attained trivially. -/
theorem tiny_targets :
    (left3 3 1).Perm (right3 3 1) ∧ (left3 4 1).Perm (right3 4 1) := by
  decide

/-- Odd targets: the bound is attained with equality D = 2G + 3, so the
    conclusion D >= 2G+3 of Section 3 cannot be strengthened. -/
theorem odd_tight (m : Nat) (hm : 1 ≤ m) :
    ∃ a b : List Job, Same a b ∧ InRange (2*m+1) a ∧ InRange (2*m+1) b ∧
      a.length = 3 ∧ 2 * delta a b (2*m+1) + 3 = 2*m+1 := by
  obtain ⟨_, a, b, p, ra, rb, la, _, d⟩ := exact_six (2*m+1) 3 (by omega) (by omega) (by omega)
  exact ⟨a, b, p, ra, rb, la, by omega⟩

#print axioms seven_breaks
#print axioms even100_direct
#print axioms small_even_odd_direct
#print axioms tiny_targets
#print axioms odd_tight
end Cracks.Fixed.ClaudeControls02
