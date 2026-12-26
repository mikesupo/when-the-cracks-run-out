import TenShape
namespace Cracks.Fixed
open Classical
variable {a : List Job} {b : Job} {bs : List Job} {d x r z M g Q : Nat}

def a100 : List Job :=
  [⟨1,29,0⟩,⟨29,29,0⟩,⟨57,85,0⟩,⟨85,1,0⟩,⟨99,1,0⟩,⟨99,15,0⟩,⟨85,43,0⟩]
def b100 : List Job :=
  [⟨1,85,0⟩,⟨29,1,0⟩,⟨57,1,0⟩,⟨85,15,0⟩,⟨99,43,0⟩,⟨99,29,0⟩,⟨85,29,0⟩]

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

/-- D=100 specialization of family O3 in Claude Review 01. -/
theorem jump100 :
    (∀ a b : List Job, Same a b → InRange 100 a → InRange 100 b → a.length ≤ 6 →
      delta a b 100 ≤ 48) ∧
    a100.length = 7 ∧ b100.length = 7 ∧ Same a100 b100 ∧
    InRange 100 a100 ∧ InRange 100 b100 ∧
    reserve a100 1 100 = 29 ∧ reserve b100 1 100 = 83 ∧ delta a100 b100 100 = 54 := by
  refine ⟨fun _ _ p ha hb n => six_bound p ha hb n, rfl,rfl,⟨by decide,by decide,by decide⟩,
    ?_,?_,?_⟩
  · simp [a100,InRange]
  · simp [b100,InRange]
  · decide

#print axioms jump100
end Cracks.Fixed
