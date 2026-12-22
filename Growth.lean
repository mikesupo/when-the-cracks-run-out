import Review

/- When the Cracks Run Out, v0.4 | Michael S. Moniz | S.A.I.L.
   Four jobs: construction credited to Claude Review 01, F3.
   Ladder: a subsequent construction answering the normalized-gap question. -/
namespace Cracks

def fourA (m : Nat) := Job.mk 1 (m-1) 0 :: poolA m
def fourB (m : Nat) := Job.mk 1 (m-1) 0 :: poolB m

def Same (p q : List Job) : Prop :=
  (p.map startAt).Perm (q.map startAt) ∧
  (p.map Job.gain).Perm (q.map Job.gain) ∧
  (p.map endAt).Perm (q.map endAt)

theorem same_intact {p q : List Job} (h : Same p q) (d f : Nat) :
    Reach d f p ↔ Reach d f q := endpoint_invariance d f h.1 h.2.2

theorem four_match (m : Nat) : Same (fourA m) (fourB m) := by
  have h := matched m
  exact ⟨.cons _ (.of_eq h.1), .cons _ h.2.2, .cons _ h.2.1⟩

theorem fourA_iff (m f : Nat) (hm : 2 ≤ m) :
    robust (fourA m) 1 (2*m) f ↔ 1 ≤ f := by
  rw [robust_iff, reserve_le]
  constructor
  · intro h
    have z := h 1 (by omega)
    simp [fourA, poolA, low, credit, show ¬ m < 1 by omega, show ¬ 2*m < 1 by omega] at z
    omega
  · intro h x hx
    simp only [fourA, poolA, low, credit, Nat.add_zero, Nat.sub_zero]
    split <;> split <;> split <;> omega

theorem fourB_iff (m f : Nat) (hm : 2 ≤ m) :
    robust (fourB m) 1 (2*m) f ↔ m ≤ f := by
  rw [robust_iff, reserve_le]
  constructor
  · intro h
    have z := h (2*m) (by omega)
    simp [fourB, poolB, low, credit, show m < 2*m by omega, show 1 < 2*m by omega] at z
    omega
  · intro h x hx
    simp only [fourB, poolB, low, credit, Nat.add_zero, Nat.sub_zero]
    split <;> split <;> split <;> omega

/-- Grid points 1, 1+l, 1+2l, ... -/
def pt (l i : Nat) := 1 + i*l
theorem step (l i : Nat) : pt l (i+1) = pt l i + l := by
  simp [pt, Nat.succ_mul, Nat.add_assoc]

def left (l t : Nat) : Nat → List Job
  | 0 => []
  | i+1 => ⟨pt l (i+1), l+1, 0⟩ :: ⟨t, pt l (i+1+1), 0⟩ ::
    ⟨t+l, 1, 0⟩ :: left l t i
def right (l t : Nat) : Nat → List Job
  | 0 => []
  | i+1 => ⟨pt l (i+1), 1, 0⟩ :: ⟨t, l+1, 0⟩ ::
    ⟨t+l, pt l (i+1), 0⟩ :: right l t i

def ladderA (l n : Nat) : List Job :=
  ⟨1,l,0⟩ :: ⟨1,l+1,0⟩ :: left l (pt l (n+1)) n
def ladderB (l n : Nat) : List Job :=
  ⟨1,l,0⟩ :: ⟨1,pt l (n+1),0⟩ :: right l (pt l (n+1)) n
def target (l n : Nat) := pt l (n+1) + l + 1

theorem start_match (l t n : Nat) :
    (left l t n).map startAt = (right l t n).map startAt := by
  induction n with
  | zero => rfl
  | succ i ih => simp only [left, right, List.map, ih]; rfl

theorem gain_match (l t n z : Nat) :
    ((l+1) :: (left l t n).map Job.gain).count z =
    (pt l (n+1) :: (right l t n).map Job.gain).count z := by
  induction n with
  | zero => simp [left, right, pt, Nat.add_comm]
  | succ i ih =>
    simp only [left, right, List.map, List.count_cons] at ih ⊢
    omega

theorem end_match (l t n z : Nat) :
    ((1+(l+1)) :: (left l t n).map endAt).count z =
    ((1+pt l (n+1)) :: (right l t n).map endAt).count z := by
  induction n with
  | zero => simp [left, right, pt, Nat.add_comm]
  | succ i ih =>
    have h1 : pt l (i+1)+(l+1) = 1+pt l (i+1+1) := by rw [step l (i+1)]; omega
    have h2 : t+pt l (i+1+1) = t+l+pt l (i+1) := by rw [step l (i+1)]; omega
    have h3 : pt l (i+1)+1 = 1+pt l (i+1) := Nat.add_comm _ _
    have h4 : t+l+1 = t+(l+1) := Nat.add_assoc _ _ _
    simp only [left, right, List.map, List.count_cons, endAt, startAt, Nat.add_zero,
      Nat.sub_zero, h1, h2, h3, h4] at ih ⊢
    omega

theorem ladder_match (l n : Nat) : Same (ladderA l n) (ladderB l n) := by
  unfold ladderA ladderB
  refine ⟨?_, .cons _ (List.perm_iff_count.mpr (gain_match l _ n)), ?_⟩
  · exact .cons _ (.cons _ (.of_eq (start_match l _ n)))
  · exact .cons _ (List.perm_iff_count.mpr (end_match l _ n))

#print axioms four_match
#print axioms fourA_iff
#print axioms fourB_iff
#print axioms ladder_match
end Cracks
