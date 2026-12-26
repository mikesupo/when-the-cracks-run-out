import Known

namespace Cracks.Fixed

def triA (d : Nat) : List Job := [⟨1,2,0⟩,⟨2,d-1,0⟩,⟨d-1,1,0⟩]
def triB (d : Nat) : List Job := [⟨1,d-1,0⟩,⟨2,1,0⟩,⟨d-1,2,0⟩]
def restA (d : Nat) : List Job := [⟨1,2,0⟩,⟨2,d-1,0⟩]
def restB (d : Nat) : List Job := [⟨2,1,0⟩,⟨d-1,2,0⟩]

theorem tri_match (d : Nat) : Same (triA d) (triB d) := by
  refine ⟨.refl _,?_,?_⟩
  · change [2,d-1,1].Perm [d-1,1,2]
    exact (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))
  · change [1+2,2+(d-1),d-1+1].Perm [1+(d-1),2+1,d-1+2]
    rw [show 1+(d-1)=d-1+1 by omega,show 2+(d-1)=d-1+2 by omega]
    exact (List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)

theorem tri_range (d : Nat) (hd : 4 ≤ d) :
    InRange d (triA d) ∧ InRange d (triB d) := by
  simp [InRange,triA,triB] <;> omega

theorem tri_lock (d : Nat) (hd : 4 ≤ d) :
    LockAt (triA d) d (restA d) ∧ LockAt (triB d) d (restB d) := by
  have c : ((triA d).map endAt).count d = 1 := by
    simp only [triA,List.map,List.count_cons,List.count_nil,endAt,startAt,
      Nat.add_zero,Nat.sub_zero,beq_iff_eq]
    repeat' first | split | omega
  refine ⟨⟨c,[⟨1,2,0⟩,⟨2,d-1,0⟩],[],⟨d-1,1,0⟩,rfl,?_,rfl⟩,
    ⟨((tri_match d).2.2.count_eq _).symm.trans c,[],
      [⟨2,1,0⟩,⟨d-1,2,0⟩],⟨1,d-1,0⟩,rfl,?_,rfl⟩⟩
  · change d-1+1 = d; omega
  · change 1+(d-1) = d; omega

theorem after_three (d : Nat) (hd : 4 ≤ d) :
    reserve (restA d) 0 d = 1 ∧ reserve (restB d) 0 d = d-2 := by
  have a : InRange d (restA d) := by simp [restA,InRange] <;> omega
  have u : Reach d 1 (restA d) :=
    .take (.refl _) (by simp) (.take (.refl _) (by simp)
      (.stop (by simp; omega)))
  have v : Reach d (d-2) (restB d) :=
    .take (.refl _) (by simp; omega) (.take (.refl _) (by simp; omega)
      (.stop (by simp; omega)))
  have pl := start_needed (by omega) a ((zero_iff (restA d) d _).mp (Nat.le_refl _))
  have ql := necessary ((zero_iff (restB d) d _).mp (Nat.le_refl _)) (d-1) (by omega)
  simp [restB,avail,credit,show 2 < d-1 by omega] at ql
  have pu := (zero_iff _ _ _).mpr u
  have qu := (zero_iff _ _ _).mpr v
  unfold restB at qu ⊢
  omega

theorem three_guarantee (d : Nat) (hd : 4 ≤ d) :
    reserve (triA d) 1 d = max 2 (d-3) ∧ reserve (triB d) 1 d = d-2 := by
  have aa := (reserve_le (triA d) 1 d _).mp (Nat.le_refl _) (d-1) (by omega)
  have ac := (reserve_le (triA d) 1 d _).mp (Nat.le_refl _) 2 (by omega)
  have bb := (reserve_le (triB d) 1 d _).mp (Nat.le_refl _) (d-1) (by omega)
  simp [triA,triB,low,credit,show 1 < d-1 by omega,show 2 < d-1 by omega,
    show ¬ d-1 < 2 by omega] at aa ac bb
  unfold triA triB
  constructor
  · apply Nat.le_antisymm _ (by omega)
    rw [reserve_le]
    intro x hx
    simp only [low,credit,Nat.add_zero,Nat.sub_zero]
    repeat' first | split | omega
  · apply Nat.le_antisymm _ (by omega)
    rw [reserve_le]
    intro x hx
    simp only [low,credit,Nat.add_zero,Nat.sub_zero]
    repeat' first | split | omega

theorem sharp_known (d : Nat) (hd : 4 ≤ d) :
    (triA d).length = 3 ∧ (triB d).length = 3 ∧
    Same (triA d) (triB d) ∧ InRange d (triA d) ∧ InRange d (triB d) ∧
    LockAt (triA d) d (restA d) ∧ LockAt (triB d) d (restB d) ∧
    reserve (restB d) 0 d - reserve (restA d) 0 d = d-3 ∧
    delta (triA d) (triB d) d ≤ 1 := by
  have m := tri_range d hd
  have l := tri_lock d hd
  refine ⟨rfl,rfl,tri_match d,m.1,m.2,l.1,l.2,?_,?_⟩
  · have := after_three d hd; omega
  · have := three_guarantee d hd; unfold delta; omega

end Cracks.Fixed
