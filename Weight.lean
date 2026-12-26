import Units
namespace Cracks.Fixed
open Classical
variable {a : List Job} {b : Job} {bs : List Job} {d x r z M g Q : Nat}

def wt (v g : Nat) := if g ≤ v then g-1 else 0
def mass (v : Nat) (l : List Job) := ((l.map Job.gain).map (wt v)).sum

theorem wc (v : Nat) (j : Job) (l : List Job) :
    mass v (j::l) = wt v j.gain + mass v l := by simp [mass]

theorem boundB {l : List Job} (h : InRange d l) (x : Nat) {v M : Nat} (le : v ≤ M) :
    mass v l + early x l ≤ avail x l + lateSmall x M l * (v-1) := by
  unfold lateSmall early
  induction l with
  | nil => simp [num,mass,avail]
  | cons j l ih =>
    specialize ih (fun i hi => h i (by simp [hi]))
    have := h j (by simp)
    rw [wc, num,avail,num,Nat.add_mul]
    by_cases st : startAt j < x
    · rw [cut_paid h (by simp) st,if_pos st,if_neg (by simp [st]),Nat.zero_mul]
      unfold wt; split <;> omega
    · rw [if_neg st]
      by_cases sm : j.gain ≤ v
      · rw [if_pos ⟨st,by omega⟩,Nat.one_mul,wt,if_pos sm]; omega
      · rw [wt,if_neg sm]; omega

theorem boundA {l : List Job} {y v : Nat} (h : InRange d l)
    (cap : ∀ j ∈ l, startAt j < y → j.gain ≤ v) :
    avail y l ≤ mass v l + early y l := by
  unfold early
  induction l with
  | nil => exact Nat.le_refl _
  | cons j l ih =>
    specialize ih (fun i hi => h i (by simp [hi])) (fun i hi => cap i (by simp [hi]))
    rw [avail,wc,num]
    by_cases st : startAt j < y
    · rw [cut_paid h (by simp) st,if_pos st,wt,if_pos (cap _ (by simp) st)]; omega
    · unfold startAt at st
      rw [credit,if_neg st]; omega

theorem chosen (y : Nat) (l : List Job) (pos : 0 < early y l) :
    ∃ j ∈ l, startAt j < y ∧ ∀ i ∈ l, startAt i < y → i.gain ≤ j.gain := by
  induction l with
  | nil => exact absurd pos (by unfold early; simp [num])
  | cons j l ih =>
    by_cases e : 0 < early y l
    · obtain ⟨i,hi,ei,top⟩ := ih e
      by_cases w : startAt j < y ∧ i.gain < j.gain
      · refine ⟨j, by simp, w.1, ?_⟩
        intro k hk h
        rcases List.mem_cons.mp hk with rfl|m
        · omega
        · have := top k m h; omega
      · refine ⟨i,by simp [hi],ei,?_⟩
        intro k hk h
        rcases List.mem_cons.mp hk with rfl|m
        · omega
        · exact top k m h
    · have u := num_empty (l:=l) (P:=fun j => startAt j < y) (Nat.eq_zero_of_not_pos e)
      unfold early at pos e
      rw [num] at pos
      refine ⟨j,by simp,by split at pos <;> omega,?_⟩
      intro k hk h
      rcases List.mem_cons.mp hk with rfl|m
      · omega
      · exact absurd h (u k m)

theorem Frame.weight (f : Frame a b bs d x r z M g Q) (pos : 0 < g) (cy : 0 < early (x-M) a)
    (low : lateSmall x M bs ≤ 1) :
    g + early x a ≤ M + early (x-M) a := by
  obtain ⟨j,hj,st,top⟩ := chosen (x-M) a cy
  have xd := f.headroom
  have jm : j.gain ≤ M := by have := f.bigA j hj; omega
  have jp := f.ra j hj
  have u := necessary (erase_ok f.ok hj) (x-M) (by omega)
  have v := boundA (l:=a.erase j) (y:=x-M) (v:=j.gain)
    (fun i hi => f.ra i (List.mem_of_mem_erase hi))
    (fun i hi => top i (List.mem_of_mem_erase hi))
  have eq := sumperm ((((List.perm_cons_erase hj).map Job.gain).symm.trans
    f.same.2.1).map (wt j.gain))
  change mass j.gain (j::a.erase j) = mass j.gain (b::bs) at eq
  rw [wc,wc,wt,if_pos (by omega),wt,if_neg (by have := f.huge; omega)] at eq
  have earlyeq : early (x-M) a = 1 + early (x-M) (a.erase j) := by
    unfold early; rw [num_perm _ (List.perm_cons_erase hj),num,if_pos st]
  have ub := boundB f.inB x jm
  rw [f.paid] at ub
  have le := Nat.mul_le_mul_right (j.gain-1) low
  rw [Nat.one_mul] at le
  have := f.em
  have := f.cut
  omega

end Cracks.Fixed
