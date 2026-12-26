import Weight
namespace Cracks.Fixed
open Classical
variable {a : List Job} {b : Job} {bs : List Job} {d x r z M g Q : Nat}

theorem early_mono (a : List Job) (x M : Nat) :
    early (x-M) a ≤ early x a := count_le (by intros; omega)

theorem Frame.limits (f : Frame a b bs d x r z M g Q) (pos : 0 < g) (hi : d ≤ 2*g+2) :
    M ≤ g ∧ 3 ≤ early x a ∧ 2 ≤ early (x-M) a ∧ 2 ≤ z := by
  have := f.budget pos
  have := f.cut
  have e : 3 ≤ early x a := enough (k:=1) f.ok f.smallA (by omega) (by omega)
  have l := count_credit f.inB x
  rw [f.paid] at l
  have eq := f.em
  have h : 2 ≤ early (x-M) a := by
    refine enough (k:=0) (x:=x-M) (M:=M) f.ok ?_ (by omega) (by omega)
    intro j hj
    have v := f.smallA j hj
    unfold segment at v ⊢; omega
  omega

theorem Frame.ep (f : Frame a b bs d x r z M g Q) (pos : 0 < g) (large : x ≤ endAt b) :
    early (x-M) a + 1 ≤ early x a := by
  have := f.cut
  have := f.budget pos
  have h := num_ends f.same (x-1)
  rw [num, if_pos (by omega)] at h
  have ab := partition_num a (fun j => x-1 < endAt j) (fun j => startAt j < x-M)
  have left : early (x-M) a + num (fun j => x-1 < endAt j) a ≤ a.length := by
    have l : early (x-M) a ≤ num (fun j => ¬ x-1 < endAt j ∧ startAt j < x-M) a := by
      apply count_le
      intro j hj st
      have := f.bigA j hj
      have := gain_end f.ra hj
      exact ⟨by omega,st⟩
    omega
  have right : bs.length ≤ early x bs + num (fun j => x-1 < endAt j) bs := by
    have p := partition_num bs (fun j => startAt j < x) (fun j => x-1 < endAt j)
    have e : num (fun j => ¬ startAt j < x ∧ ¬ x-1 < endAt j) bs = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro q
      obtain ⟨j,hj,t⟩ := some_hit q
      have := gain_end f.inB hj; omega
    have u : num (fun j => ¬ startAt j < x ∧ x-1 < endAt j) bs ≤
        num (fun j => x-1 < endAt j) bs := count_le (fun _ _ w => w.2)
    unfold early; omega
  have len := f.same.1.length_eq
  simp only [List.length_map,List.length_cons] at len
  have := f.em
  omega

theorem Frame.twoSmall (f : Frame a b bs d x r z M g Q) (pos : 0 < g) (hi : d ≤ 2*g+2) :
    2 ≤ lateSmall x M bs := by
  have := f.limits pos hi
  by_cases bad : lateSmall x M bs ≤ 1
  · have u := f.weight pos (by omega) bad
    have := early_mono a x M
    have := f.budget pos
    have := f.cut
    have := f.huge
    have := gain_end f.rb (j:=b) (by simp)
    have v : 0 < startAt b := by have := f.rb b (by simp); unfold startAt; omega
    have := f.ep pos (by omega)
    omega
  · omega

end Cracks.Fixed
