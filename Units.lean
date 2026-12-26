import Three
namespace Cracks.Fixed
open Classical
variable {a : List Job} {b : Job} {bs : List Job} {d x r z M g Q : Nat}

noncomputable def early (x : Nat) (a : List Job) := num (fun j => startAt j < x) a

theorem sumperm {l t : List Nat} (p : l.Perm t) : l.sum = t.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem count_credit {a : List Job} (h : InRange d a) (x : Nat) :
    early x a ≤ avail x a := by
  unfold early
  induction a with
  | nil => exact Nat.le_refl _
  | cons j a ih =>
    specialize ih (fun k hk => h k (by simp [hk]))
    have u := h j (by simp)
    rw [num,avail]
    split
    next e => rw [cut_paid h (by simp) e]; omega
    next => omega

theorem Frame.em (f : Frame a b bs d x r z M g Q) : early x a = 1 + early x bs := by
  have h := transfer startAt (fun v => v < x) f.same.1
  rw [num,if_pos f.active] at h
  exact h

theorem Frame.inB (f : Frame a b bs d x r z M g Q) : InRange d bs :=
  fun j hj => f.rb j (by simp [hj])

theorem Frame.budget (f : Frame a b bs d x r z M g Q) (pos : 0 < g) :
    2 ≤ M ∧ 2 ≤ z+1 ∧ x < d ∧ 1 ≤ r ∧ M < r+z := by
  have xd := f.headroom
  have := f.cut
  have hr := (robust_iff _ _ _ _).mpr f.ok _ (identity_loss _ _)
  have rr := start_needed (by omega) f.ra hr
  have ss := f.short
  have sb : 0 < startAt b := by
    have := f.rb b (by simp)
    unfold startAt; omega
  have ez := count_credit f.inB x
  rw [f.paid] at ez
  have e := f.em
  have en : 2 ≤ early x a := enough (k:=0) f.ok f.smallA xd.1 (by omega)
  have big : 2 ≤ M := by
    by_cases lo : M ≤ 1
    · have u := Nat.mul_le_mul_left z lo
      rw [Nat.mul_one] at u
      have s : z+2 ≤ early x a := enough f.ok f.smallA xd.1 (by omega)
      omega
    · omega
  have strict : x < d := by
    by_cases h : x < d
    · exact h
    have allpaid (l : List Job) (hl : InRange d l) :
        avail x l = (l.map Job.gain).sum := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        rw [avail, cut_paid hl (by simp) (by have := gain_end hl (j:=j) (by simp); omega),
            ih (fun k hk => hl k (by simp [hk])),List.map_cons,List.sum_cons]
    have p := f.same.2.1
    have mem := p.mem_iff.mpr (by simp : b.gain ∈ (b::bs).map Job.gain)
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
    have pe := ((List.perm_cons_erase hj).map Job.gain).symm.trans p
    rw [List.map_cons,eq,List.map_cons] at pe
    have bound := necessary (erase_ok f.ok hj) x xd.1
    rw [allpaid _ (fun i hi => f.ra i (List.mem_of_mem_erase hi)),
        sumperm pe.cons_inv, ← allpaid bs f.inB, f.paid] at bound
    omega
  omega

end Cracks.Fixed
