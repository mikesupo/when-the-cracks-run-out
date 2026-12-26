import NoBig
namespace Cracks.Fixed
open Classical
variable {a : List Job} {b : Job} {bs : List Job} {d x r z M g Q : Nat}

theorem one_kept {k : Nat} (hr : reserve a 1 d ≤ r)
    (cap : ∀ j ∈ a, segment x j ≤ M) (xd : x ≤ d)
    (count : 2 ≤ early x a) (few : early x a ≤ k+2)
    (j : Job) (hj : j ∈ a) (before : startAt j < x) :
    x ≤ r + j.gain + k*M := by
  have perm := List.perm_cons_erase hj
  unfold early at count few
  rw [num_perm _ perm,num,if_pos before] at count few
  obtain ⟨i,hi,ei⟩ := some_hit (P:=fun u => startAt u < x) (l:=a.erase j) (by omega)
  let l := (a.erase j).erase i
  have pi : a.Perm (i::j::l) :=
    (perm.trans ((List.perm_cons_erase hi).cons j)).trans (.swap _ _ _)
  have er : Reach d r (j::l) := by
    have mem := List.mem_of_mem_erase hi
    have p : (a.erase i).Perm (j::l) := (List.perm_cons_erase mem).symm.trans pi |>.cons_inv
    rw [cap_iff]
    intro v hv
    rw [← covered_perm v p]
    exact cap_necessary (erase_ok hr mem) v hv
  have c := cap_necessary er x xd
  rw [covered] at c
  have edge : segment x j ≤ j.gain := by unfold segment; omega
  have lim := cap_count (l:=l) (x:=x) (M:=M)
    (fun u hu => cap u (pi.mem_iff.mpr (by simp [hu])))
  have p' : (a.erase j).Perm (i::l) := List.perm_cons_erase hi
  rw [num_perm _ p',num,if_pos ei] at few
  have bound := Nat.mul_le_mul_right M
    (show num (fun j => startAt j < x) l ≤ k by omega)
  omega

theorem Frame.thin (f : Frame a b bs d x r z M g Q) (pos : 0 < g) (hi : d ≤ 2*g+2)
    (few : early x a ≤ 3 ∨ early (x-M) a ≤ 2) :
    2 * early (x-M) a ≤ lateSmall x M bs + 1 := by
  let t := z+(d-x)-2
  have xd := f.headroom
  have h := f.huge
  have := f.budget pos
  have := f.cut
  have lm := f.limits pos hi
  have p : 2 ≤ num (fun j => startAt j < x-M) a := lm.2.2.1
  have zt : z-1 ≤ t := by unfold t; omega
  have good : ∀ j ∈ a, startAt j < x-M →
      t < j.gain ∧ j.gain ≤ M ∧ endAt j ≤ d+z-2 := by
    intro j hj s
    have u := f.bigA j hj
    have v := gain_end f.ra hj
    have ge : x ≤ r + j.gain + M := by
      rcases few with m|m
      · have q := one_kept (k:=1) f.ok f.smallA xd.1 (by omega) m j hj (by omega)
        omega
      · have cap : ∀ i ∈ a, segment (x-M) i ≤ M := by
          intro i hi
          have := f.smallA i hi
          unfold segment at this ⊢; omega
        have q := one_kept (k:=0) f.ok cap (by omega) lm.2.2.1 m j hj s
        omega
    unfold t
    omega
  have tt : t < M := by
    obtain ⟨j,m,hj⟩ := some_hit (P:=fun u => startAt u < x-M) (l:=a) (by omega)
    have := good j m hj
    omega
  have sub : ∀ j ∈ a, d+z-2 < endAt j → z-1 < j.gain := by
    intro j hj hp
    have := gain_end f.ra hj
    omega
  have cnt := num_split sub
  have c1 : num (fun j => startAt j < x-M) a ≤
      num (fun j => z-1 < j.gain ∧ ¬ d+z-2 < endAt j) a := by
    apply count_le
    intro j hj e
    have := good j hj e
    omega
  have c2 : num (fun j => t < j.gain) bs ≤ num (fun j => d+z-2 < endAt j) bs := by
    apply count_le
    intro j hj e
    have u := f.survivor pos hi j hj
    have v := gain_end f.rb (j:=j) (by simp [hj])
    unfold t at e
    omega
  rw [num_ends f.same (d+z-2),num_gains f.same (z-1),num,num] at cnt
  have bnd : (early (x-M) a - 1) + num (fun j => t < j.gain) bs ≤ num (fun j => z-1 < j.gain) bs := by
    unfold early
    split at cnt <;> split at cnt <;> omega
  have mids : num (fun j => startAt j < x-M) a ≤
      num (fun j => t < j.gain ∧ ¬ M < j.gain) a := by
    apply count_le
    intro j hj e
    have := good j hj e
    omega
  have mid := num_split (l:=a) (P:=fun j => t < j.gain)
    (Q:=fun j => M < j.gain) (by intros; omega)
  rw [num_gains f.same t,num_gains f.same M,num,num,
    if_pos (show M < b.gain by omega),if_pos (show t < b.gain by omega)] at mid
  have comb := num_split (l:=bs) (P:=fun j => z-1 < j.gain)
    (Q:=fun j => M < j.gain) (by intros; omega)
  have incl : num (fun j => z-1 < j.gain ∧ ¬ M < j.gain) bs ≤ lateSmall x M bs := by
    apply count_le
    intro j hj e
    have := f.survivor pos hi j hj
    omega
  change num (fun j => t < j.gain ∧ ¬ M < j.gain) a + (1+num (fun j => M < j.gain) bs) =
    1 + num (fun j => t < j.gain) bs at mid
  change num (fun j => z-1 < j.gain ∧ ¬ M < j.gain) bs + num (fun j => M < j.gain) bs =
    num (fun j => z-1 < j.gain) bs at comb
  unfold early at bnd ⊢
  omega
end Cracks.Fixed
