import Frame

namespace Cracks.Fixed
open Classical
variable {a : List Job} {b : Job} {bs : List Job} {d x r z M g Q : Nat}

theorem Frame.pays (f : Frame a b bs d x r z M g Q) (hg : 0 < g)
    (v : List Job) (p : bs.Perm v) : x-M ≤ r + light v M := by
  have xd := f.headroom
  have h := necessary ((robust_iff _ _ _ _).mpr f.ok a (identity_loss _ _))
    (x-M) (by omega)
  have u := early_light f.ra f.smallA
  rw [light_perm M f.same.2.1,light_cons,small, if_neg (by have := f.huge; omega),
    Nat.zero_add,light_perm M (p.map Job.gain)] at u
  omega

/-- Transfer a specific gain deletion to A without recovering the pairing. -/
theorem Frame.pays_after (f : Frame a b bs d x r z M g Q) (hg : 0 < g)
    {i : Job} (hi : i ∈ bs) : x-M ≤ r + light (bs.erase i) M := by
  have p : (a.map Job.gain).Perm (i.gain :: (b::bs.erase i).map Job.gain) := by
    have p' : (b::bs).Perm (i :: b :: bs.erase i) :=
      ((List.perm_cons_erase hi).cons b).trans (.swap _ _ _)
    exact f.same.2.1.trans (p'.map Job.gain)
  have h := p.mem_iff.mpr (show i.gain ∈ i.gain :: (b::bs.erase i).map Job.gain by simp)
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
  have p' := ((List.perm_cons_erase hj).map Job.gain).symm.trans p
  rw [List.map_cons,eq] at p'
  have xd := f.headroom
  have cut := necessary (erase_ok f.ok hj) (x-M) (by omega)
  have u := early_light (l:=a.erase j) (d:=d) (x:=x) (M:=M)
    (fun k hk => f.ra k (List.mem_of_mem_erase hk))
    (fun k hk => f.smallA k (List.mem_of_mem_erase hk))
  rw [light_perm M p'.cons_inv, light_cons,small,
    if_neg (by have := f.huge; omega), Nat.zero_add] at u
  omega

/-- At least k+1 late jobs must have gains at most M. -/
theorem Frame.small_count (f : Frame a b bs d x r z M g Q)
    {k : Nat} (hk : 1 ≤ k) (gap : k*Q < g) :
    k+1 ≤ lateSmall x M bs := by
  have xd := f.headroom
  have := f.cut
  have mm := Nat.mul_le_mul_left k xd.2.1
  have mul := Nat.mul_le_mul_right M hk
  rw [Nat.one_mul] at mul
  have hb : InRange d bs := fun j hj => f.rb j (by simp [hj])
  have one : 0 < lateSmall x M bs := by
    have lim := light_limit x M hb
    rw [f.paid] at lim
    have u := f.pays (by omega) bs (.refl _)
    by_cases h : lateSmall x M bs = 0
    · rw [h,Nat.zero_mul] at lim; omega
    · omega
  unfold lateSmall at one ⊢
  obtain ⟨i,hi,hit⟩ := some_hit one
  have cut := f.pays_after (by omega) hi
  have lim := light_limit (l:=bs.erase i) (d:=d) x M
    (fun j hj => hb j (List.mem_of_mem_erase hj))
  have pm := List.perm_cons_erase hi
  have eq := f.paid
  rw [invariant x pm,avail] at eq
  rw [num_perm _ pm,num,if_pos hit]
  by_cases notenough : lateSmall x M (bs.erase i)+1 ≤ k
  · have bnd := Nat.mul_le_mul_right M notenough
    rw [Nat.succ_mul] at bnd
    omega
  · unfold lateSmall at notenough
    omega

noncomputable def lateBig (x M : Nat) (l : List Job) :=
  num (fun j => ¬ startAt j < x ∧ ¬ j.gain ≤ M) l

/-- The number of gains above M+iQ grows by at least one as i decreases
    through the positive levels. The omitted job is the extra occurrence. -/
theorem Frame.descend (f : Frame a b bs d x r z M g Q)
    (i : Nat) (large : (i+1)*Q < g) :
    num (fun j => M+(i+1)*Q < j.gain) bs + 1 ≤
      num (fun j => M+i*Q < j.gain) bs := by
  have xd := f.headroom
  have := f.narrow
  have := f.short
  have := f.cut
  have := f.total
  have := f.huge
  let v := (i+1)*Q
  have eq : v = i*Q+Q := Nat.succ_mul i Q
  have left : num (fun j => M+v < j.gain) a ≤
      num (fun j => x+v < endAt j) a := by
    apply count_le
    intro j hj e
    have u := f.bigA j hj
    have w := gain_end f.ra hj
    omega
  have right : num (fun j => x+v < endAt j) bs ≤
      num (fun j => M+i*Q < j.gain) bs := by
    apply count_le
    intro j hj e
    have w := gain_end f.rb (j:=j) (by simp [hj])
    omega
  have endb := gain_end f.rb (j:=b) (by simp)
  have lowend : ¬ x+v < endAt b := by
    have bd := (f.rb b (by simp)).2.2.2.2
    omega
  have highgain : M+v < b.gain := by unfold v; omega
  rw [num_gains f.same (M+v),num_ends f.same (x+v),num,num,
    if_pos highgain,if_neg lowend] at left
  change num (fun j => M+v < j.gain) bs + 1 ≤ _
  omega

theorem Frame.chain (f : Frame a b bs d x r z M g Q)
    (i k : Nat) (gap : (i+k)*Q < g) :
    k ≤ num (fun j => M+i*Q < j.gain) bs := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have h : (i+1+k)*Q < g := by rw [show i+1+k=i+k.succ by omega]; exact gap
    have le := Nat.mul_le_mul_right Q (show i+1 ≤ i+1+k by omega)
    have step := f.descend i (by omega)
    have u := ih (i+1) h
    omega

/-- Start the descent one level above the base. At this last step the
    high endpoints cannot come from any early, surviving job of B. -/
theorem Frame.big_count (f : Frame a b bs d x r z M g Q)
    {k : Nat} (hk : 1 ≤ k) (gap : k*Q < g) : k ≤ lateBig x M bs := by
  have xd := f.headroom
  have := f.narrow
  have := f.short
  have := f.cut
  have := f.total
  have := f.huge
  have mul := Nat.mul_le_mul_right Q hk
  rw [Nat.one_mul] at mul
  have left : num (fun j => M+Q < j.gain) a ≤
      num (fun j => x+Q < endAt j) a := by
    apply count_le
    intro j hj e
    have u := f.bigA j hj
    have w := gain_end f.ra hj
    omega
  have right : num (fun j => x+Q < endAt j) bs ≤ lateBig x M bs := by
    apply count_le
    intro j hj e
    have w := gain_end f.rb (j:=j) (by simp [hj])
    have u := f.earlyB j hj
    omega
  have endb := gain_end f.rb (j:=b) (by simp)
  have lowend : ¬ x+Q < endAt b := by
    have bd := (f.rb b (by simp)).2.2.2.2
    omega
  have highgain : M+Q < b.gain := by omega
  rw [num_gains f.same (M+Q),num_ends f.same (x+Q),num,num,
    if_pos highgain,if_neg lowend] at left
  have h := f.chain 1 (k-1) (by rw [show 1+(k-1)=k by omega]; exact gap)
  rw [Nat.one_mul] at h
  omega

theorem Frame.count (f : Frame a b bs d x r z M g Q)
    {k : Nat} (hk : 1 ≤ k) (gap : k*Q < g) : 3*k+4 ≤ a.length := by
  have part := partition_num bs (fun j => startAt j < x) (fun j => j.gain ≤ M)
  change num (fun j => startAt j < x) bs + lateSmall x M bs + lateBig x M bs =
    bs.length at part
  have start := transfer startAt (fun t => t < x) f.same.1
  rw [num,if_pos f.active] at start
  change num (fun j => startAt j < x) a = 1 + num (fun j => startAt j < x) bs at start
  have len := f.same.1.length_eq
  simp only [List.length_map,List.length_cons] at len
  have smalls := f.small_count hk gap
  have bigs := f.big_count hk gap
  have early := (f.early_counts hk gap).1
  by_cases few : num (fun j => startAt j < x) a ≤ k+2
  · have extra := f.extra hk gap few
    omega
  · omega

end Cracks.Fixed
