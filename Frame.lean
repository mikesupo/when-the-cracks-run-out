import CutCount

namespace Cracks.Fixed
open Classical

/-- A is the lower-reserve pool, b::bs the higher-reserve pool with its
    critical omitted job first. g is the reserve gap, Q the rest of D. -/
structure Frame (a : List Job) (b : Job) (bs : List Job)
    (d x r z M g Q : Nat) : Prop where
  same : Same a (b::bs)
  ra : InRange d a
  rb : InRange d (b::bs)
  ok : reserve a 1 d ≤ r
  cut : x = g + r + z
  total : d = g + Q
  narrow : M ≤ r + z
  width : r + z ≤ Q
  paid : avail x bs = z
  smallA : ∀ j ∈ a, segment x j ≤ M
  active : startAt b < x
  huge : g + M ≤ b.gain
  short : startAt b + M ≤ r+z

theorem make_frame {a : List Job} {b : Job} {bs : List Job} {d x r z g Q : Nat}
    (hs : Same a (b::bs)) (ha : InRange d a) (hb : InRange d (b::bs))
    (hr : reserve a 1 d ≤ r) (hg : 0 < g)
    (hcut : x = g+r+z) (ht : d = g+Q) (hx : x ≤ d)
    (hz : avail x bs = z) : ∃ M, Frame a b bs d x r z M g Q := by
  let M := r + covered x a - x
  have h := cap_necessary ((robust_iff _ _ _ _).mpr hr a (identity_loss _ _)) x hx
  have eq := covered_eq hs x
  rw [covered] at eq
  have e := cap_le x bs
  have s := seg_zero (x:=x) hb (j:=b) (by simp)
  have hm : r + covered x a = x + M := by unfold M; omega
  have c : ∀ j ∈ a, segment x j ≤ M := by
    intro j hj
    have p := cap_necessary (erase_ok hr hj) x hx
    have u := covered_perm x (List.perm_cons_erase hj)
    rw [covered] at u
    omega
  exact ⟨M,hs,ha,hb,hr,hcut,ht,by omega,by omega,hz,c,by omega,by omega,by omega⟩

variable {a : List Job} {b : Job} {bs : List Job} {d x r z M g Q : Nat}

theorem Frame.headroom (f : Frame a b bs d x r z M g Q) : x ≤ d ∧ M ≤ Q ∧ z ≤ Q := by
  have := f.width
  have := f.narrow
  have := f.total
  have := f.cut
  omega

theorem Frame.earlyB (f : Frame a b bs d x r z M g Q) :
    ∀ j ∈ bs, startAt j < x → j.gain ≤ z := by
  intro j hj early
  have u := credit_le_total (x:=x) j hj
  rw [cut_paid f.rb (by simp [hj]) early, f.paid] at u
  exact u

theorem Frame.bigA (f : Frame a b bs d x r z M g Q) :
    ∀ j ∈ a, M < j.gain → x ≤ startAt j + M := by
  intro j hj gt
  have u := f.smallA j hj
  rw [seg_zero f.ra hj] at u
  omega

/-- A cut reached despite any loss needs enough starts under it. -/
theorem enough {r x M k d : Nat} {a : List Job} (hr : reserve a 1 d ≤ r)
    (bound : ∀ j ∈ a, segment x j ≤ M) (hx : x ≤ d) (lt : r + k*M < x) :
    k+2 ≤ num (fun j => startAt j < x) a := by
  have u := necessary ((robust_iff _ _ _ _).mpr hr a (identity_loss _ _)) x hx
  obtain ⟨j,l,p,h⟩ := pick (x:=x) (js:=a) (by omega)
  have mem := p.mem_iff.mpr (show j ∈ j::l by simp)
  have early : startAt j < x := by
    unfold startAt
    unfold credit at h
    split at h <;> omega
  have c := cap_necessary (erase_ok hr mem) x hx
  have lim := cap_count (l:=a.erase j) (x:=x) (M:=M)
    (fun i hi => bound i (List.mem_of_mem_erase hi))
  rw [num_perm _ (List.perm_cons_erase mem),num,if_pos early]
  by_cases m : num (fun j => startAt j < x) (a.erase j) ≤ k
  · have := Nat.mul_le_mul_right M m; omega
  · omega

theorem Frame.early_counts (f : Frame a b bs d x r z M g Q)
    {k : Nat} (hk : 1 ≤ k) (gap : k*Q < g) :
    k+2 ≤ num (fun j => startAt j < x) a ∧
    k+1 ≤ num (fun j => startAt j < x-M) a := by
  have xd := f.headroom
  have := f.cut
  have mul := Nat.mul_le_mul_left k xd.2.1
  constructor
  · exact enough f.ok f.smallA xd.1 (by omega)
  · have sm : ∀ j ∈ a, segment (x-M) j ≤ M := by
      intro j hj
      have h := f.smallA j hj
      unfold segment at h ⊢
      omega
    obtain ⟨i,he⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm] at he
    subst k
    rw [Nat.succ_mul] at mul
    have s := enough (k:=i) f.ok sm (by omega) (by omega)
    omega

/-- If there are only k+2 early starts, each pre-cut gain must clear
    even the combined late-workspace width and surviving early credit. -/
theorem Frame.strong_early (f : Frame a b bs d x r z M g Q)
    {k : Nat} (hk : 1 ≤ k) (gap : k*Q < g)
    (few : num (fun j => startAt j < x) a ≤ k+2) :
    ∀ j ∈ a, startAt j < x → z + (d-x) < j.gain := by
  intro j hj early
  have xd := f.headroom
  have := f.cut
  have := f.total
  have := f.narrow
  have perm := List.perm_cons_erase hj
  have count := (f.early_counts hk gap).1
  rw [num_perm _ perm,num,if_pos early] at count few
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
    exact cap_necessary (erase_ok f.ok mem) v hv
  have c := cap_necessary er x xd.1
  rw [covered] at c
  have edge : segment x j ≤ j.gain := by unfold segment; omega
  have lim := cap_count (l:=l) (x:=x) (M:=M)
    (fun u hu => f.smallA u (pi.mem_iff.mpr (by simp [hu])))
  have p' : (a.erase j).Perm (i::l) := List.perm_cons_erase hi
  rw [num_perm _ p',num,if_pos ei] at few
  have bound := Nat.mul_le_mul_right M
    (show num (fun j => startAt j < x) l ≤ k by omega)
  have spare := Nat.mul_le_mul_right (Q-M) hk
  rw [Nat.one_mul,Nat.mul_sub] at spare
  have mm := Nat.mul_le_mul_left k xd.2.1
  omega

/-- If the early count is minimal, the late small-gain count is larger. -/
theorem Frame.extra (f : Frame a b bs d x r z M g Q)
    {k : Nat} (hk : 1 ≤ k) (gap : k*Q < g)
    (few : num (fun j => startAt j < x) a ≤ k+2) :
    2*k+1 ≤ lateSmall x M bs := by
  let t := z+(d-x)
  have xd := f.headroom
  have := f.cut
  have sq := f.strong_early hk gap few
  have p := (f.early_counts hk gap).2
  have gQ := Nat.mul_le_mul_right Q hk
  rw [Nat.one_mul] at gQ
  have h := f.huge
  have zt : z ≤ t := by unfold t; omega
  have good : ∀ j ∈ a, startAt j < x-M →
      t < j.gain ∧ j.gain ≤ M ∧ endAt j ≤ d+z := by
    intro j hj s
    have u := f.bigA j hj
    have v := gain_end f.ra hj
    exact ⟨sq j hj (by omega),by omega,by omega⟩
  have tt : t < M := by
    obtain ⟨j,m,hj⟩ := some_hit (P:=fun u => startAt u < x-M) (l:=a) (by omega)
    have := good j m hj
    omega
  have sub : ∀ j ∈ a, d+z < endAt j → z < j.gain := by
    intro j hj hp
    have := gain_end f.ra hj
    omega
  have cnt := num_split sub
  have c1 : num (fun j => startAt j < x-M) a ≤
      num (fun j => z < j.gain ∧ ¬ d+z < endAt j) a := by
    apply count_le
    intro j hj e
    have := good j hj e
    omega
  have c2 : num (fun j => t < j.gain) bs ≤ num (fun j => d+z < endAt j) bs := by
    apply count_le
    intro j hj e
    have u := f.earlyB j hj
    have v := gain_end f.rb (j:=j) (by simp [hj])
    unfold t at e
    omega
  rw [num_ends f.same (d+z),num_gains f.same z,num,num] at cnt
  have bnd : k + num (fun j => t < j.gain) bs ≤ num (fun j => z < j.gain) bs := by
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
  have comb := num_split (l:=bs) (P:=fun j => z < j.gain)
    (Q:=fun j => M < j.gain) (by intros; omega)
  have incl : num (fun j => z < j.gain ∧ ¬ M < j.gain) bs ≤ lateSmall x M bs := by
    apply count_le
    intro j hj e
    have := f.earlyB j hj
    omega
  change num (fun j => t < j.gain ∧ ¬ M < j.gain) a + (1+num (fun j => M < j.gain) bs) =
    1 + num (fun j => t < j.gain) bs at mid
  change num (fun j => z < j.gain ∧ ¬ M < j.gain) bs + num (fun j => M < j.gain) bs =
    num (fun j => z < j.gain) bs at comb
  omega

end Cracks.Fixed
