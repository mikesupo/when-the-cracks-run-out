import Scope

/- Fixed number of jobs. Private follow-up to When the Cracks Run Out.
   Michael S. Moniz | Solo Artificial Intelligence Laboratory -/
namespace Cracks.Fixed
open Classical

noncomputable def num {α : Type} (P : α → Prop) : List α → Nat
  | [] => 0
  | u :: us => (if P u then 1 else 0) + num P us

theorem num_perm {α : Type} (P : α → Prop) {a b : List α} (h : a.Perm b) :
    num P a = num P b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [num, ih]
  | swap => simp only [num]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem transfer (f : Job → Nat) (P : Nat → Prop) {a b : List Job}
    (h : (a.map f).Perm (b.map f)) :
    num (fun j => P (f j)) a = num (fun j => P (f j)) b := by
  have eq (l : List Job) : num (fun j => P (f j)) l = num P (l.map f) := by
    induction l with
    | nil => rfl
    | cons j js ih => simp only [num, List.map, ih]
  rw [eq, eq, num_perm P h]

theorem count_le {l : List Job} {P Q : Job → Prop}
    (h : ∀ j ∈ l, P j → Q j) : num P l ≤ num Q l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    have g := h j (by simp)
    specialize ih (fun t ht => h t (by simp [ht]))
    simp only [num]
    by_cases p : P j
    · rw [if_pos p,if_pos (g p)]; omega
    · rw [if_neg p]; omega

theorem num_empty {l : List Job} {P : Job → Prop}
    (h : num P l = 0) : ∀ j ∈ l, ¬ P j := by
  intro j hj hp
  rw [num_perm P (List.perm_cons_erase hj), num, if_pos hp] at h
  omega

theorem some_hit {l : List Job} {P : Job → Prop}
    (h : 0 < num P l) : ∃ j ∈ l, P j := by
  induction l with
  | nil => simp [num] at h
  | cons j js ih =>
    by_cases e : P j
    · exact ⟨j, by simp, e⟩
    · rw [num, if_neg e, Nat.zero_add] at h
      obtain ⟨i,hi,pi⟩ := ih h
      exact ⟨i, by simp [hi], pi⟩

theorem partition_num (l : List Job) (P Q : Job → Prop) :
    num P l + num (fun j => ¬ P j ∧ Q j) l +
      num (fun j => ¬ P j ∧ ¬ Q j) l = l.length := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    by_cases p : P j <;> by_cases q : Q j <;> simp only [num, List.length_cons]
      <;> simp [p,q] <;> omega

theorem num_split {l : List Job} {P Q : Job → Prop}
    (h : ∀ j ∈ l, Q j → P j) :
    num (fun j => P j ∧ ¬ Q j) l + num Q l = num P l := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    specialize ih (fun t ht => h t (by simp [ht]))
    have z := h j (by simp)
    by_cases p : P j <;> by_cases q : Q j
    · simp [num,p,q]; omega
    · simp [num,p,q]; omega
    · exact False.elim (p (z q))
    · simp [num,p,q]; omega

theorem zero_low (l : List Job) (x : Nat) : low x l 0 = avail x l := by
  induction l with
  | nil => rfl
  | cons j js ih => simp [low, avail, ih]

theorem hit_cut (l : List Job) (d : Nat) (h : 0 < reserve l 1 d) :
    ∃ x, x ≤ d ∧ reserve l 1 d + low x l 1 = x := by
  induction d with
  | zero => simp [reserve] at h
  | succ d ih =>
    rw [reserve] at h ⊢
    by_cases e : reserve l 1 d ≤ d+1-low (d+1) l 1
    · exact ⟨d+1, by omega, by omega⟩
    · obtain ⟨x,hx,eq⟩ := ih (by omega)
      exact ⟨x, by omega, by omega⟩

theorem one_pivot (l : List Job) (x : Nat) (h : l ≠ []) :
    ∃ j bs, l.Perm (j :: bs) ∧ low x l 1 = avail x bs := by
  induction l with
  | nil => contradiction
  | cons j js ih =>
    rw [low, zero_low]
    by_cases w : avail x js ≤ credit x j + low x js 1
    · exact ⟨j,js,.refl _,Nat.min_eq_right w⟩
    have hne : js ≠ [] := by intro e; simp [e,avail] at w
    obtain ⟨i,bs,hi,he⟩ := ih hne
    exact ⟨i,j::bs,(hi.cons j).trans (.swap _ _ _),by rw [Nat.min_eq_left (Nat.le_of_not_le w),avail,he]⟩

theorem erase_ok {a : List Job} {d r : Nat} (h : reserve a 1 d ≤ r)
    {j : Job} (hj : j ∈ a) : Reach d r (a.erase j) := by
  have p := List.perm_cons_erase hj
  have u : reserve (j :: a.erase j) 1 d ≤ r := by
    rw [reserve_le] at h ⊢
    intro x hx
    rw [← low_perm x p]
    exact h x hx
  exact (robust_iff _ _ _ _).mpr u _ (.drop j (identity_loss _ 0))

theorem cap_count {l : List Job} {x M : Nat} (bound : ∀ j ∈ l, segment x j ≤ M) :
    covered x l ≤ num (fun j => startAt j < x) l * M := by
  induction l with
  | nil => simp [num, covered]
  | cons j js ih =>
    specialize ih (fun t ht => bound t (by simp [ht]))
    have g := bound j (by simp)
    rw [covered,num,Nat.add_mul]
    split
    · rw [Nat.one_mul]; omega
    · have eq : segment x j = 0 := by unfold segment; omega
      rw [Nat.zero_mul,eq]; omega

theorem credit_le_total {l : List Job} {x : Nat} :
    ∀ j ∈ l, credit x j ≤ avail x l := by
  intro j hj
  rw [invariant x (List.perm_cons_erase hj),avail]
  omega

theorem covered_eq {a b : List Job} (p : Same a b) (x : Nat) :
    covered x a = covered x b := by
  have h := endpoint_sum x a
  rw [hinge_perm x p.1,hinge_perm x p.2.2] at h
  have := endpoint_sum x b
  omega

theorem num_gains {a b : List Job} (h : Same a b) (v : Nat) :
    num (fun j => v < j.gain) a = num (fun j => v < j.gain) b :=
  transfer Job.gain (fun t => v < t) h.2.1

theorem num_ends {a b : List Job} (h : Same a b) (v : Nat) :
    num (fun j => v < endAt j) a = num (fun j => v < endAt j) b :=
  transfer endAt (fun t => v < t) h.2.2

theorem gain_end {d : Nat} {l : List Job} (h : InRange d l)
    {j : Job} (m : j ∈ l) : endAt j = startAt j + j.gain ∧ startAt j < d := by
  have g := h j m
  simp [endAt,startAt,g.1,g.2.2.1]

theorem seg_zero {d x : Nat} {l : List Job} (h : InRange d l)
    {j : Job} (m : j ∈ l) : segment x j = min j.gain (x - startAt j) := by
  simp [segment,(h j m).1]

theorem cut_paid {d x : Nat} {l : List Job} (h : InRange d l)
    {j : Job} (m : j ∈ l) (s : startAt j < x) : credit x j = j.gain := by
  unfold startAt at s
  unfold credit
  rw [if_pos s, (h j m).1,Nat.sub_zero]

/-- Truncate every gain exceeding M completely for the small-gain count. -/
def small (M g : Nat) := if g ≤ M then g else 0

def light (l : List Job) (M : Nat) : Nat :=
  ((l.map Job.gain).map (small M)).sum

theorem light_perm {a b : List Job} (M : Nat)
    (h : (a.map Job.gain).Perm (b.map Job.gain)) : light a M = light b M := by
  have aux {u v : List Nat} (p : u.Perm v) :
      (u.map (small M)).sum = (v.map (small M)).sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp only [List.map,List.sum_cons,ih]
    | swap => simp only [List.map,List.sum_cons]; omega
    | trans _ _ ih ih' => exact ih.trans ih'
  exact aux h

theorem light_cons (j : Job) (l : List Job) (M : Nat) :
    light (j::l) M = small M j.gain + light l M := by simp [light]

theorem early_light {l : List Job} {x M d : Nat} (h : InRange d l)
    (cap : ∀ j ∈ l, segment x j ≤ M) :
    avail (x-M) l ≤ light l M := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons j l ih =>
    have tail : ∀ k ∈ l, k ∈ j::l := fun k hk => by simp [hk]
    specialize ih (fun k hk => h k (tail k hk)) (fun k hk => cap k (tail k hk))
    have u := cap j (by simp)
    rw [seg_zero h (by simp)] at u
    rw [avail, light_cons]
    have z := (h j (by simp)).1
    unfold credit small
    unfold startAt at u
    split <;> split <;> omega

noncomputable def lateSmall (x M : Nat) (l : List Job) :=
  num (fun j => ¬ startAt j < x ∧ j.gain ≤ M) l

theorem light_limit {l : List Job} {d : Nat} (x M : Nat) (h : InRange d l) :
    light l M ≤ avail x l + lateSmall x M l * M := by
  unfold lateSmall
  induction l with
  | nil => simp [light,avail,num]
  | cons j js ih =>
    specialize ih (fun i hi => h i (by simp [hi]))
    rw [light_cons,avail,num,Nat.add_mul]
    by_cases hx : startAt j < x
    · rw [cut_paid h (by simp) hx, if_neg (by simp [hx]), Nat.zero_mul]
      unfold small; split <;> omega
    · by_cases g : j.gain ≤ M
      · rw [if_pos ⟨hx,g⟩,Nat.one_mul,small,if_pos g]; omega
      · rw [if_neg (by simp [g]),Nat.zero_mul,small,if_neg g]; omega

end Cracks.Fixed
