import Std

/- When the Cracks Run Out • Michael S. Moniz • S.A.I.L.
   A discrete, single-pool model with observed failures before scheduling.
   Jobs are independent occurrences, even if they have equal fields. -/
namespace Cracks

structure Job where
  scratch : Nat
  gain : Nat
  drain : Nat
  deriving Repr, DecidableEq

def credit (x : Nat) (j : Job) : Nat :=
  if j.scratch + j.drain < x then j.gain - j.drain else 0

def avail (x : Nat) : List Job → Nat
  | [] => 0
  | j :: js => credit x j + avail x js

theorem invariant (x : Nat) {a b : List Job} (p : a.Perm b) :
    avail x a = avail x b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [avail, ih]
  | swap => simp only [avail]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

inductive Reach (d : Nat) : Nat → List Job → Prop where
  | stop {f js} (ok : d ≤ f) : Reach d f js
  | take {f js j rest} (p : List.Perm js (j :: rest))
      (ok : j.scratch + j.drain ≤ f) (tail : Reach d (f + j.gain - j.drain) rest) : Reach d f js

def Cuts (d f : Nat) (js : List Job) : Prop :=
  ∀ x, x ≤ d → x ≤ f + avail x js

theorem necessary {d f : Nat} {js : List Job} (h : Reach d f js) : Cuts d f js := by
  induction h with
  | stop ok => intro x hx; omega
  | @take f js j rest p ok _ ih =>
    intro x hx
    rw [invariant x p, avail]
    specialize ih x hx
    unfold credit
    split <;> omega

theorem pick {x : Nat} {js : List Job} (h : 0 < avail x js) :
    ∃ j rest, js.Perm (j :: rest) ∧ 0 < credit x j := by
  induction js with
  | nil => simp [avail] at h
  | cons j js ih =>
    by_cases hj : 0 < credit x j
    · exact ⟨j, js, .refl _, hj⟩
    · have z : credit x j = 0 := by omega
      simp [avail, z] at h
      obtain ⟨a, r, p, ha⟩ := ih h
      exact ⟨a, j :: r, (p.cons j).trans (.swap _ _ _), ha⟩

theorem sufficient {n d f : Nat} {js : List Job} (len : js.length ≤ n)
    (c : Cuts d f js) : Reach d f js := by
  induction n generalizing f js with
  | zero =>
    have e : js = [] := by simpa using len
    have h := c d (by omega)
    rw [e, avail] at h
    exact .stop (by omega)
  | succ n ih =>
    by_cases done : d ≤ f
    · exact .stop done
    have h := c (f+1) (by omega)
    obtain ⟨j, rest, p, hj⟩ := pick (x := f+1) (js := js) (by omega)
    unfold credit at hj
    split at hj <;> try omega
    apply Reach.take p (by omega)
    apply ih
    · have hp := p.length_eq
      rw [List.length_cons] at hp
      omega
    · intro x hx
      have b := c x hx
      rw [invariant x p, avail] at b
      unfold credit at b
      split at b <;> omega

theorem cut_iff (d f : Nat) (js : List Job) : Reach d f js ↔ Cuts d f js :=
  ⟨necessary, sufficient (Nat.le_refl js.length)⟩

/-- At most k entries of the original job list are deleted. -/
inductive Remains : Nat → List Job → List Job → Prop where
  | nil (k) : Remains k [] []
  | keep {k js rs} (j) : Remains k js rs → Remains k (j :: js) (j :: rs)
  | drop {k js rs} (j) : Remains k js rs → Remains (k+1) (j :: js) rs

/-- Least surviving credit below a fixed cut, by keep/drop recursion. -/
def low (x : Nat) : List Job → Nat → Nat
  | [], _ => 0
  | j :: js, 0 => credit x j + low x js 0
  | j :: js, k+1 => min (credit x j + low x js (k+1)) (low x js k)

theorem lower (x : Nat) {js rs : List Job} {k : Nat} (p : Remains k js rs) :
    low x js k ≤ avail x rs := by
  induction p with
  | nil => simp [low, avail]
  | @keep k js rs j _ ih => cases k <;> simp only [low, avail] <;> omega
  | drop j _ ih => simp only [low]; omega

theorem attained (x : Nat) (js : List Job) (k : Nat) :
    ∃ rs, Remains k js rs ∧ avail x rs = low x js k := by
  induction js generalizing k with
  | nil => exact ⟨[], .nil _, rfl⟩
  | cons j js ih =>
    obtain ⟨a, pa, ea⟩ := ih k
    cases k with
    | zero => exact ⟨j :: a, .keep j pa, by simp [low, avail, ea]⟩
    | succ k =>
      obtain ⟨b, pb, eb⟩ := ih k
      by_cases h : credit x j + low x js (k+1) ≤ low x js k
      · exact ⟨j :: a, .keep j pa, by rw [low, avail, ea]; omega⟩
      · exact ⟨b, .drop j pb, by rw [low, eb]; omega⟩

def robust (js : List Job) (k d f : Nat) : Prop :=
  ∀ rs, Remains k js rs → Reach d f rs

def reserve (js : List Job) (k : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => max (reserve js k d) ((d+1) - low (d+1) js k)

theorem reserve_le (js : List Job) (k d f : Nat) :
    reserve js k d ≤ f ↔ ∀ x, x ≤ d → x ≤ f + low x js k := by
  induction d with
  | zero => simp [reserve]
  | succ d ih =>
    rw [reserve, Nat.max_le, ih, Nat.sub_le_iff_le_add]
    constructor
    · rintro ⟨a,b⟩ x hx
      by_cases h : x ≤ d
      · exact a x h
      · have e : x = d+1 := by omega
        exact e.symm ▸ b
    · intro h
      exact ⟨fun x hx => h x (by omega), h _ (by omega)⟩

theorem robust_iff (js : List Job) (k d f : Nat) :
    robust js k d f ↔ reserve js k d ≤ f := by
  rw [reserve_le]
  constructor
  · intro h x hx
    obtain ⟨rs, p, eq⟩ := attained x js k
    rw [← eq]
    exact necessary (h rs p) x hx
  · intro h rs p
    apply (cut_iff _ _ _).mpr
    intro x hx
    exact Nat.le_trans (h x hx) (Nat.add_le_add_left (lower x p) f)

/-- Withdrawal of b free blocks while the other parameters remain fixed. -/
theorem safe_withdrawal (js : List Job) (k d f b : Nat) (within : b ≤ f) :
    robust js k d (f-b) ↔ reserve js k d + b ≤ f := by
  rw [robust_iff]; omega

/-- One time unit of exposure per action, or an individual duration t.
    Replace the original drains with r times duration. -/
def paced (js : List Job) (time : Job → Nat) (r : Nat) :=
  js.map fun j => {j with drain := r * time j}

theorem fewer_gains (x : Nat) (js : List Job) (time : Job → Nat) (k r q : Nat)
    (rq : r ≤ q) : low x (paced js time q) k ≤ low x (paced js time r) k := by
  induction js generalizing k with
  | nil => simp [paced, low]
  | cons j js ih =>
    have mul := Nat.mul_le_mul_right (time j) rq
    have h := ih k
    cases k with
    | zero =>
      simp only [paced, List.map, low, credit] at h ⊢
      split <;> split <;> omega
    | succ k =>
      have h' := ih k
      simp only [paced, List.map, low, credit] at h h' ⊢
      split <;> split <;> omega

theorem rate_monotone (js : List Job) (time : Job → Nat) (k d r q : Nat)
    (rq : r ≤ q) : reserve (paced js time r) k d ≤ reserve (paced js time q) k d := by
  apply (reserve_le _ _ _ _).mpr
  intro x hx
  have h := (reserve_le (paced js time q) k d _).mp (Nat.le_refl _) x hx
  exact Nat.le_trans h (Nat.add_le_add_left (fewer_gains x js time k r q rq) _)

#print axioms rate_monotone


/-- If two jobs have the same drain, attaching the larger release to
    the smaller scratch requirement improves every worst-case cut. -/
theorem pair_low (x a b u v t : Nat) (ab : a ≤ b) (uv : u ≤ v)
    (tail : List Job) (k : Nat) :
    low x (⟨a,u,t⟩ :: ⟨b,v,t⟩ :: tail) k ≤
    low x (⟨a,v,t⟩ :: ⟨b,u,t⟩ :: tail) k := by
  by_cases hb : b + t < x
  · have ha : a + t < x := by omega
    match k with
    | 0 | 1 | _+2 => simp only [low, credit, ha, hb, if_true] <;> omega
  · by_cases ha : a + t < x
    · match k with
      | 0 | 1 | _+2 => simp only [low, credit, ha, hb, if_true, if_false] <;> omega
    · match k with
      | 0 | 1 | _+2 => simp only [low, credit, ha, hb, if_false] <;> omega

theorem prefix_low (x : Nat) (l r : List Job) (h : ∀ k, low x l k ≤ low x r k)
    (pref : List Job) (k : Nat) : low x (pref ++ l) k ≤ low x (pref ++ r) k := by
  induction pref generalizing k with
  | nil => exact h k
  | cons j js ih =>
    have g := ih k
    cases k with
    | zero => simp only [List.cons_append, low]; omega
    | succ k => have z := ih k; simp only [List.cons_append, low]; omega

theorem pair_exchange (a b u v t : Nat) (ab : a ≤ b) (uv : u ≤ v)
    (pref tail : List Job) (k d : Nat) :
    reserve (pref ++ (⟨a,v,t⟩ :: ⟨b,u,t⟩ :: tail)) k d ≤
    reserve (pref ++ (⟨a,u,t⟩ :: ⟨b,v,t⟩ :: tail)) k d := by
  apply (reserve_le _ _ _ _).mpr
  intro x hx
  have h := (reserve_le (pref ++ (⟨a,u,t⟩ :: ⟨b,v,t⟩ :: tail)) k d _).mp
    (Nat.le_refl _) x hx
  exact Nat.le_trans h (Nat.add_le_add_left
    (prefix_low x _ _ (pair_low x a b u v t ab uv tail) pref k) _)

#print axioms pair_exchange


/-- Equal initial resources, equal marginal lists, opposite outcomes. -/
def stalled : List Job := [⟨2,3,0⟩, ⟨5,4,0⟩, ⟨10,6,0⟩]
def active : List Job := [⟨2,6,0⟩, ⟨5,4,0⟩, ⟨10,3,0⟩]
theorem paired : ¬ robust stalled 0 12 2 ∧ robust active 0 12 2 := by
  rw [robust_iff, robust_iff]
  decide

/-- Unequal drain can reverse the comparison for gross gains. -/
theorem unequal : robust [⟨1,1,2⟩, ⟨2,2,1⟩] 0 4 3 ∧
    ¬ robust [⟨1,2,2⟩, ⟨2,1,1⟩] 0 4 3 := by
  rw [robust_iff, robust_iff]
  decide

#print axioms paired
#print axioms unequal


def demo : List Job := [⟨2,3,0⟩, ⟨4,4,0⟩, ⟨7,6,0⟩]
#eval (List.range 4).map (fun k => reserve demo k 12)
#print axioms cut_iff
#print axioms robust_iff
#print axioms safe_withdrawal
end Cracks
