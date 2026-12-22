import Cracks

/- When the Cracks Run Out | Michael S. Moniz | S.A.I.L. | 0.2
   Start and end levels may be sorted independently for a full list.
   The one-deletion case needs more information. -/
namespace Cracks

def startAt (j : Job) := j.scratch + j.drain
def endAt (j : Job) := startAt j + (j.gain - j.drain)

def segment (x : Nat) (j : Job) : Nat :=
  min (j.gain - j.drain) (x - startAt j)

def covered (x : Nat) : List Job → Nat
  | [] => 0
  | j :: js => segment x j + covered x js

theorem covered_perm (x : Nat) {a b : List Job} (p : a.Perm b) :
    covered x a = covered x b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [covered, ih]
  | swap => simp only [covered]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem cap_necessary {d f : Nat} {js : List Job} (h : Reach d f js)
    (x : Nat) (hx : x ≤ d) : x ≤ f + covered x js := by
  induction h with
  | stop ok => omega
  | @take f js j rest p ok _ ih =>
    rw [covered_perm x p, covered]
    unfold segment startAt
    omega

theorem cap_le (x : Nat) (js : List Job) : covered x js ≤ avail x js := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    simp only [covered, segment, startAt, avail, credit]
    split <;> omega

theorem cap_iff (d f : Nat) (js : List Job) :
    Reach d f js ↔ ∀ x, x ≤ d → x ≤ f + covered x js := by
  constructor
  · exact fun h => cap_necessary h
  · intro h
    apply (cut_iff d f js).mpr
    exact fun x hx => Nat.le_trans (h x hx) (Nat.add_le_add_left (cap_le x js) f)

def hinge (x : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => (x - n) + hinge x ns

theorem hinge_perm (x : Nat) {a b : List Nat} (p : a.Perm b) :
    hinge x a = hinge x b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [hinge, ih]
  | swap => simp only [hinge]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem endpoint_sum (x : Nat) (js : List Job) :
    covered x js + hinge x (js.map endAt) = hinge x (js.map startAt) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map, covered, hinge, segment]
    have e : endAt j = startAt j + (j.gain - j.drain) := rfl
    omega

theorem endpoint_test (d f : Nat) (js : List Job) :
    Reach d f js ↔ ∀ x, x ≤ d →
      x + hinge x (js.map endAt) ≤ f + hinge x (js.map startAt) := by
  rw [cap_iff]
  constructor <;> intro h x hx <;> specialize h x hx <;>
    have eq := endpoint_sum x js <;> omega

theorem endpoint_invariance (d f : Nat) {a b : List Job}
    (starts : (a.map startAt).Perm (b.map startAt))
    (ends : (a.map endAt).Perm (b.map endAt)) :
    Reach d f a ↔ Reach d f b := by
  rw [endpoint_test, endpoint_test]
  exact forall_congr' fun x => by rw [hinge_perm x starts, hinge_perm x ends]

def poolA (m : Nat) : List Job := [⟨1,m,0⟩, ⟨m,2*m,0⟩, ⟨2*m,1,0⟩]
def poolB (m : Nat) : List Job := [⟨1,2*m,0⟩, ⟨m,1,0⟩, ⟨2*m,m,0⟩]

theorem matched (m : Nat) :
    (poolA m).map startAt = (poolB m).map startAt ∧
    ((poolA m).map endAt).Perm ((poolB m).map endAt) ∧
    ((poolA m).map Job.gain).Perm ((poolB m).map Job.gain) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [poolA, poolB, List.map, endAt, startAt, Nat.add_zero, Nat.sub_zero]
    rw [Nat.add_comm (2*m) 1, Nat.add_comm m 1, Nat.add_comm (2*m) m]
    exact (List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)
  · exact (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))

theorem all_levels (m d f : Nat) : Reach d f (poolA m) ↔ Reach d f (poolB m) :=
  endpoint_invariance d f (List.Perm.of_eq (matched m).1) (matched m).2.1

theorem no_loss (m f : Nat) (hm : 2 ≤ m) :
    Reach (2*m+1) f (poolA m) ↔ 1 ≤ f := by
  rw [cut_iff]
  constructor
  · intro h
    have z := h 1 (by omega)
    simp [poolA, avail, credit, show ¬ m < 1 by omega, show ¬ 2*m < 1 by omega] at z
    omega
  · intro h x hx
    simp only [poolA, avail, credit, Nat.add_zero, Nat.sub_zero]
    split <;> split <;> split <;> omega

theorem A_one_loss (m f : Nat) (hm : 2 ≤ m) :
    robust (poolA m) 1 (2*m+1) f ↔ m ≤ f := by
  rw [robust_iff, reserve_le]
  constructor
  · intro h
    have z := h m (by omega)
    simp [poolA, low, credit, show ¬ 2*m < m by omega] at z
    omega
  · intro h x hx
    simp only [poolA, low, credit, Nat.add_zero, Nat.sub_zero]
    split <;> split <;> split <;> omega

theorem B_one_loss (m f : Nat) (hm : 2 ≤ m) :
    robust (poolB m) 1 (2*m+1) f ↔ 2*m ≤ f+1 := by
  rw [robust_iff, reserve_le]
  constructor
  · intro h
    have z := h (2*m) (by omega)
    simp [poolB, low, credit, show m < 2*m by omega, show 1 < 2*m by omega] at z
    omega
  · intro h x hx
    simp only [poolB, low, credit, Nat.add_zero, Nat.sub_zero]
    split <;> split <;> split <;> omega

#print axioms endpoint_test
#print axioms endpoint_invariance
#print axioms matched
#print axioms all_levels
#print axioms no_loss
#print axioms A_one_loss
#print axioms B_one_loss
end Cracks
