import Review
namespace Cracks

def scale (t : Nat) (js : List Job) : List Job :=
  js.map fun j => ⟨t*j.scratch, t*j.gain, t*j.drain⟩

theorem mulmin (t a b : Nat) : min (t*a) (t*b) = t * min a b := by
  by_cases h : a ≤ b
  · have hh := Nat.mul_le_mul_left t h
    rw [show min a b = a by omega, show min (t*a) (t*b) = t*a by omega]
  · have hh := Nat.mul_le_mul_left t (show b ≤ a by omega)
    rw [show min a b = b by omega, show min (t*a) (t*b) = t*b by omega]

theorem scaled_low (t i x k : Nat) (js : List Job)
    (h0 : t*i < x) (h1 : x ≤ t*(i+1)) :
    low x (scale t js) k = t * low (i+1) js k := by
  have aux (j : Job) :
      credit x ⟨t*j.scratch,t*j.gain,t*j.drain⟩ = t * credit (i+1) j := by
    have iff' : t*j.scratch + t*j.drain < x ↔ j.scratch + j.drain < i+1 := by
      rw [← Nat.mul_add]
      constructor
      · intro ha; by_cases h : i+1 ≤ j.scratch+j.drain
        · have z := Nat.mul_le_mul_left t h; omega
        · omega
      · intro h; have z := Nat.mul_le_mul_left t (show j.scratch+j.drain ≤ i by omega); omega
    simp only [credit, iff']
    split <;> simp [Nat.mul_sub]
  induction js generalizing k with
  | nil => simp [scale, low]
  | cons j js ih =>
    have ha : scale t (j::js) = ⟨t*j.scratch,t*j.gain,t*j.drain⟩ :: scale t js := rfl
    cases k <;> simp only [ha, low, aux, ih, ← Nat.mul_add, mulmin]

theorem scaled (t d k : Nat) (js : List Job) (ht : 0 < t) :
    reserve (scale t js) k (t*d) = t * reserve js k d := by
  induction d with
  | zero => simp [reserve]
  | succ i ih =>
    have u : reserve (scale t js) k (t*(i+1)) ≤ t * reserve js k (i+1) := by
      apply (reserve_le _ _ _ _).mpr
      intro x hx
      by_cases a : x ≤ t*i
      · have v := (reserve_le _ _ _ _).mp (Nat.le_refl (reserve (scale t js) k (t*i))) x a
        rw [ih] at v
        have w := Nat.mul_le_mul_left t (show reserve js k i ≤ reserve js k (i+1) by
          rw [reserve]; omega)
        omega
      · rw [scaled_low t i x k js (by omega) hx]
        have v := (reserve_le _ _ _ _).mp (Nat.le_refl (reserve js k (i+1))) (i+1) (by omega)
        have w := Nat.mul_le_mul_left t v
        rw [Nat.mul_add t (reserve js k (i+1))] at w; omega
    apply Nat.le_antisymm u
    have vv := (reserve_le _ _ _ _).mp
      (Nat.le_refl (reserve (scale t js) k (t*(i+1))))
    have ht' : t*i < t*(i+1) := by rw [Nat.mul_succ]; omega
    have w := vv (t*(i+1)) (by omega)
    rw [scaled_low t i _ k js ht' (by omega)] at w
    have v : t * reserve js k i ≤ reserve (scale t js) k (t*(i+1)) := by
      rw [← ih]
      exact (reserve_le _ _ _ _).mpr (fun y hy => vv y (by omega))
    rw [reserve]
    by_cases h : i+1-low (i+1) js k ≤ reserve js k i
    · rw [show max (reserve js k i) (i+1-low (i+1) js k) = reserve js k i by omega]
      exact v
    · rw [show max (reserve js k i) (i+1-low (i+1) js k) = i+1-low (i+1) js k by omega,
         Nat.mul_sub]
      omega

/-- If the credits have been placed in descending order, skipping the
    first k exactly computes the surviving minimum. -/
theorem top_sorted (x k : Nat) (js : List Job)
    (h : js.Pairwise (fun a b => credit x a ≥ credit x b)) :
    low x js k = avail x (js.drop k) := by
  induction js generalizing k with
  | nil => simp [low, avail]
  | cons j js ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    cases k with
    | zero => simp only [low, List.drop_zero, avail, ih 0 tail]
    | succ k =>
      rw [low, ih (k+1) tail, ih k tail, List.drop_succ_cons]
      have a : ∀ y ∈ js.drop k, credit x j ≥ credit x y :=
        fun y hy => head y (List.mem_of_mem_drop hy)
      rw [show js.drop (k+1) = (js.drop k).drop 1 by rw [List.drop_drop]]
      generalize js.drop k = l at a ⊢
      cases l with
      | nil => simp [avail]
      | cons z zs =>
        have hz := a z (by simp)
        simp only [List.drop_succ_cons, List.drop_zero, avail]
        omega

theorem top_k (x k : Nat) (js sorted : List Job) (p : js.Perm sorted)
    (h : sorted.Pairwise (fun a b => credit x a ≥ credit x b)) :
    low x js k = avail x (sorted.drop k) :=
  (low_perm x p k).trans (top_sorted x k sorted h)

#print axioms scaled
#print axioms top_k
end Cracks
