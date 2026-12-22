import Growth
namespace Cracks

theorem low0 (x : Nat) (js : List Job) : low x js 0 = avail x js := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [low, avail, ih]

theorem low1 (x : Nat) (j : Job) (js : List Job) :
    low x (j::js) 1 = min (credit x j + low x js 1) (avail x js) := by
  rw [low, low0]

theorem lo_le (x : Nat) (js : List Job) : low x js 1 ≤ avail x js := by
  cases js with
  | nil => exact .refl
  | cons j js => rw [low1, avail]; omega

/-- Before level t, successive early jobs supply the required credit. -/
theorem left_lower (x l t n : Nat) :
    min x (pt l (n+1)) ≤ l+1 + avail x (left l t n) ∧
    min x (pt l (n+1)) ≤ 2*l+2 + low x (left l t n) 1 := by
  induction n with
  | zero =>
    have h : pt l (0+1) = l+1 := by simp [pt, Nat.add_comm]
    omega
  | succ i ih =>
    have hp := step l (i+1)
    have hl := lo_le x (left l t i)
    simp only [left, low1, avail]
    have h : pt l (i+1) < x → credit x ⟨pt l (i+1),l+1,0⟩ = l+1 := by
      intro h; simp [credit,h]
    by_cases q : pt l (i+1) < x
    · rw [h q]; omega
    · omega

theorem left_all (x l n : Nat) (hn : 1 ≤ n) (hx : x ≤ target l n) :
    x ≤ l+1 + avail x (left l (pt l (n+1)) n) ∧
    x ≤ 2*l+2 + low x (left l (pt l (n+1)) n) 1 := by
  by_cases h : x ≤ pt l (n+1)
  · have ha := left_lower x l (pt l (n+1)) n; omega
  cases n with
  | zero => omega
  | succ i =>
    have ha := left_lower x l (pt l (i+1+1)) i
    have hp := step l (i+1)
    have hl := lo_le x (left l (pt l (i+1+1)) i)
    have pp : l+1 ≤ pt l (i+1+1) := by
      have hb : 1 ≤ pt l (i+1) := by unfold pt; omega
      omega
    unfold target at hx
    simp only [left, low1, avail]
    have h1 : credit x ⟨pt l (i+1),l+1,0⟩ = l+1 := by
      simp [credit, show pt l (i+1) < x by omega]
    have h2 : credit x ⟨pt l (i+1+1),pt l (i+1+1),0⟩ = pt l (i+1+1) := by
      simp [credit, show pt l (i+1+1) < x by omega]
    rw [h1,h2]; omega

theorem left_at_one (l t n : Nat) (ht : 1 ≤ t) : avail 1 (left l t n) = 0 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have ha : 1 ≤ pt l (i+1) := by unfold pt; omega
    simp [left, avail, credit, ih, show ¬ t < 1 by omega, show ¬ t+l < 1 by omega,
       show ¬ pt l (i+1) < 1 by omega]

theorem ladderA_iff (l n f : Nat) (hn : 1 ≤ n) :
    robust (ladderA l n) 1 (target l n) f ↔ 1 ≤ f := by
  rw [robust_iff, reserve_le]
  constructor
  · intro h
    have z := h 1 (by unfold target; omega)
    have ht : 1 ≤ pt l (n+1) := by unfold pt; omega
    rw [ladderA,low1,avail,left_at_one l _ _ ht] at z
    simp [credit] at z
    omega
  · intro h x hx
    by_cases h0 : x ≤ 1
    · omega
    have t := left_all x l n hn hx
    simp only [ladderA, low1, avail, credit, Nat.add_zero, Nat.sub_zero,
       show 1 < x by omega, if_true]
    omega

theorem right_exact (l t n x : Nat) (hl : 1 ≤ l) (hx : pt l n < x) (h : x ≤ t) :
    avail x (right l t n) = n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have hp := step l i
    simp [right, avail, credit, hx, show ¬ t < x by omega, show ¬ t+l < x by omega,
       ih (by omega)] <;> omega

theorem right_early (l t n x : Nat) (hl : 1 ≤ l) :
    min x (pt l (n+1)) ≤ 1 + l + n*(l-1) + avail x (right l t n) := by
  induction n with
  | zero =>
    have h : pt l (0+1) = l+1 := by simp [pt, Nat.add_comm]
    omega
  | succ i ih =>
    have hp := step l (i+1)
    rw [Nat.succ_mul, right, avail, avail, avail]
    by_cases h : pt l (i+1) < x
    · have hh : credit x ⟨pt l (i+1),1,0⟩ = 1 := by simp [credit,h]
      rw [hh]; omega
    · omega

theorem right_rich (l t n x : Nat) (hn : 1 ≤ n) (tdef : t = pt l (n+1))
    (hx : t < x) : n + (l+1) ≤ avail x (right l t n) := by
  have main : ∀ i, pt l i < x → i ≤ avail x (right l t i) := by
    intro i
    induction i with
    | zero => intro; omega
    | succ j ih =>
      intro h
      have hh := ih (by rw [step] at h; omega)
      have he : credit x ⟨pt l (j+1),1,0⟩ = 1 := by simp [credit,h]
      rw [right, avail, he, avail, avail]; omega
  cases n with
  | zero => omega
  | succ i =>
    have h1 := step l (i+1)
    have h2 := step l i
    have h3 := main i (by omega)
    have q : credit x ⟨pt l (i+1),1,0⟩ = 1 := by
      simp [credit, show pt l (i+1) < x by omega]
    have p : credit x ⟨t,l+1,0⟩ = l+1 := by simp [credit,hx]
    rw [right, avail, q, avail, p, avail]; omega

theorem ladderB_iff (l n f : Nat) (hl : 1 ≤ l) (hn : 1 ≤ n) :
    robust (ladderB l n) 1 (target l n) f ↔ 1 + n*(l-1) ≤ f := by
  have form : pt l (n+1) = 1 + l + n*(l-1) + n := by
    rw [step, pt, Nat.mul_sub, Nat.mul_one]
    have h := Nat.mul_le_mul_left n hl
    rw [Nat.mul_one] at h
    omega
  rw [robust_iff, reserve_le]
  constructor
  · intro h
    have z := h (pt l (n+1)) (by unfold target; omega)
    have p := right_exact l (pt l (n+1)) n (pt l (n+1)) hl
      (by rw [step]; omega) (by omega)
    rw [ladderB, low1, low1, p] at z
    have q : credit (pt l (n+1)) ⟨1,l,0⟩ = l := by
      simp [credit, show 1 < pt l (n+1) by omega]
    rw [q] at z; omega
  · intro h x hx
    by_cases h0 : x ≤ 1
    · omega
    have hc : credit x ⟨1,l,0⟩ = l := by simp [credit, show 1 < x by omega]
    have hg : credit x ⟨1,pt l (n+1),0⟩ = pt l (n+1) := by
      simp [credit, show 1 < x by omega]
    rw [ladderB, low1, low1, avail, hc, hg]
    unfold target at hx
    by_cases ht : x ≤ pt l (n+1)
    · have he := right_early l (pt l (n+1)) n x hl; omega
    · have he := right_rich l (pt l (n+1)) n x hn rfl (by omega); omega

#print axioms ladderA_iff
#print axioms ladderB_iff
end Cracks
