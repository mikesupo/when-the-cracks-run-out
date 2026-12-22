import Limits
namespace Cracks

def InRange (d : Nat) (js : List Job) : Prop :=
  ∀ j ∈ js, j.drain = 0 ∧ 0 < j.scratch ∧ j.scratch < d ∧ 0 < j.gain ∧ j.gain < d

theorem layers_bounded (l t n : Nat) (hl : 1 ≤ l) (ht : pt l (n+1) ≤ t) :
    InRange (t+l+1) (left l t n) ∧ InRange (t+l+1) (right l t n) := by
  induction n with
  | zero => simp [left, right, InRange]
  | succ i ih =>
    have h := step l (i+1)
    have z : 1 ≤ pt l (i+1) := by unfold pt; omega
    have e := ih (by omega)
    constructor
    · intro j hj
      simp only [left, List.mem_cons] at hj
      rcases hj with rfl | rfl | rfl | hmem
      · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
      · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
      · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
      · exact e.1 _ hmem
    · intro j hj
      simp only [right, List.mem_cons] at hj
      rcases hj with rfl | rfl | rfl | hmem
      · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
      · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
      · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
      · exact e.2 _ hmem

theorem bounded (l n : Nat) (hl : 1 ≤ l) :
    InRange (target l n) (ladderA l n) ∧ InRange (target l n) (ladderB l n) := by
  have e := layers_bounded l _ n hl (Nat.le_refl _)
  have ht : 1 ≤ pt l (n+1) := by unfold pt; omega
  unfold target
  constructor
  · intro j hj
    simp only [ladderA,List.mem_cons] at hj
    rcases hj with rfl | rfl | hm
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · exact e.1 _ hm
  · intro j hj
    simp only [ladderB,List.mem_cons] at hj
    rcases hj with rfl | rfl | hm
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
    · exact e.2 _ hm

theorem identity_loss (js : List Job) (k : Nat) : Remains k js js := by
  induction js with
  | nil => exact .nil _
  | cons j _ ih => exact .keep j ih

theorem start_needed {d f : Nat} {js : List Job} (pos : 0 < d)
    (h : InRange d js) (r : Reach d f js) : 1 ≤ f := by
  cases r with
  | stop => omega
  | @take f js j rest p ok tail =>
    have g := h j (p.mem_iff.mpr (by simp))
    omega

theorem main_result (p : Nat) (hp : 1 ≤ p) :
    ∃ a b d, Same a b ∧ 0 < d ∧ InRange d a ∧ InRange d b ∧
      (∀ f t, Reach t f a ↔ Reach t f b) ∧
      (∀ f, Reach d f a ↔ 1 ≤ f) ∧ reserve a 1 d = 1 ∧
      p*d ≤ (p+1) * (reserve b 1 d - reserve a 1 d) ∧
      reserve b 1 d - reserve a 1 d < d := by
  let n := 4*p
  let l := n+1
  let d := target l n
  have hn : 1 ≤ n := by unfold n; omega
  have hl : 1 ≤ l := by unfold l; omega
  have hd : 0 < d := by unfold d target; omega
  have he := ladder_exact l n hl hn
  have h := bounded l n hl
  have match' := ladder_match l n
  refine ⟨ladderA l n, ladderB l n, d, match', hd, h.1, h.2,
      fun f t => same_intact match' t f, ?_, he.1, ?_, ?_⟩
  · intro f
    exact ⟨start_needed hd h.1, fun hf =>
       (ladderA_iff l n f hn).mpr hf _ (identity_loss _ _)⟩
  · have form : d = n*n + (n + 2*(n+1) + 2) := by
      unfold d target pt l
      rw [Nat.succ_mul, Nat.mul_succ]; omega
    have bound : p * (n + 2*(n+1) + 2) ≤ n*n := by
      have a : n + 2*(n+1) + 2 ≤ 4*n := by unfold n; omega
      have b := Nat.mul_le_mul_left p a
      rw [← Nat.mul_assoc, Nat.mul_comm p 4] at b
      exact b
    have ga : reserve (ladderB l n) 1 d - reserve (ladderA l n) 1 d = n*n := by
      unfold d
      rw [he.1, he.2]
      unfold l
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    rw [ga, Nat.succ_mul, form, Nat.mul_add p]; omega
  · have hb := ceiling (ladderB l n) 1 d
    rw [show reserve (ladderA l n) 1 d = 1 from he.1]; omega

#print axioms bounded
#print axioms main_result
end Cracks
