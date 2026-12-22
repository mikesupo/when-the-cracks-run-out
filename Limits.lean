import Bounds
namespace Cracks

theorem exact_val {js : List Job} {k d r : Nat}
    (h : ∀ f, robust js k d f ↔ r ≤ f) : reserve js k d = r := by
  have h' (f : Nat) := (robust_iff js k d f).symm.trans (h f)
  exact Nat.le_antisymm ((h' r).mpr (by omega)) ((h' _).mp (Nat.le_refl _))

theorem four_exact (m : Nat) (hm : 2 ≤ m) :
    reserve (fourA m) 1 (2*m) = 1 ∧ reserve (fourB m) 1 (2*m) = m :=
  ⟨exact_val (fun f => fourA_iff m f hm), exact_val (fun f => fourB_iff m f hm)⟩

theorem ladder_exact (l n : Nat) (hl : 1 ≤ l) (hn : 1 ≤ n) :
    reserve (ladderA l n) 1 (target l n) = 1 ∧
    reserve (ladderB l n) 1 (target l n) = 1+n*(l-1) :=
  ⟨exact_val (fun f => ladderA_iff l n f hn), exact_val (fun f => ladderB_iff l n f hl hn)⟩

/-- Every target caps the reserve. -/
theorem ceiling (jobs : List Job) (k d : Nat) : reserve jobs k d ≤ d :=
  (reserve_le _ _ _ _).mpr (fun x h => by omega)

/-- For each positive integer p the normalized gap is at least p/(p+1). -/
theorem normalized (p : Nat) (hp : 1 ≤ p) :
    ∃ a b d, Same a b ∧ 0 < d ∧ reserve a 1 d = 1 ∧
      p*d ≤ (p+1) * (reserve b 1 d - reserve a 1 d) := by
  let n := 4*p
  have hn : 1 ≤ n := by unfold n; omega
  have hl : 1 ≤ n+1 := by omega
  let d := target (n+1) n
  have form : d = n*n + (n + 2*(n+1) + 2) := by
    unfold d target pt
    rw [Nat.succ_mul, Nat.mul_succ]
    omega
  have he := ladder_exact (n+1) n hl hn
  refine ⟨ladderA (n+1) n, ladderB (n+1) n, d, ladder_match _ _, by omega, he.1, ?_⟩
  have bound : p * (n + 2*(n+1) + 2) ≤ n*n := by
    have a : n + 2*(n+1) + 2 ≤ 4*n := by unfold n; omega
    have b := Nat.mul_le_mul_left p a
    rw [← Nat.mul_assoc, Nat.mul_comm p 4] at b
    exact b
  have ga : reserve (ladderB (n+1) n) 1 d - reserve (ladderA (n+1) n) 1 d = n*n := by
    unfold d
    rw [he.1, he.2, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  rw [ga, Nat.succ_mul, form, Nat.mul_add p]
  omega

theorem example100 :
    Same (ladderA 14 5) (ladderB 14 5) ∧ target 14 5 = 100 ∧
    reserve (ladderA 14 5) 1 100 = 1 ∧ reserve (ladderB 14 5) 1 100 = 66 :=
  ⟨ladder_match _ _, rfl, ladder_exact 14 5 (by decide) (by decide)⟩

#print axioms four_exact
#print axioms ladder_exact
#print axioms ceiling
#print axioms normalized
#print axioms example100
end Cracks
