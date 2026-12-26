import Three

/- Claude's controls for "How Many Objects Does One Lock Need?" (private 0.1).
   Imports the package unchanged. Std only, Lean 4.19.0. -/
namespace Cracks.Fixed.ClaudeControls
open Cracks Cracks.Fixed

theorem remains_zero {l rs : List Job} (h : Remains 0 l rs) : rs = l := by
  generalize hk : (0:Nat) = k at h
  induction h with
  | nil => rfl
  | @keep k js rs j _ ih => rw [ih hk]
  | @drop k js rs j _ _ => omega

/-- One deletion budget means: the list itself, or one occurrence erased (up to order). -/
theorem remains_one {l rs : List Job} (h : Remains 1 l rs) :
    rs = l ∨ ∃ j ∈ l, rs.Perm (l.erase j) := by
  generalize hk : (1:Nat) = k at h
  induction h with
  | nil => exact .inl rfl
  | @keep k js rs j h0 ih =>
    rcases ih hk with e | ⟨i, hi, p⟩
    · exact .inl (by rw [e])
    · right
      by_cases ij : j = i
      · subst ij
        refine ⟨j, by simp, ?_⟩
        rw [List.erase_cons_head]
        exact (p.cons j).trans (List.perm_cons_erase hi).symm
      · refine ⟨i, by simp [hi], ?_⟩
        have ne : (j == i) = false := by simpa using ij
        rw [List.erase_cons, ne]
        exact p.cons j
  | @drop k js rs j h0 _ =>
    have k0 : k = 0 := by omega
    subst k0
    right
    refine ⟨j, by simp, ?_⟩
    rw [List.erase_cons_head]
    have e := remains_zero h0
    subst e
    exact List.Perm.refl _

theorem reach_perm {d f : Nat} {a b : List Job} (p : a.Perm b) (h : Reach d f a) :
    Reach d f b := by
  rw [cut_iff] at h ⊢
  intro x hx
  rw [← invariant x p]
  exact h x hx

/-- Statement fidelity: reserve l 1 d is the largest of F over the intact list and
    every single erased occurrence, i.e. R(P) of Section 1. -/
theorem one_omission (l : List Job) (d f : Nat) :
    reserve l 1 d ≤ f ↔ (reserve l 0 d ≤ f ∧ ∀ j ∈ l, reserve (l.erase j) 0 d ≤ f) := by
  constructor
  · intro h
    refine ⟨(zero_iff _ _ _).mpr ((robust_iff _ _ _ _).mpr h l (identity_loss _ _)), ?_⟩
    intro j hj
    exact (zero_iff _ _ _).mpr (erase_ok h hj)
  · rintro ⟨h0, h1⟩
    apply (robust_iff _ _ _ _).mp
    intro rs hr
    rcases remains_one hr with e | ⟨j, hj, p⟩
    · rw [e]; exact (zero_iff _ _ _).mp h0
    · exact reach_perm p.symm ((zero_iff _ _ _).mp (h1 j hj))

/-- Control: Theorem A cannot demand eight objects at k = 1 (the bound 3k+4 is exact there). -/
theorem seven_exact : ∃ a b : List Job, ∃ d, Same a b ∧ InRange d a ∧ InRange d b ∧
    1*d < (1+1)*(reserve b 1 d - reserve a 1 d) ∧ a.length = 3*1+4 := by
  obtain ⟨la, _, sm, ra, rb, _, _, a1, b1, _, _⟩ := seven_case
  refine ⟨sevenA, sevenB, 51, sm, ra, rb, ?_, la⟩
  rw [a1, b1]; decide

/-- Control: the hypothesis 1 ≤ k is needed; at k = 0 three objects already separate. -/
theorem k_zero_needed : ∃ a b : List Job, ∃ d, Same a b ∧ InRange d a ∧ InRange d b ∧
    0*d < (0+1)*(reserve b 1 d - reserve a 1 d) ∧ a.length < 3*0+4 := by
  have g := three_guarantee 5 (by decide)
  have m := tri_range 5 (by decide)
  refine ⟨triA 5, triB 5, 5, tri_match 5, m.1, m.2, ?_, by decide⟩
  rw [g.1, g.2]; decide

/-- Control: Theorem C's d-3 is attained for every d ≥ 4, so it cannot be lowered. -/
theorem known_exact (d : Nat) (hd : 4 ≤ d) : ∃ a b u v : List Job, ∃ e,
    Same a b ∧ InRange d a ∧ InRange d b ∧ LockAt a e u ∧ LockAt b e v ∧
    reserve v 0 d - reserve u 0 d = d - 3 := by
  obtain ⟨_, _, sm, ra, rb, la, lb, gap, _⟩ := sharp_known d hd
  exact ⟨_, _, _, _, d, sm, ra, rb, la, lb, gap⟩

set_option maxRecDepth 6000 in
/-- Control: in the seven-job witness the worst specified lock (size 44) differs by 40,
    while the robust gap is 26. The two maxima are not the maximum of a difference. -/
theorem order_of_maxima :
    identified sevenB 44 - identified sevenA 44 = 40 ∧
    reserve sevenB 1 51 - reserve sevenA 1 51 = 26 := by
  have s := seven_case
  refine ⟨by decide, ?_⟩
  rw [s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1]

/-- The k = 1 ceiling is approached by three objects: the published three-job pair at
    D = 2m+1 has robust reserves m and 2m-1, so the gap m-1 over 2m+1 tends to one half.
    (Adding copies of the job (2m,1) to both pools keeps both reserves; checked in Python.) -/
theorem half_approached (m : Nat) (hm : 2 ≤ m) :
    Same (poolA m) (poolB m) ∧ InRange (2*m+1) (poolA m) ∧ InRange (2*m+1) (poolB m) ∧
    reserve (poolA m) 1 (2*m+1) = m ∧ reserve (poolB m) 1 (2*m+1) = 2*m-1 := by
  have h := matched m
  refine ⟨⟨.of_eq h.1, h.2.2, h.2.1⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [poolA, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
  · intro j hj
    simp only [poolB, List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
  · exact exact_val (fun f => A_one_loss m f hm)
  · refine exact_val (fun f => ?_)
    rw [B_one_loss m f hm]
    constructor <;> intro <;> omega

end Cracks.Fixed.ClaudeControls

open Cracks.Fixed.ClaudeControls
#print axioms remains_one
#print axioms one_omission
#print axioms seven_exact
#print axioms k_zero_needed
#print axioms known_exact
#print axioms order_of_maxima
#print axioms half_approached
