import Scope

/- The same reported source size identifies a unique occurrence in each
   pool. Even when it is the only lock, the two thresholds stay apart. -/
namespace Cracks

theorem other_sources (l t n : Nat) (hl : 1 ≤ l) (ht : pt l n < t) :
    ((right l t n).map endAt).count (1+t) = 0 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have hs := step l i
    have hi : 0 < pt l (i+1) := by unfold pt; omega
    simp only [right, List.map, List.count_cons, ih (by omega)]
    unfold endAt startAt
    simp only [Nat.add_zero, Nat.sub_zero, beq_iff_eq]
    repeat' first | split | contradiction | omega

def LockAt (js : List Job) (z : Nat) (rs : List Job) : Prop :=
  (js.map endAt).count z = 1 ∧
  ∃ pre post j, js = pre ++ j :: post ∧ endAt j = z ∧ rs = pre ++ post

theorem same_alert (l n : Nat) (hl : 1 ≤ l) (hn : 1 ≤ n) :
    ∃ a b, LockAt (ladderA l n) (1 + pt l (n+1)) a ∧
      LockAt (ladderB l n) (1 + pt l (n+1)) b ∧
      (∀ f, Reach (target l n) f a ↔ 1 ≤ f) ∧
      (∀ f, Reach (target l n) f b ↔ 1 + n*(l-1) ≤ f) := by
  cases n with
  | zero => omega
  | succ i =>
    let t := pt l (i+1+1)
    let a := Job.mk 1 l 0 :: ⟨1,l+1,0⟩ :: ⟨t,t,0⟩ :: ⟨t+l,1,0⟩ :: left l t i
    let b := Job.mk 1 l 0 :: right l t (i+1)
    have form : t = 1 + l + (i+1)*(l-1) + (i+1) := by
      unfold t
      rw [step, pt, Nat.mul_sub, Nat.mul_one]
      have h := Nat.mul_le_mul_left (i+1) hl
      rw [Nat.mul_one] at h
      omega
    have hpt : pt l (i+1) < t := by unfold t; rw [step l (i+1)]; omega
    have unique : ((ladderB l (i+1)).map endAt).count (1+t) = 1 := by
      change ((Job.mk 1 l 0 :: ⟨1,t,0⟩ :: right l t (i+1)).map endAt).count (1+t) = 1
      simp only [List.map,List.count_cons,other_sources l t (i+1) hl hpt]
      unfold endAt startAt
      simp only [Nat.add_zero,Nat.sub_zero, beq_iff_eq]
      repeat' first | split | contradiction | omega
    have ra : Remains 1 (ladderA l (i+1)) a :=
      .keep _ (.keep _ (.drop _ (identity_loss _ 0)))
    have rb : Remains 1 (ladderB l (i+1)) b :=
      .keep _ (.drop _ (identity_loss _ 0))
    refine ⟨a, b, ⟨?_, ?_⟩, ⟨unique, ?_⟩, ?_, ?_⟩
    · exact ((ladder_match l (i+1)).2.2.count_eq _).trans unique
    · refine ⟨[⟨1,l,0⟩,⟨1,l+1,0⟩], [⟨t,t,0⟩,⟨t+l,1,0⟩] ++ left l t i,
            ⟨pt l (i+1),l+1,0⟩, rfl, ?_, rfl⟩
      change pt l (i+1) + (l+1) = 1+t
      unfold t
      rw [step l (i+1)]
      omega
    · exact ⟨[⟨1,l,0⟩], right l t (i+1), ⟨1,t,0⟩, rfl, rfl, rfl⟩
    · intro f
      have range : InRange (target l (i+1)) a := by
        intro j hj
        apply (bounded l (i+1) hl).1
        simp only [ladderA,left,List.mem_cons]
        simp only [a,List.mem_cons,t] at hj
        rcases hj with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr h))
      exact ⟨start_needed (by unfold target; omega) range, fun hf =>
        (ladderA_iff l (i+1) f hn).mpr hf _ ra⟩
    · intro f
      refine ⟨fun h => ?_, fun hf => (ladderB_iff l (i+1) f hl hn).mpr hf _ rb⟩
      have z := necessary h t (by unfold target t; omega)
      rw [show b = Job.mk 1 l 0 :: right l t (i+1) from rfl, avail,
        right_exact l t (i+1) t hl hpt (by omega)] at z
      have q : credit t ⟨1,l,0⟩ = l := by simp [credit, show 1 < t by omega]
      rw [q] at z
      omega

#print axioms same_alert
end Cracks
