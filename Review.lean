import Endpoints

/- When the Cracks Run Out | Michael S. Moniz | S.A.I.L. | 0.3
   Clarifications following a manuscript dry run. -/
namespace Cracks

/-- Both tests are for all cuts at once. Their terms need not coincide. -/
theorem bridge (d f : Nat) (jobs : List Job) :
    (∀ x, x ≤ d → x ≤ f + covered x jobs) ↔ Cuts d f jobs :=
  (cap_iff d f jobs).symm.trans (cut_iff d f jobs)

/-- This equivalence survives the universal quantifier over missing jobs. -/
theorem lock_bridge (d f k : Nat) (jobs : List Job) :
    (∀ rs, Remains k jobs rs → ∀ x, x ≤ d → x ≤ f + covered x rs) ↔
      reserve jobs k d ≤ f := by
  rw [← robust_iff]
  constructor
  · exact fun h rs p => (cap_iff d f rs).mpr (h rs p)
  · exact fun h rs p => (cap_iff d f rs).mp (h rs p)

/-- The separate starts and gains do not determine intact feasibility. -/
def first : List Job := [⟨1,1,0⟩, ⟨3,2,0⟩]
def second : List Job := [⟨1,2,0⟩, ⟨3,1,0⟩]
theorem wrong_lists :
    first.map startAt = second.map startAt ∧
    (first.map Job.gain).Perm (second.map Job.gain) ∧
    ¬ Reach 3 1 first ∧ Reach 3 1 second := by
  refine ⟨rfl, .swap _ _ _, ?_, ?_⟩
  · intro h
    have z := necessary h 3 (by decide)
    revert z
    decide
  · exact .take (.refl _) (by decide) (.stop (by decide))

private theorem two_entries {a b c d : Nat} (h : [a,b].Perm [c,d]) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have mem := h.mem_iff.mp (show a ∈ [a,b] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h' | h'
  · subst c
    exact .inl ⟨rfl, by simpa using (List.perm_singleton.mp h.cons_inv)⟩
  · subst d
    have p : [a,b].Perm [a,c] := h.trans (.swap _ _ _)
    exact .inr ⟨rfl, by simpa using (List.perm_singleton.mp p.cons_inv)⟩

/-- Matching three multisets uniquely fixes two zero-drain jobs up to order. -/
theorem two_unique (s t g h u v p q : Nat)
    (hs : [s,t].Perm [u,v]) (hg : [g,h].Perm [p,q])
    (he : [s+g,t+h].Perm [u+p,v+q]) :
    [Job.mk s g 0, Job.mk t h 0].Perm [Job.mk u p 0, Job.mk v q 0] := by
  have m := two_entries hs
  have n := two_entries hg
  have r := two_entries he
  have w : (s = u ∧ g = p ∧ t = v ∧ h = q) ∨
           (s = v ∧ g = q ∧ t = u ∧ h = p) := by omega
  rcases w with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact .refl _
  · exact .swap _ _ _

theorem low_perm (x : Nat) {a b : List Job} (p : a.Perm b) (k : Nat) :
    low x a k = low x b k := by
  induction p generalizing k with
  | nil => rfl
  | cons j _ ih =>
    cases k <;> simp only [low, ih]
  | swap =>
    match k with
    | 0 | 1 | _+2 => simp only [low] <;> omega
  | trans _ _ ih ih' => exact (ih k).trans (ih' k)

/-- No two-job witness, for any target or deletion budget. -/
theorem two_reserve (s t g h u v p q k d : Nat)
    (hs : [s,t].Perm [u,v]) (hg : [g,h].Perm [p,q])
    (he : [s+g,t+h].Perm [u+p,v+q]) :
    reserve [⟨s,g,0⟩,⟨t,h,0⟩] k d = reserve [⟨u,p,0⟩,⟨v,q,0⟩] k d := by
  have m := two_unique s t g h u v p q hs hg he
  induction d with
  | zero => rfl
  | succ d ih => rw [reserve, reserve, ih, low_perm _ m]

/-- Pin the same size-17 source in each pool at m=8. -/
def afterA : List Job := [⟨1,8,0⟩,⟨8,16,0⟩]
def afterB : List Job := [⟨8,1,0⟩,⟨16,8,0⟩]
theorem specific_lock :
    (afterA.map endAt) = [9,24] ∧ (afterB.map endAt) = [9,24] ∧
    (afterA.map Job.gain).sum = 24 ∧ (afterB.map Job.gain).sum = 9 ∧
    Reach 17 8 afterA ∧ ¬ Reach 17 8 afterB := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact .take (.refl _) (by decide) (.take (.refl _) (by decide) (.stop (by decide)))
  · intro h
    have z := necessary h 16 (by decide)
    revert z
    decide

#print axioms bridge
#print axioms lock_bridge
#print axioms wrong_lists
#print axioms two_unique
#print axioms two_reserve
#print axioms specific_lock
end Cracks
