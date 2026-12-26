import SharpSix
namespace Cracks.Fixed
open Classical
variable {a : List Job} {b : Job} {bs : List Job} {d x r z M g Q : Nat}

/-- Observation O2 from Claude Review 01, including all ties in the critical choice. -/
theorem Frame.shape (f : Frame a b bs d x r z M g Q) {k : Nat} (hk : 1 ≤ k) (gap : k*Q < g) :
    (early x a ≤ k+2 → 4*k+3 ≤ a.length) ∧
    (k = 2 → a.length = 10 →
      early x a = 5 ∧ lateSmall x M bs = 3 ∧ lateBig x M bs = 2) := by
  have part := partition_num bs (fun j => startAt j < x) (fun j => j.gain ≤ M)
  change early x bs + lateSmall x M bs + lateBig x M bs = bs.length at part
  have len := f.same.1.length_eq
  simp only [List.length_map,List.length_cons] at len
  have := f.em
  have := f.small_count hk gap
  have := f.big_count hk gap
  have u : k+2 ≤ early x a := (f.early_counts hk gap).1
  have first : early x a ≤ k+2 → 4*k+3 ≤ a.length := by
    intro few
    have := f.extra hk gap few
    omega
  exact ⟨first, by intros; omega⟩

theorem ten_shape {a b : List Job} {d : Nat} (p : Same a b)
    (ha : InRange d a) (hb : InRange d b) (n : a.length = 10)
    (gap : 2*d < 3*(reserve b 1 d - reserve a 1 d)) :
    ∃ (i : Job) (bs : List Job) (x M : Nat), b.Perm (i::bs) ∧
      Frame a i bs d x (reserve a 1 d) (low x b 1) M (reserve b 1 d - reserve a 1 d)
        (d-(reserve b 1 d - reserve a 1 d)) ∧ early x a = 5 ∧
        lateSmall x M bs = 3 ∧ lateBig x M bs = 2 := by
  let k := 2
  let r := reserve a 1 d
  let g := reserve b 1 d - r
  let Q := d-g
  change k*d < (k+1)*g at gap
  have top := ceiling b 1 d
  have gg : 0 < g := by
    by_cases h : g = 0
    · rw [h,Nat.mul_zero] at gap; omega
    · omega
  have ttl : d = g+Q := by unfold Q g; omega
  have high : k*Q < g := by
    rw [Nat.succ_mul] at gap
    have e : k*d = k*g+k*Q := by rw [ttl, Nat.mul_add]
    omega
  have eq : reserve b 1 d = g+r := by unfold g at *; omega
  obtain ⟨x,hx,hcut⟩ := hit_cut b d (by omega)
  have ne : b ≠ [] := by
    intro e
    have len := p.1.length_eq
    simp [e] at len
    unfold g r at gg
    simp [e,len] at gg
  obtain ⟨i,bs,pb,hz⟩ := one_pivot b x ne
  have ss : Same a (i::bs) :=
    ⟨p.1.trans (pb.map startAt),p.2.1.trans (pb.map Job.gain),p.2.2.trans (pb.map endAt)⟩
  obtain ⟨M,f⟩ := make_frame (x:=x) (r:=r) (z:=low x b 1) ss ha
    (fun j hj => hb j (pb.mem_iff.mpr hj)) (Nat.le_refl _) gg (by omega) ttl hx hz.symm

  exact ⟨i,bs,x,M,pb,f,(f.shape (by decide) high).2 rfl n⟩

#print axioms ten_shape
end Cracks.Fixed
