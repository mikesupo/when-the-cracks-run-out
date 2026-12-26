import Slice
namespace Cracks.Fixed
open Classical
variable {a : List Job} {b : Job} {bs : List Job} {d x r z M g Q : Nat}


theorem Frame.seven (f : Frame a b bs d x r z M g Q) (pos : 0 < g) (hi : d ≤ 2*g+2) : 7 ≤ a.length := by
  have part := partition_num bs (fun j => startAt j < x) (fun j => j.gain ≤ M)
  change early x bs + lateSmall x M bs + lateBig x M bs = bs.length at part
  have len := f.same.1.length_eq
  simp only [List.length_map,List.length_cons] at len
  have u := f.em
  have l := f.limits pos hi
  have s := f.twoSmall pos hi
  have t := f.thin pos hi
  have e := f.two_edges pos hi
  by_cases c : early x a ≤ 3
  · specialize t (.inl c)
    by_cases z0 : lateBig x M bs = 0
    · specialize e z0; omega
    · omega
  · by_cases z0 : lateBig x M bs = 0
    · specialize e z0
      by_cases few : early (x-M) a ≤ 2
      · specialize t (.inr few); omega
      · omega
    · omega

theorem small_ordered {a b : List Job} (p : Same a b)
    (ha : InRange d a) (hb : InRange d b) (size : a.length ≤ 6) :
    reserve b 1 d - reserve a 1 d ≤ (d-3)/2 := by
  apply Nat.le_of_not_gt
  intro bad
  let r := reserve a 1 d
  let g := reserve b 1 d - r
  let Q := d-g
  have top := ceiling b 1 d
  have gg : 0 < g := by unfold g r; omega
  have ttl : d = g+Q := by unfold Q g; omega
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
  have := f.seven gg (by unfold g r; omega)
  omega

/-- Claude Review 01 observation O4, with truncation for D below three. -/
theorem six_bound {a b : List Job} (p : Same a b)
    (ha : InRange d a) (hb : InRange d b) (size : a.length ≤ 6) :
    delta a b d ≤ (d-3)/2 := by
  have rev : Same b a := ⟨p.1.symm,p.2.1.symm,p.2.2.symm⟩
  have len := p.1.length_eq
  simp only [List.length_map] at len
  exact Nat.max_le.mpr ⟨small_ordered p ha hb size,small_ordered rev hb ha (by omega)⟩

#print axioms six_bound
end Cracks.Fixed
