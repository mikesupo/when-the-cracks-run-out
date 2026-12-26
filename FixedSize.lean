import Tails

namespace Cracks.Fixed

/-- A strict k/(k+1) gap requires at least 3k+4 occurrences per pool.
    The ordered difference uses subtraction on naturals. -/
theorem threshold {a b : List Job} {d k : Nat} (p : Same a b)
    (ha : InRange d a) (hb : InRange d b) (hk : 1 ≤ k)
    (gap : k*d < (k+1)*(reserve b 1 d - reserve a 1 d)) :
    3*k+4 ≤ a.length := by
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
  exact f.count hk high

def delta (a b : List Job) (d : Nat) :=
  max (reserve b 1 d - reserve a 1 d) (reserve a 1 d - reserve b 1 d)

/-- Symmetric form of the ceiling, including the non-strict boundary. -/
theorem ceiling_fixed {a b : List Job} {d k : Nat} (p : Same a b)
    (ha : InRange d a) (hb : InRange d b) (hk : 1 ≤ k)
    (size : a.length ≤ 3*k+3) : (k+1)*delta a b d ≤ k*d := by
  have rev : Same b a := ⟨p.1.symm,p.2.1.symm,p.2.2.symm⟩
  have len := p.1.length_eq
  simp only [List.length_map] at len
  apply Nat.le_of_not_gt
  intro bad
  unfold delta at bad
  rcases Nat.le_total (reserve a 1 d) (reserve b 1 d) with h|h
  · rw [Nat.max_eq_left (by omega)] at bad
    have := threshold p ha hb hk bad
    omega
  · rw [Nat.max_eq_right (by omega)] at bad
    have := threshold rev hb ha hk bad
    omega

theorem length_left (l t n : Nat) : (left l t n).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [left,List.length_cons,ih]; omega

theorem ladder_ineq (k n t : Nat) (hn : n=k+k+1)
    (ht : t=(k+1)*n+(k+k)) :
    k * target (t+1) n < (k+1)*(n*t) := by
  unfold target pt
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,
    Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at ht ⊢
  have eq := congrArg (fun w => w*t) hn
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm] at eq
  omega

/-- A sufficient size, by specializing the published ladder. -/
theorem attainable (k : Nat) (hk : 1 ≤ k) :
    ∃ (a b : List Job) (d : Nat), Same a b ∧ InRange d a ∧ InRange d b ∧
      a.length = 6*k+5 ∧ k*d < (k+1)*delta a b d := by
  let n := k+k+1
  let t := (k+1)*n+(k+k)
  have hh : 1 ≤ t+1 := by omega
  have hn : 1 ≤ n := by unfold n; exact Nat.succ_le_succ (by omega)
  have bds := bounded (t+1) n hh
  have val := ladder_exact (t+1) n hh hn
  refine ⟨_,_,_, ladder_match (t+1) n, bds.1,bds.2,?_,?_⟩
  · simp only [ladderA,List.length_cons,length_left]; unfold n; omega
  · unfold delta
    rw [val.1,val.2,Nat.max_eq_left (by omega),Nat.add_sub_cancel_left,Nat.add_sub_cancel]
    exact ladder_ineq k n t rfl rfl

end Cracks.Fixed
