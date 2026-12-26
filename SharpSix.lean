import SixBound
namespace Cracks.Fixed
open Classical
variable {a : List Job} {b : Job} {bs : List Job} {d x r z M g Q : Nat}


def left3 (d m : Nat) : List Job := [⟨1,m,0⟩,⟨m,d-1,0⟩,⟨d-1,1,0⟩]
def right3 (d m : Nat) : List Job := [⟨1,d-1,0⟩,⟨m,1,0⟩,⟨d-1,m,0⟩]
def pad (d : Nat) (l : List Job) : Nat → List Job
  | 0 => l
  | n+1 => ⟨d-1,1,0⟩ :: pad d l n

theorem matches3 (d m : Nat) : Same (left3 d m) (right3 d m) := by
  refine ⟨.refl _,?_,?_⟩
  · change [m,d-1,1].Perm [d-1,1,m]
    exact (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))
  · change [1+m,m+(d-1),d-1+1].Perm [1+(d-1),m+1,d-1+m]
    rw [Nat.add_comm 1 (d-1), Nat.add_comm m (d-1),Nat.add_comm 1 m]
    exact (List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)

theorem grow (d n : Nat) (l : List Job) (hd : 3 ≤ d) (hl : InRange d l) :
    InRange d (pad d l n) ∧ (pad d l n).length = l.length+n ∧
    reserve (pad d l n) 1 d ≤ reserve l 1 d ∧
    low (d-1) (pad d l n) 1 = low (d-1) l 1 := by
  induction n with
  | zero => exact ⟨hl,rfl,Nat.le_refl _,rfl⟩
  | succ n ih =>
    have mono (x : Nat) : low x (pad d l n) 1 ≤ low x (pad d l n) 0 := by
      rw [zero_low]
      exact lower _ (identity_loss _ 1)
    refine ⟨?_, by simp [pad,ih.2.1,Nat.add_assoc],?_,?_⟩
    · intro j hj
      rw [pad] at hj
      rcases List.mem_cons.mp hj with rfl|m
      · simp; omega
      · exact ih.1 j m
    · apply Nat.le_trans _ ih.2.2.1
      rw [reserve_le]
      intro x hx
      have a := (reserve_le (pad d l n) 1 d _).mp (Nat.le_refl _) x hx
      have := mono x
      rw [pad,low]; simp only [Nat.zero_add]; omega
    · have := mono (d-1)
      simp only [pad,low,credit,Nat.add_zero, Nat.lt_irrefl, if_false,Nat.zero_add]
      omega

theorem growSame {a b : List Job} (p : Same a b) (d n : Nat) :
    Same (pad d a n) (pad d b n) := by
  induction n with
  | zero => exact p
  | succ n ih => exact ⟨.cons _ ih.1,.cons _ ih.2.1,.cons _ ih.2.2⟩

theorem pair_values (d m : Nat) (hd : 3 ≤ d) (hm : m=(d-1)/2) (n : Nat) :
    reserve (pad d (left3 d m) n) 1 d = d-1-m ∧
    reserve (pad d (right3 d m) n) 1 d = d-2 := by
  have pa := grow d n (left3 d m) hd (by simp [InRange,left3]; omega)
  have pb := grow d n (right3 d m) hd (by simp [InRange,right3]; omega)
  have la := (reserve_le (pad d (left3 d m) n) 1 d _).mp (Nat.le_refl _) (d-1) (by omega)
  have lb := (reserve_le (pad d (right3 d m) n) 1 d _).mp (Nat.le_refl _) (d-1) (by omega)
  rw [pa.2.2.2] at la
  rw [pb.2.2.2] at lb
  have ca : low (d-1) (left3 d m) 1 = m := by
    simp [left3,low,credit,show 1 < d-1 by omega,show m < d-1 by omega]; omega
  have cb : low (d-1) (right3 d m) 1 = 1 := by
    simp [right3,low,credit,show 1 < d-1 by omega,show m < d-1 by omega]; omega
  rw [ca] at la
  rw [cb] at lb
  constructor
  · apply Nat.le_antisymm (Nat.le_trans pa.2.2.1 _) (by omega)
    rw [reserve_le]
    intro x hx
    simp only [left3,low,credit,Nat.add_zero,Nat.sub_zero]
    repeat' first | split | omega
  · apply Nat.le_antisymm (Nat.le_trans pb.2.2.1 _) (by omega)
    rw [reserve_le]
    intro x hx
    simp only [right3,low,credit,Nat.add_zero,Nat.sub_zero]
    repeat' first | split | omega

theorem exact_six (d n : Nat) (hd : 3 ≤ d) (hn : 3 ≤ n) (hs : n ≤ 6) :
    (∀ a b : List Job, Same a b → InRange d a → InRange d b → a.length = n →
       delta a b d ≤ (d-3)/2) ∧
    ∃ a b : List Job, Same a b ∧ InRange d a ∧ InRange d b ∧ a.length = n ∧ b.length = n ∧
      delta a b d = (d-3)/2 := by
  refine ⟨fun a b p ha hb len => six_bound p ha hb (by omega),?_⟩
  let m := (d-1)/2
  have pa := grow d (n-3) (left3 d m) hd (by simp [InRange,left3,m]; omega)
  have pb := grow d (n-3) (right3 d m) hd (by simp [InRange,right3,m]; omega)
  refine ⟨_,_,growSame (matches3 d m) d (n-3),pa.1,pb.1,?_,?_,?_⟩
  · rw [pa.2.1]; simp [left3]; omega
  · rw [pb.2.1]; simp [right3]; omega
  · have := pair_values d m hd rfl (n-3)
    unfold delta; unfold m at *; omega

#print axioms exact_six
end Cracks.Fixed
