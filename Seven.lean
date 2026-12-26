import FixedSize

namespace Cracks.Fixed

def sevenA : List Job :=
  [⟨1,15,0⟩,⟨15,15,0⟩,⟨29,43,0⟩,⟨43,1,0⟩,⟨50,1,0⟩,⟨50,8,0⟩,⟨43,22,0⟩]
def sevenB : List Job :=
  [⟨1,43,0⟩,⟨15,1,0⟩,⟨29,1,0⟩,⟨43,8,0⟩,⟨50,22,0⟩,⟨50,15,0⟩,⟨43,15,0⟩]

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem matched7 : Same sevenA sevenB := by
  unfold Same
  exact ⟨by decide,by decide,by decide⟩

theorem seven_case :
    sevenA.length = 7 ∧ sevenB.length = 7 ∧ Same sevenA sevenB ∧
    InRange 51 sevenA ∧ InRange 51 sevenB ∧
    reserve sevenA 0 51 = 1 ∧ reserve sevenB 0 51 = 1 ∧
    reserve sevenA 1 51 = 15 ∧ reserve sevenB 1 51 = 41 ∧
    delta sevenA sevenB 51 = 26 ∧ 51 < 2 * delta sevenA sevenB 51 := by
  refine ⟨rfl,rfl,matched7,?_,?_,?_⟩
  · simp [InRange,sevenA]
  · simp [InRange,sevenB]
  · decide

def identified (p : List Job) (e : Nat) :=
  reserve (p.filter (fun j => endAt j != e)) 0 51

def sizes7 : List Nat := [16,30,44,51,58,65,72]

theorem single_locks :
    (sevenA.map endAt).Perm sizes7 ∧ (sevenB.map endAt).Perm sizes7 ∧
    sizes7.Nodup ∧
    sizes7.map (identified sevenA) = [15,14,1,1,1,1,13] ∧
    sizes7.map (identified sevenB) = [1,1,41,1,1,1,1] := by decide

theorem minimum7 {a b : List Job} {d : Nat} (p : Same a b)
    (ha : InRange d a) (hb : InRange d b) (gap : d < 2 * delta a b d) :
    7 ≤ a.length := by
  by_cases small : a.length ≤ 3*1+3
  · have h := ceiling_fixed p ha hb (k:=1) (by decide) small; omega
  · omega

end Cracks.Fixed
