import Alert
import Seven

namespace Cracks.Fixed

theorem zero_iff (l : List Job) (d f : Nat) :
    reserve l 0 d ≤ f ↔ Reach d f l := by
  rw [reserve_le,cut_iff]
  simp only [zero_low,Cuts]

theorem unique_head {a u : List Job} {e : Nat} (lock : LockAt a e u) :
    ∃ i, a.Perm (i::u) ∧ endAt i = e ∧ ∀ j ∈ u, endAt j ≠ e := by
  obtain ⟨count,pre,post,i,rfl,hi,rfl⟩ := lock
  have p : (pre ++ i :: post).Perm (i :: (pre ++ post)) := List.perm_middle
  refine ⟨i,p,hi,?_⟩
  have e0 := (p.map endAt).count_eq e
  rw [count,List.map_cons,List.count_cons,hi,if_pos (by simp)] at e0
  intro j hj he
  have hm : e ∈ (pre ++ post).map endAt := List.mem_map.mpr ⟨j,hj,he⟩
  have q := List.count_pos_iff.mpr hm
  omega

theorem tail_range {a u : List Job} {i : Job} {d : Nat}
    (ha : InRange d a) (p : a.Perm (i::u)) : InRange d u :=
  fun j hj => ha j (p.mem_iff.mpr (by simp [hj]))

/-- Two survivors with distinct workspaces can recover from D-2. -/
theorem two_starts {u : List Job} {j l : Job} {d : Nat}
    (h : InRange d u) (hj : j ∈ u) (hl : l ∈ u)
    (diff : startAt j ≠ startAt l) : reserve u 0 d ≤ d-2 := by
  have step (a b : Job) (ha : a ∈ u) (hb : b ∈ u) (lt : startAt a < startAt b) :
      Reach d (d-2) u := by
    have aa := h a ha
    have ab := h b hb
    have ne : b ≠ a := by intro e; rw [e] at lt; omega
    have mem := (List.perm_cons_erase ha).mem_iff.mp hb
    have mb : b ∈ u.erase a := (List.mem_cons.mp mem).resolve_left ne
    unfold startAt at lt
    exact .take (List.perm_cons_erase ha) (by omega)
      (.take (List.perm_cons_erase mb) (by omega) (.stop (by omega)))
  rw [zero_iff]
  rcases Nat.lt_or_gt_of_ne diff with h|h
  · exact step j l hj hl h
  · exact step l j hl hj h

/-- For one specified, uniquely identified source, a gap is possible only
    if both survivor lists have at least two different workspaces. -/
theorem known_bound {a b u v : List Job} {d e : Nat}
    (p : Same a b) (ha : InRange d a) (hb : InRange d b)
    (la : LockAt a e u) (lb : LockAt b e v) :
    reserve v 0 d - reserve u 0 d ≤ d-3 := by
  obtain ⟨i,pa,ei,_⟩ := unique_head la
  obtain ⟨j,pb,ej,hj⟩ := unique_head lb
  have hu := tail_range ha pa
  have hv := tail_range hb pb
  have s := (pa.map startAt).symm.trans (p.1.trans (pb.map startAt))
  have g := (pa.map Job.gain).symm.trans (p.2.1.trans (pb.map Job.gain))
  have c := (pa.map endAt).symm.trans (p.2.2.trans (pb.map endAt))
  simp only [List.map_cons,ei,ej] at s g c
  have ia := pa.mem_iff.mpr (show i ∈ i::u by simp)
  have jb := pb.mem_iff.mpr (show j ∈ j::v by simp)
  have eqi := gain_end ha ia
  have eqj := gain_end hb jb
  by_cases eq : startAt i = startAt j
  · rw [eq] at s
    have be := endpoint_invariance d (reserve u 0 d) s.cons_inv c.cons_inv
    have le := (zero_iff v _ _).mpr (be.mp ((zero_iff u _ _).mp (Nat.le_refl _)))
    omega
  · have ne : i.gain ≠ j.gain := by omega
    have a1 := (List.mem_cons.mp (s.mem_iff.mp (by simp : startAt i ∈
      startAt i :: u.map startAt))).resolve_left eq
    have a2 := (List.mem_cons.mp (g.mem_iff.mp (by simp : i.gain ∈
      i.gain :: u.map Job.gain))).resolve_left ne
    obtain ⟨l,hl,el⟩ := List.mem_map.mp a1
    obtain ⟨m,hm,em⟩ := List.mem_map.mp a2
    have em' := gain_end hv hm
    have no := hj m hm
    have bd := two_starts hv hl hm (by omega)
    have pos := start_needed (d:=d) (by have := ha i ia; omega) hu
      ((zero_iff u d _).mp (Nat.le_refl _))
    omega

end Cracks.Fixed
