import Edges
namespace Cracks.Fixed
open Classical
variable {a : List Job} {b : Job} {bs : List Job} {d x r z M g Q : Nat}

theorem Frame.survivor (f : Frame a b bs d x r z M g Q) (pos : 0 < g) (hi : d ≤ 2*g+2) (j : Job) (hj : j ∈ bs)
    (e : startAt j < x) : j.gain < z := by
  have lm := f.limits pos hi
  unfold early at lm
  have eq := f.paid
  have u := f.em
  have p := List.perm_cons_erase hj
  unfold early at u
  rw [num_perm _ p,num,if_pos e] at u
  rw [invariant x p,avail,cut_paid f.inB hj e] at eq
  have h := count_credit (a:=bs.erase j) (d:=d) (fun i m =>
    f.inB i (List.mem_of_mem_erase m)) x
  unfold early at h
  omega

theorem Frame.two_edges (f : Frame a b bs d x r z M g Q) (pos : 0 < g) (hi : d ≤ 2*g+2)
    (zero : lateBig x M bs = 0) : early (x-M) a + 2 ≤ early x a := by
  have h := f.limits pos hi
  have w := f.budget pos
  have cut := f.cut
  have huge := f.huge
  have short := f.short
  have be := gain_end f.rb (j:=b) (by simp)
  have bspos : 0 < startAt b := by have := f.rb b (by simp); unfold startAt; omega
  have bg := f.rb b (by simp)
  have bound : ∀ j ∈ b::bs, endAt j ≤ x+g := by
    intro j hj
    have ej := gain_end f.rb hj
    rcases List.mem_cons.mp hj with rfl|m
    · omega
    · by_cases e : startAt j < x
      · have := f.survivor pos hi j m e; omega
      · have z0 := num_empty (l:=bs) (P:=fun i => ¬ startAt i < x ∧ ¬ i.gain ≤ M)
          zero j m
        omega
  have gm := f.same.2.1.mem_iff.mpr (by simp : b.gain ∈ (b::bs).map Job.gain)
  obtain ⟨i,mi,ei⟩ := List.mem_map.mp gm
  have ie := gain_end f.ra mi
  have up := f.bigA i mi (by omega)
  obtain ⟨j,mj,ej⟩ := List.mem_map.mp
    (f.same.2.2.mem_iff.mp (List.mem_map.mpr ⟨i,mi,rfl⟩))
  have := bound j mj
  have mmax : M + d = x + g + 1 := by
    have hj := gain_end f.rb mj
    rcases List.mem_cons.mp mj with rfl|m
    · omega
    · by_cases e : startAt j < x
      · have := f.survivor pos hi j m e; omega
      · have z0 := num_empty (l:=bs) (P:=fun i => ¬ startAt i < x ∧ ¬ i.gain ≤ M)
          zero j m
        omega
  have ex : endAt b = x := by omega
  obtain ⟨k,mk,ek⟩ := List.mem_map.mp
    (f.same.2.2.mem_iff.mpr (by simp : endAt b ∈ (b::bs).map endAt))
  have ke := gain_end f.ra mk
  have kg := f.ra k mk
  have ks := f.bigA k mk
  have p := List.perm_cons_erase mi
  have km : k ∈ a.erase i := (List.mem_cons.mp (p.mem_iff.mp mk)).resolve_left
    (by intro ee; rw [ee] at ek; omega)
  have q := p.trans ((List.perm_cons_erase km).cons i)
  have u := early_mono ((a.erase i).erase k) x M
  unfold early at u ⊢
  rw [num_perm _ q,num_perm (fun j => startAt j < x) q,num,
    if_neg (by omega),num,if_neg (by omega),num,if_pos (by omega),num,if_pos (by omega)]
  omega

end Cracks.Fixed
