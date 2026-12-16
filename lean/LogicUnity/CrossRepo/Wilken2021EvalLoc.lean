import LogicUnity.CrossRepo.Wilken2021EvalHat
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
noncomputable section
variable {t a b : TSOrd} {s : List TSOrd}

/-- Adjacent μ inequalities, without any localization requirement. -/
inductive MuWalk (t a : TSOrd) : TSOrd → List TSOrd → Prop
  | start : MuWalk t a a [a]
  | step {x b s} (p : MuWalk t a x s) (h : x < b) (m : b ≤ muBase t x) :
      MuWalk t a b (s ++ [b])

private theorem walk_bounds (p : MuWalk t a b s) : a ≤ b ∧ b ∈ s ∧ ∀ x ∈ s, x ≤ b := by
  induction p with
  | start => simp
  | step _ h _ ih =>
    refine ⟨ih.1.trans h.le, by simp, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (ih.2.2 x hx).trans h.le
    exact (List.mem_singleton.mp hx).le

private theorem ancestral {c x : TSOrd} (hc : IsE1 c) (hb : IsTheta0 (baseΩ c) b)
    (hx : x < b) (hm : x ∈ locList c b) :
    ∃ i, i < locLen (baseΩ c) b ∧ loc (baseΩ c) b i = x ∧
      ∀ y ∈ locList c b, y ≤ x → y ∈ locList c x := by
  have L := baseLadder hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  have le := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have lt := le.lt_of_ne fun e => hx.ne (e.symm ▸ loc_locLen L hb)
  obtain ⟨len,eq⟩ := loc_loc L hb le
  refine ⟨i,lt,rfl,?_⟩
  intro y hy hyx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  have ji := le_of_not_gt fun h => hyx.not_gt (loc_strictMono L hb h
    (Nat.le_of_lt_succ (List.mem_range.mp hj)))
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by rw [len]; exact Nat.lt_succ_of_le ji),eq j ji⟩

private theorem thetaLoc {c x : TSOrd} (hc : IsE1 c) (hb : IsTheta0 (baseΩ c) b)
    (hm : x ∈ locList c b) : IsTheta0 (baseΩ c) x := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  cases i with
  | succ => exact loc_isTheta0 (baseLadder hc) hb (Nat.succ_pos _)
  | zero =>
    have L := baseLadder hc
    exact evalTheta hc ⟨L.principal_zero,L.zero_pos.ne'⟩ le_rfl (lt_infOp hc)

theorem MuWalk.toMax (ht : IsE1 t) (hb : IsTheta0 (baseΩ t) b) (h : t < a)
    (p : MuWalk t a b s) (sub : s ⊆ locList t b) : MaxCandidate t b s := by
  induction p with
  | start => exact .single h
  | step p hx hm ih =>
    have incl := (List.sublist_append_left _ _).subset.trans sub
    have mem := incl (walk_bounds p).2.1
    obtain ⟨i,hi,e,prev⟩ := ancestral ht hb hx mem
    refine .step hi (by rwa [e]) ?_
    rw [e]
    exact ih (thetaLoc ht hb mem) fun y hy => prev y (incl hy) ((walk_bounds p).2.2 _ hy)

theorem MuWalk.toCov (ha : IsE1 a) (hb : IsTheta0 (baseΩ a) b)
    (p : MuWalk t a b s) (sub : s ⊆ locList a b) : CovPath t a b s := by
  induction p with
  | start => exact .start
  | step p hx hm ih =>
    have incl := (List.sublist_append_left _ _).subset.trans sub
    have mem := incl (walk_bounds p).2.1
    obtain ⟨i,hi,e,prev⟩ := ancestral ha hb hx mem
    refine .step hi (by rwa [e]) ?_
    rw [e]
    exact ih (thetaLoc ha hb mem) fun y hy => prev y (incl hy) ((walk_bounds p).2.2 _ hy)

theorem maxCandidate_iff (ht : IsE1 t) (hb : IsTheta0 (baseΩ t) b) :
    MaxCandidate t b s ↔ s.Sublist (locList t b) ∧ ∃ x, t < x ∧ MuWalk t x b s := by
  refine ⟨fun p => ?_, ?_⟩
  · induction p with
    | @single b h =>
      exact ⟨List.singleton_sublist.mpr (List.mem_map.mpr ⟨_,List.mem_range.mpr
        (Nat.lt_succ_self _),loc_locLen (baseLadder ht) hb⟩),b,h,.start⟩
    | @step b i s hi hm _ ih =>
      have mem : loc (baseΩ t) b i ∈ locList t b :=
        List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi.le),rfl⟩
      obtain ⟨sub,x,hx,p⟩ := ih (thetaLoc ht hb mem)
      exact ⟨(sub.append_right _).trans (locList_step ht hb hi),x,hx,
        .step p (loc_lt_of_lt_locLen (baseLadder ht) hb hi) hm⟩
  rintro ⟨sub,x,hx,p⟩
  exact p.toMax ht hb hx sub.subset

theorem covPath_iff (ha : IsE1 a) (hb : IsTheta0 (baseΩ a) b) :
    CovPath t a b s ↔ s.Sublist (locList a b) ∧ MuWalk t a b s := by
  refine ⟨fun p => ⟨p.sublist ha hb,?_⟩, fun h => h.2.toCov ha hb h.1.subset⟩
  induction p with
  | start => exact .start
  | @step b i s hi hm _ ih =>
    have mem : loc (baseΩ a) b i ∈ locList a b :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi.le),rfl⟩
    exact .step (ih (thetaLoc ha hb mem)) (loc_lt_of_lt_locLen (baseLadder ha) hb hi) hm

#print axioms MuWalk.toMax
#print axioms MuWalk.toCov
#print axioms maxCandidate_iff
#print axioms covPath_iff
end
end LogicUnity.CrossRepo.Wilken2021
