import LogicUnity.CrossRepo.Wilken2021EvalMNF
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
noncomputable section
open scoped Classical

/-- A path in the localization tree. Every edge goes from a proper localization
ancestor to its descendant; `loc_loc` identifies all earlier ancestors. -/
inductive CovPath (t a : TSOrd) : TSOrd → List TSOrd → Prop
  | start : CovPath t a a [a]
  | step {b i s} (hi : i < locLen (baseΩ a) b)
      (hm : b ≤ muBase t (loc (baseΩ a) b i))
      (p : CovPath t a (loc (baseΩ a) b i) s) : CovPath t a b (s ++ [b])

inductive MaxCandidate (t : TSOrd) : TSOrd → List TSOrd → Prop
  | single {b} (h : t < b) : MaxCandidate t b [b]
  | step {b i s} (hi : i < locLen (baseΩ t) b)
      (hm : b ≤ muBase t (loc (baseΩ t) b i))
      (p : MaxCandidate t (loc (baseΩ t) b i) s) : MaxCandidate t b (s ++ [b])

def IsMaxCov (t b : TSOrd) (s : List TSOrd) := MaxCandidate t b s ∧
  ∀ r, MaxCandidate t b r → r.length ≤ s.length

def IsMinCov (t a b : TSOrd) (s : List TSOrd) := CovPath t a b s ∧
  ∀ r, CovPath t a b r → s.length ≤ r.length

def MtsEdge (t a b : TSOrd) (i : ℕ) := i < locLen (baseΩ a) b ∧
  loc (baseΩ a) b i < b ∧ b ≤ muBase t (loc (baseΩ a) b i)

def mts (t a b : TSOrd) : List TSOrd :=
  if h : ∃ i, MtsEdge t a b i then
    have := (Nat.find_spec h).2.1
    mts t a (loc (baseΩ a) b (Nat.find h)) ++ [b]
  else [a]
termination_by b

variable {t a b : TSOrd} {s : List TSOrd}

theorem mts_last_iff : (mts t a b).getLast? = some b ↔ b = a ∨ ∃ i, MtsEdge t a b i := by
  rw [mts.eq_def]
  split <;> simp_all [eq_comm]

theorem mts_direct (ha : IsE1 a) (hb : IsTheta0 (baseΩ a) b) (hab : a < b)
    (hm : b ≤ muBase t a) : mts t a b = [a,b] := by
  have L := baseLadder ha
  have h : MtsEdge t a b 0 := ⟨one_le_locLen L hb hab, hab, hm⟩
  have ex : ∃ i, MtsEdge t a b i := ⟨0,h⟩
  have eq := Nat.eq_zero_of_le_zero (Nat.find_min' ex h)
  rw [mts.eq_def, dif_pos ex]
  simp only [eq, loc_zero, baseΩ_zero]
  rw [mts.eq_def, dif_neg]
  · rfl
  rintro ⟨i,hi⟩
  have hl : locLen (baseΩ a) a = 0 := locLen_Omega0
  exact (Nat.not_lt_zero i) (hl ▸ hi.1)

private theorem idx_spec (t b : TSOrd) (hn : tsIndex t b ≠ 0) :
    tsIndex t b < locLen (baseΩ t) b ∧ b ≤ muBase t (loc (baseΩ t) b (tsIndex t b)) := by
  unfold tsIndex at *
  exact (Nat.findGreatest_spec (P := fun i => i = 0 ∨ i < locLen (baseΩ t) b ∧
    b ≤ muBase t (loc (baseΩ t) b i)) (Nat.zero_le _) (.inl rfl)).resolve_left hn

private theorem idx_step (ht : IsE1 t) (hb : IsTheta0 (baseΩ t) b) (hn : tsIndex t b ≠ 0) :
    tsMult t b = tsMult t (loc (baseΩ t) b (tsIndex t b)) ++ [b] := by
  rw [tsMult.eq_def]
  exact dif_pos ⟨hn, loc_lt_of_lt_locLen (baseLadder ht) hb (idx_spec t b hn).1⟩

private theorem tsContains (ht : IsE1 t) (hb : IsTheta0 (baseΩ t) b) {i : ℕ}
    (hi : i < locLen (baseΩ t) b) (hp : 0 < i) (hm : b ≤ muBase t (loc (baseΩ t) b i)) :
    (tsMult t (loc (baseΩ t) b i) ++ [b]).Sublist (tsMult t b) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have le : i ≤ tsIndex t b := Nat.le_findGreatest hi.le (.inr ⟨hi, hm⟩)
    have hn := (hp.trans_le le).ne'
    have L := baseLadder ht
    have hlen := (idx_spec t b hn).1
    have lt := loc_lt_of_lt_locLen L hb hlen
    rw [idx_step ht hb hn]
    apply List.Sublist.append_right
    rcases le.eq_or_lt with e | e
    · rw [e]
    obtain ⟨h1,h2⟩ := loc_loc L hb hlen.le
    have he := h2 i e.le
    have sub := ih _ lt (loc_isTheta0 L hb (Nat.pos_of_ne_zero hn)) (by rwa [h1])
      (by rw [he]; exact lt.le.trans hm)
    rw [he] at sub
    exact (List.sublist_append_left _ _).trans sub

theorem maxCandidate_sublist (ht : IsE1 t) (hb : IsTheta0 (baseΩ t) b)
    (p : MaxCandidate t b s) : s.Sublist (tsMult t b) := by
  induction p with
  | single h =>
    rw [tsMult.eq_def]
    dsimp only
    split
    · exact List.sublist_append_right _ _
    exact List.Sublist.refl _
  | @step b i s hi hm p ih =>
    have hp : 0 < i := by
      cases i with
      | succ => exact Nat.succ_pos _
      | zero =>
        rw [loc_zero, baseΩ_zero] at p
        cases p with
        | single h => exact (lt_irrefl _ h).elim
        | step h =>
          have hl : locLen (baseΩ t) t = 0 := locLen_Omega0
          rw [hl] at h
          exact (Nat.not_lt_zero _ h).elim
    exact ((ih (loc_isTheta0 (baseLadder ht) hb hp)).append_right _).trans
      (tsContains ht hb hi hp hm)

theorem tsMult_maxCov (ht : IsE1 t) (hb : IsTheta0 (baseΩ t) b) (lt : t < b) :
    IsMaxCov t b (tsMult t b) := by
  refine ⟨?_, fun _ p => (maxCandidate_sublist ht hb p).length_le⟩
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    by_cases hn : tsIndex t b = 0
    · rw [tsMult.eq_def]
      simp only [hn, ne_eq, not_true_eq_false, false_and, ↓reduceDIte]
      exact .single lt
    have L := baseLadder ht
    obtain ⟨hi,hm⟩ := idx_spec t b hn
    have hp := Nat.pos_of_ne_zero hn
    have ha := loc_strictMono L hb hp hi.le
    rw [loc_zero, baseΩ_zero] at ha
    rw [idx_step ht hb hn]
    exact .step hi hm (ih _ (loc_lt_of_lt_locLen L hb hi) (loc_isTheta0 L hb hp) ha)

theorem maxCov_eq_tsMult (ht : IsE1 t) (hb : IsTheta0 (baseΩ t) b) (lt : t < b)
    (p : IsMaxCov t b s) : s = tsMult t b := by
  have h := maxCandidate_sublist ht hb p.1
  exact h.eq_of_length (le_antisymm h.length_le (p.2 _ (tsMult_maxCov ht hb lt).1))

private theorem locTheta (ha : IsE1 a) (hb : IsTheta0 (baseΩ a) b) (i : ℕ) :
    IsTheta0 (baseΩ a) (loc (baseΩ a) b i) := by
  cases i with
  | succ i => exact loc_isTheta0 (baseLadder ha) hb (Nat.succ_pos i)
  | zero =>
    rw [loc_zero]
    have L := baseLadder ha
    exact ⟨(TLim_zero_iff_lt_oneInf L (L.lt_succ 0)).2 (by
      rw [← infOp_eq_oneInf L ha]; exact lt_infOp ha), L.principal_zero, le_rfl, L.lt_succ 0⟩

theorem CovPath.sublist (ha : IsE1 a) (hb : IsTheta0 (baseΩ a) b) (p : CovPath t a b s) :
    s.Sublist (locList a b) := by
  induction p with
  | start =>
    apply List.singleton_sublist.mpr
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), loc_zero _⟩
  | step hi _ _ ih =>
    exact ((ih (locTheta ha hb _)).append_right _).trans (locList_step ha hb hi)

private theorem shorten (ha : IsE1 a) (hb : IsTheta0 (baseΩ a) b) (p : CovPath t a b s)
    {j : ℕ} (hj : j ≤ locLen (baseΩ a) b) :
    ∃ r, CovPath t a (loc (baseΩ a) b j) r ∧ r.length ≤ s.length := by
  have L := baseLadder ha
  induction p with
  | start =>
    have hl : locLen (baseΩ a) a = 0 := locLen_Omega0
    rw [hl] at hj
    rw [Nat.eq_zero_of_le_zero hj, loc_zero, baseΩ_zero]
    exact ⟨_, .start, le_rfl⟩
  | @step b i s hi hm p ih =>
    by_cases h : j ≤ i
    · obtain ⟨hl,he⟩ := loc_loc L hb hi.le
      obtain ⟨r,hr,hrl⟩ := ih (locTheta ha hb i) (hl.symm ▸ h)
      rw [he j h] at hr
      exact ⟨_,hr,hrl.trans (List.sublist_append_left _ _).length_le⟩
    obtain ⟨hl,he⟩ := loc_loc L hb hj
    have hij := lt_of_not_ge h
    have hle : loc (baseΩ a) b j ≤ b := by
      rcases hj.eq_or_lt with e | e
      · rw [e, loc_locLen L hb]
      exact (loc_lt_of_lt_locLen L hb e).le
    refine ⟨s ++ [_], .step (i := i) (by rwa [hl]) ?_ ?_, by simp⟩
    · rw [he i hij.le]; exact hle.trans hm
    rw [he i hij.le]; exact p

theorem mts_shortest (ha : IsE1 a) (hb : IsTheta0 (baseΩ a) b) (p : CovPath t a b s) :
    CovPath t a b (mts t a b) ∧ (mts t a b).length ≤ s.length := by
  induction b using WellFoundedLT.induction generalizing s with
  | ind b ih =>
    cases p with
    | start =>
      have hl : locLen (baseΩ a) a = 0 := locLen_Omega0
      have hn : ¬ ∃ i, MtsEdge t a a i := by
        rintro ⟨i,h⟩
        exact Nat.not_lt_zero i (hl ▸ h.1)
      rw [mts.eq_def, dif_neg hn]
      exact ⟨.start, le_rfl⟩
    | @step _ i r hi hm p =>
      have L := baseLadder ha
      have e : MtsEdge t a b i := ⟨hi, loc_lt_of_lt_locLen L hb hi, hm⟩
      have ex : ∃ k, MtsEdge t a b k := ⟨i,e⟩
      obtain ⟨hj,lt,mu⟩ := Nat.find_spec ex
      obtain ⟨hl,he⟩ := loc_loc L hb hi.le
      have le := Nat.find_min' ex e
      obtain ⟨q,hq,hql⟩ := shorten ha (locTheta ha hb i) p (j := Nat.find ex) (by rwa [hl])
      rw [he _ le] at hq
      obtain ⟨hpath,hbound⟩ := ih _ lt (locTheta ha hb _) hq
      rw [mts.eq_def, dif_pos ex]
      exact ⟨.step hj mu hpath, by simpa using hbound.trans hql⟩

theorem mts_minCov_iff (ha : IsE1 a) (hb : IsTheta0 (baseΩ a) b) :
    IsMinCov t a b (mts t a b) ↔ ∃ r, CovPath t a b r := by
  refine ⟨fun h => ⟨_, h.1⟩, ?_⟩
  rintro ⟨r,p⟩
  exact ⟨(mts_shortest ha hb p).1, fun _ q => (mts_shortest ha hb q).2⟩

#print axioms mts_last_iff
#print axioms mts_direct
#print axioms maxCandidate_sublist
#print axioms tsMult_maxCov
#print axioms maxCov_eq_tsMult
#print axioms CovPath.sublist
#print axioms mts_shortest
#print axioms mts_minCov_iff
end
end LogicUnity.CrossRepo.Wilken2021
