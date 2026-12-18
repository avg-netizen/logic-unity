import LogicUnity.CrossRepo.DotRelativeSecondEpsilonNative

namespace LogicUnity.CrossRepo.DotRelativeCanonicalHost
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_refl rel1_le rel2_le_rel1 proper_rel1_dvd admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence RnChainVeblenCube
open DotWilkenHeight RelativeMinShift RelativeKappaWallRecurrence
open RnKappaIndex (Min1)
open RnCarlson2016Part1Sec2 (AddIndec)
open RelativeBelowEpsilonCaps (addIndec_of_eps)

structure CanonicalHost (ρ c : O) (n : ℕ) : Prop where
  minimal : Min1 (rel1 ρ) c
  witness : ∃ t, RelativeChainTop ρ n t ∧ rel1 ρ c t
  first : ∀ t, RelativeChainTop ρ n t → c≤relRoot ρ t

theorem exists_canonicalHost {ρ : O} (p : 0<ρ) {n : ℕ}
    (nonempty : ∃ t,RelativeChainTop ρ n t) : ∃ c,CanonicalHost ρ c n := by
  let C := {c : O | ∃ t,RelativeChainTop ρ n t ∧ relRoot ρ t=c}
  obtain ⟨t,T⟩ := nonempty
  have m : sInf C∈C := csInf_mem ⟨relRoot ρ t,t,T,rfl⟩
  obtain ⟨u,U,E⟩ := m
  refine ⟨sInf C,E ▸ relRoot_minimal p,⟨u,U,E ▸ relRoot_reaches ρ u⟩,?_⟩
  intro t r
  exact csInf_le' (s:=C) ⟨t,r,rfl⟩

theorem relative_root_mono (ρ : O) : Monotone (relRoot ρ) := by
  intro s t st
  by_contra! h
  have rs : relRoot ρ t≤s := h.le.trans (rel1_le (relRoot_reaches ρ s))
  have E := relative_first_between rs st (relRoot_reaches ρ t)
  exact h.not_ge (relRoot_le E)

theorem canonical_host_positive {ρ c : O} (p : 0<ρ) {n : ℕ}
    (C : CanonicalHost ρ c n) : 0<c := by
  obtain ⟨t,⟨f,M,E,last⟩,ct⟩ := C.witness
  have t0 : 0<t := last ▸ (relative_chain_positive_grid p M E (nativeChainLast (n:=n))).1
  have eq : relRoot ρ t=c := relRoot_le ct |>.antisymm
    (by
      by_contra! lt
      exact no_rel1_across_min1 C.minimal lt (rel1_le ct) (relRoot_reaches ρ t))
  exact eq ▸ relRoot_pos p t0

/-- A canonical host comes with an exact *divisible index*. Its root
need not be equal to the index. -/
theorem canonical_host_quotient {ρ c : O} (hρ : AddIndec ρ) {n : ℕ}
    (C : CanonicalHost ρ c n) :
    ∃ q : O, relativeIndex ρ c=Ordinal.lift.{1} (ρ*q) := by
  obtain ⟨t,⟨f,M,E,last⟩,ct⟩ := C.witness
  have f0t : f nativeChainFirst<t := (M (nativeChainFirst_lt_last n)).trans_eq last
  have cf := (C.first t ⟨f,M,E,last⟩).trans
    (relRoot_le (last ▸ DotAnswerCoreWall.rel2_le_rel1 (E _ _ (nativeChainFirst_le _))))
  have D := proper_rel1_dvd hρ.pos (cf.trans_lt f0t) ct
  obtain ⟨i,_,K⟩ := exists_isKappaIndex_of_min1 C.minimal
  have eq := relKappa_eq_of_isKappaIndex K
  obtain ⟨q,qi⟩ := (relKappa_dvd_iff hρ _ (show HasRelKappa ρ i from ⟨c,K⟩)).1 (eq.symm ▸ D)
  exact ⟨q,((isKappaIndex_iff_relativeIndex.1 K).2).trans (congrArg (Ordinal.lift.{1}) qi)⟩

/-- Native terminal-chain recognition by the actual relative index of
the canonical component. No fixed-point assumption on its root. -/
theorem terminal_chain_iff_relative_index {R : Rows} (hR : presents (·≤2) false R)
    {α η c : O} {n : ℕ} (aa : α<A) (ep : (ω:O)^α=α) (me : (ω:O)^η=muVal R α)
    (C : CanonicalHost α c n) :
    (∃ t, RelativeChainTop α n t ∧
      liftChart R α (nuVal R α (muVal R α)) t≤lh2 R (nuVal R α (muVal R α))) ↔
      relativeIndex α c≤relativeIndex α (relRoot α (terminalCap R α η)) := by
  let v := nuVal R α (muVal R α)
  let b := terminalCap R α η
  have bd : b=lowerChart R α v (lhVal α) := by simp only [b,terminalCap,me,v]
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have vData := nuVal_mem_nuSet hR a1 aa ai (show muVal R α≤muVal R α from le_rfl)
  constructor
  · rintro ⟨t,T,cap⟩
    have ltFund := cap.trans (nuVal_le_lh2_le_lhVal hR a1 aa ai le_rfl).2.1
    have tb : t≤b := ((chart_adjunction hR aa ep vData.1.2).1 ltFund).trans_eq bd.symm
    exact relativeIndex_monotone α ((C.first t T).trans (relative_root_mono α tb))
  · intro ix
    have cr : c≤relRoot α b := le_of_not_gt fun lt=>
      (relativeIndex_strict lt (relRoot_minimal p)).not_ge ix
    have b0 := (canonical_host_positive p C).trans_le
      (cr.trans (relRoot_le (rel1_refl α b)))
    have ⟨M,wall⟩ := terminal_relative_component_exact hR aa ep bd b0
    obtain ⟨t,⟨f,S,E,last⟩,hit⟩ := C.witness
    have tb : t≤b := by
      rcases cr.lt_or_eq with lt|eq
      · have gate : t<relRoot α b := lt_of_not_ge (fun rt=>no_rel1_across_min1 M lt rt hit)
        exact gate.le.trans (relRoot_le (rel1_refl α b))
      · exact wall.2 (eq ▸ hit)
    have lt : liftChart R α v t≤lhVal α := (chart_adjunction hR aa ep vData.1.2).2 (tb.trans_eq bd)
    have td := last ▸ (relative_chain_positive_grid p S E (nativeChainLast (n:=n))).2
    have bar : liftChart R α v t∈blockJBar R α (muVal R α) := by
      simp only [blockJBar,lt_irrefl,↓reduceIte]
      exact ⟨chart_base_le R α v t,lt⟩
    have r := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai le_rfl).2
       ⟨bar,chart_dvd hR p vData.2.1 td⟩
    exact ⟨t,⟨f,S,E,last⟩,((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai le_rfl).1 r).1.2⟩

/-- A gap of at most one exponent for the native μ test, for every chain
length and every actual relative host. At a limit exponent the gap vanishes. -/
theorem terminal_index_quotient_window {R : Rows} (hR : presents (·≤2) false R)
    {α η c q : O} {n : ℕ} (aa : α<A) (ep : (ω:O)^α=α) (me : (ω:O)^η=muVal R α)
    (C : CanonicalHost α c n) (qi : relativeIndex α c=Ordinal.lift.{1} (α*q)) :
    let Host := ∃ t, RelativeChainTop α n t ∧
      liftChart R α (nuVal R α (muVal R α)) t≤lh2 R (nuVal R α (muVal R α))
    (q<η → Host) ∧ (Host → q≤η) ∧ (Order.IsSuccLimit η → (Host ↔ q≤η)) := by
  have P := terminal_chain_iff_relative_index hR aa ep me C
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  obtain ⟨γ,_,ηγ,lo,hi⟩ := terminal_rank_window hR aa ep me
  refine ⟨fun lt=>P.2 ?_,fun yes=>?_,fun L=>⟨fun yes=>?_,fun le=>P.2 ?_⟩⟩
  · rw [qi]
    exact (Ordinal.lift_le.2 (mul_le_mul_right (Order.le_of_lt_succ (lt.trans_le ηγ)) α)).trans lo
  · have v := P.1 yes
    rw [qi] at v
    exact Order.lt_add_one_iff.1 ((mul_lt_mul_iff_right₀ p).1 (Ordinal.lift_lt.1 (v.trans_lt hi)))
  · have v := P.1 yes
    rw [qi] at v
    exact Order.lt_add_one_iff.1 ((mul_lt_mul_iff_right₀ p).1 (Ordinal.lift_lt.1 (v.trans_lt hi)))
  · obtain ⟨r,_,eq⟩ := terminal_limit_rank hR aa ep L me
    rw [qi,eq]
    exact Ordinal.lift_le.2 ((mul_le_mul_right le α).trans le_self_add)

#print axioms exists_canonicalHost
#print axioms canonical_host_quotient
#print axioms terminal_chain_iff_relative_index
#print axioms terminal_index_quotient_window
end LogicUnity.CrossRepo.DotRelativeCanonicalHost
