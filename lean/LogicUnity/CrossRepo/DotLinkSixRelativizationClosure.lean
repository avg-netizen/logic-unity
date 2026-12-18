import LogicUnity.CrossRepo.DotRelativeHigherHost

namespace LogicUnity.CrossRepo.DotLinkSixRelativizationClosure

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel2 rel1_refl rel2_le_rel1 admissible_epsilon tower)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open NativeMuFirstLevel
open RnChainVeblenCube
open Alexander313.Carlson (coreBound)

/-- The source of an actual relative chain is enough to force the entire
chain into a terminal chart. No fixed point or computation of the
minimal relative κ index is required. -/
theorem terminal_host_of_source_le_cap {R : Rows} (hR : presents (·≤2) false R)
    {β η : O} {d : ℕ} (ba : β<A) (ep : (ω:O)^β=β) (eq : (ω:O)^η=muVal R β)
    {f : Fin (d+2) → O} (S : StrictMono f)
    (E : ∀ i j, i≤j → rel2 β (f i) (f j))
    (H : f (nativeChainFirst (n:=d)) ≤ terminalCap R β η) :
    ∃ t, RelativeChainTop β d t ∧
      liftChart R β (nuVal R β (muVal R β)) t ≤ lh2 R (nuVal R β (muVal R β)) := by
  let v := nuVal R β (muVal R β)
  let t := f (nativeChainLast (n:=d))
  obtain ⟨b1,bi⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans b1
  have V := nuVal_mem_nuSet hR b1 ba bi
    (show muVal R β ≤ muVal R β from le_rfl)
  have cp : f (nativeChainFirst (n:=d)) ≤ lowerChart R β v (lhVal β) := by
    simpa only [terminalCap,eq,v] using H
  have tc := terminal_chart_bounds_relative_component hR ba ep
    (relative_chain_positive_grid p S E _).1 cp
    (rel2_le_rel1 (E nativeChainFirst (nativeChainLast (n:=d)) (nativeChainFirst_le _)))
  have lt := (chart_adjunction hR ba ep V.1.2).2 tc
  have bar : liftChart R β v t ∈ blockJBar R β (muVal R β) := by
    simp only [blockJBar,lt_irrefl,↓reduceIte]
    exact ⟨chart_base_le R β v t,lt⟩
  have td : β∣t := (relative_chain_positive_grid p S E _).2
  have rr := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 ba bi le_rfl).2
    ⟨bar,chart_dvd hR p V.2.1 td⟩
  exact ⟨t,⟨f,S,E,rfl⟩,((rowTwo_nuVal_iff_mem_blockJ_dvd hR b1 ba bi le_rfl).1 rr).1.2⟩

/-- Compare an earlier component's actual offset against any witness,
not the least chain, fixed point, or entire endpoint of that witness. -/
theorem terminal_cap_lt_any_relative_chain_source {R : Rows} (hR : presents (·≤2) false R)
    {β η : O} {d : ℕ} (early : β<nativeChainIndex (d+1))
    (ep : (ω:O)^β=β) (eq : (ω:O)^η=muVal R β)
    {f : Fin (d+2) → O} (S : StrictMono f) (E : ∀ i j, i≤j → rel2 β (f i) (f j)) :
    terminalCap R β η < f (nativeChainFirst (n:=d)) := by
  by_contra! h
  have ba := early.trans (nativeChainIndex_lt_A _)
  have host := terminal_host_of_source_le_cap hR ba ep eq S E h
  exact early.not_ge ((native_chain_first_terminal_host hR d).2 ⟨ba,ep,host⟩)

/-- Link 6 needs only locally bounded sources of some shorter chains.
The witnesses need not be canonical, lie fully below the outer index,
or start in a component whose relative κ is fixed. -/
theorem earlier_walls_bounded_of_chain_source_envelope {R : Rows}
    (hR : presents (·≤2) false R) (d : ℕ)
    (supply : ∀ x<nativeChainIndex (d+1), ∃ M<nativeChainIndex (d+1),
      ∀ β≤x, (ω:O)^β=β →
        ∃ f : Fin (d+2)→O, StrictMono f ∧ (∀ i j,i≤j → rel2 β (f i) (f j)) ∧
          f (nativeChainFirst (n:=d)) ≤ M) :
    ∀ x<nativeChainIndex (d+1), lhVal x<nativeChainIndex (d+1) := by
  intro x hx
  obtain ⟨M,Me,H⟩ := supply x hx
  have E := (terminal_data_for_native_chain hR d).1
  have lim := eps_limit E ((bot_le : (0:O)≤x).trans_lt hx)
  have cap : ∀ β≤x, (ω:O)^β=β → ∀ η, (ω:O)^η=muVal R β → terminalCap R β η<M := by
    intro β bx ep η eq
    obtain ⟨f,S,Rf,F⟩ := H β bx ep
    exact (terminal_cap_lt_any_relative_chain_source hR (bx.trans_lt hx) ep eq S Rf).trans_le F
  have env := initial_terminal_caps_envelope hR (hx.trans (nativeChainIndex_lt_A _)) cap x le_rfl
  exact env.trans (tower_lt_eps E (lim.add_one_lt ((eps_principal E).1
    (opow_lt_eps E (lim.add_one_lt Me)) hx)))

theorem chain_index_fixed_of_source_envelope {R : Rows} (hR : presents (·≤2) false R) (d : ℕ)
    (supply : ∀ x<nativeChainIndex (d+1), ∃ M<nativeChainIndex (d+1),
      ∀ β≤x, (ω:O)^β=β →
        ∃ f : Fin (d+2)→O, StrictMono f ∧ (∀ i j,i≤j → rel2 β (f i) (f j)) ∧
          f (nativeChainFirst (n:=d)) ≤ M) :
    kappaVal R (nativeChainIndex (d+1))=nativeChainIndex (d+1) :=
  AnswerCoreChainFixed.chain_index_fixed hR d
    (earlier_walls_bounded_of_chain_source_envelope hR d supply)

/-- A terminal chart cannot split a relative row-one component.
Accordingly the *root* of the shorter chain is all that matters. -/
theorem terminal_host_iff_chain_root {R : Rows} (hR : presents (·≤2) false R)
    {β η : O} {d : ℕ} (ba : β<A) (ep : (ω:O)^β=β) (eq : (ω:O)^η=muVal R β) :
    (∃ t, RelativeChainTop β d t ∧
      liftChart R β (nuVal R β (muVal R β)) t ≤ lh2 R (nuVal R β (muVal R β))) ↔
    ∃ t, RelativeChainTop β d t ∧ relRoot β t≤terminalCap R β η := by
  obtain ⟨b1,bi⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans b1
  have V := nuVal_mem_nuSet hR b1 ba bi (show muVal R β≤muVal R β from le_rfl)
  have L := (nuVal_le_lh2_le_lhVal hR b1 ba bi (show muVal R β≤muVal R β from le_rfl)).2.1
  constructor
  · rintro ⟨t,F,tc⟩
    refine ⟨t,F,(relRoot_le (rel1_refl β t)).trans ?_⟩
    simpa only [terminalCap,eq] using (chart_adjunction hR ba ep V.1.2).1 (tc.trans L)
  · rintro ⟨t,⟨f,S,E,last⟩,rt⟩
    have tp : 0<t := last ▸ (relative_chain_positive_grid p S E (nativeChainLast (n:=d))).1
    have rt' : relRoot β t≤lowerChart R β (nuVal R β (muVal R β)) (lhVal β) := by
      simpa only [terminalCap,eq] using rt
    have tc := terminal_chart_bounds_relative_component hR ba ep
      (relRoot_pos p tp) rt' (relRoot_reaches β t)
    have sc : f (nativeChainFirst (n:=d))≤terminalCap R β η := by
      simp only [terminalCap,eq]
      exact ((S.monotone (nativeChainFirst_le (nativeChainLast (n:=d)))).trans_eq last).trans tc
    exact terminal_host_of_source_le_cap hR ba ep eq S E sc

theorem terminal_cap_lt_any_relative_chain_root {R : Rows} (hR : presents (·≤2) false R)
    {β η t : O} {d : ℕ} (early : β<nativeChainIndex (d+1))
    (ep : (ω:O)^β=β) (eq : (ω:O)^η=muVal R β) (C : RelativeChainTop β d t) :
    terminalCap R β η<relRoot β t := by
  by_contra! h
  have ba := early.trans (nativeChainIndex_lt_A _)
  have H := (terminal_host_iff_chain_root hR ba ep eq).2 ⟨t,C,h⟩
  exact early.not_ge ((native_chain_first_terminal_host hR d).2 ⟨ba,ep,H⟩)

/-- To make an outer chain index fixed, bound *some component roots*
locally on earlier epsilon indices. The witness chains themselves may
extend beyond the cut. -/
theorem earlier_walls_bounded_of_chain_root_envelope {R : Rows}
    (hR : presents (·≤2) false R) (d : ℕ)
    (supply : ∀ x<nativeChainIndex (d+1), ∃ M<nativeChainIndex (d+1),
      ∀ β≤x, (ω:O)^β=β →
        ∃ t, RelativeChainTop β d t ∧ relRoot β t≤M) :
    ∀ x<nativeChainIndex (d+1), lhVal x<nativeChainIndex (d+1) := by
  intro x hx
  obtain ⟨M,Me,H⟩ := supply x hx
  have E := (terminal_data_for_native_chain hR d).1
  have lim := eps_limit E ((bot_le : (0:O)≤x).trans_lt hx)
  have cap : ∀ β≤x, (ω:O)^β=β → ∀ η, (ω:O)^η=muVal R β → terminalCap R β η<M := by
    intro β bx ep η eq
    obtain ⟨t,C,L⟩ := H β bx ep
    exact (terminal_cap_lt_any_relative_chain_root hR (bx.trans_lt hx) ep eq C).trans_le L
  have env := initial_terminal_caps_envelope hR (hx.trans (nativeChainIndex_lt_A _)) cap x le_rfl
  exact env.trans (tower_lt_eps E (lim.add_one_lt ((eps_principal E).1
    (opow_lt_eps E (lim.add_one_lt Me)) hx)))

theorem answer_eq_of_chain_root_envelopes {R : Rows} (hR : presents (·≤2) false R)
    (supply : ∀ d, ∀ x<nativeChainIndex (d+1), ∃ M<nativeChainIndex (d+1),
      ∀ β≤x, (ω:O)^β=β →
        ∃ t, RelativeChainTop β d t ∧ relRoot β t≤M) :
    A=coreBound :=
  AnswerCoreChainFixed.answer_eq_coreBound_of_chain_closed
    (fun d => earlier_walls_bounded_of_chain_root_envelope hR d (supply d))

#print axioms terminal_host_iff_chain_root
#print axioms terminal_cap_lt_any_relative_chain_root
#print axioms earlier_walls_bounded_of_chain_root_envelope
#print axioms answer_eq_of_chain_root_envelopes
#print axioms terminal_host_of_source_le_cap
#print axioms terminal_cap_lt_any_relative_chain_source
#print axioms earlier_walls_bounded_of_chain_source_envelope
#print axioms chain_index_fixed_of_source_envelope
end LogicUnity.CrossRepo.DotLinkSixRelativizationClosure
