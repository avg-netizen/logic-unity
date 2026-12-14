import LogicUnity.CrossRepo.ReflectionDiagramExcessObstruction
import Mathlib.Data.Sum.Order

/-! One noncanonical active fact can witness the concrete high-excess
probe. This system has no interpolation or full-diagram obligations. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows

open LogicUnity.Lanes.AstraA8

namespace SingleChain

abbrev Carrier := ℕ ⊕ₗ ℕ

abbrev low (i : ℕ) : Carrier := toLex (Sum.inl i)
abbrev high (i : ℕ) : Carrier := toLex (Sum.inr i)

abbrev chain (n : ℕ) : List Carrier := (List.range (n + 1)).map high

private theorem chain_eq (n : ℕ) : chain n = (List.range n).map high ++ [high n] := by
  unfold chain
  rw [List.range_succ, List.map_append]
  rfl

private def valLow (p : Carrier) : ℕ :=
  match ofLex p with
  | .inl i => i
  | .inr _ => 0

private def shift (cut step : ℕ) (p : Carrier) : Carrier :=
  match ofLex p with
  | .inl i => low i
  | .inr i => if i < step then low (cut + i) else high (i - step)

private theorem shift_inc (F : Finset Carrier) (s : ℕ) {x y : Carrier}
    (hx : x ∈ F) (xy : x < y) :
    shift (F.sup valLow + 1) s x < shift (F.sup valLow + 1) s y := by
  cases x with
  | inl i =>
    cases y with
    | inl j => exact xy
    | inr j =>
      change low i < shift (F.sup valLow + 1) s (high j)
      simp only [shift, ofLex_toLex]
      split
      · apply Sum.Lex.inl_lt_inl_iff.mpr
        have h : i ≤ F.sup valLow := Finset.le_sup (f := valLow) hx
        omega
      · exact Sum.Lex.inl_lt_inr _ _
  | inr i =>
    cases y with
    | inl j => exact (Sum.Lex.not_inr_lt_inl xy).elim
    | inr j =>
      have ij : i < j := Sum.Lex.inr_lt_inr_iff.mp xy
      change shift (F.sup valLow + 1) s (high i) <
        shift (F.sup valLow + 1) s (high j)
      simp only [shift, ofLex_toLex]
      by_cases hs : j < s
      · rw [if_pos (ij.trans hs), if_pos hs]
        exact Sum.Lex.inl_lt_inl_iff.mpr (by omega)
      · rw [if_neg hs]
        split
        · exact Sum.Lex.inl_lt_inr _ _
        · exact Sum.Lex.inr_lt_inr_iff.mpr (by omega)

/-- One contiguous active row in the right half of ω+ω, at any step.
The left half supplies the finitely many points below the first pin.
The prior-fact preservation clause is genuinely vacuous, since the
only active fact includes the excluded top. -/
noncomputable def system (n s : ℕ) (nPos : 0 < n) : Sys Carrier where
  Act xs l := xs = chain n ∧ l = s
  reflect := by
    classical
    rintro xs top l ⟨eq, stepEq⟩ F below
    subst l
    rw [chain_eq] at eq
    have teq : top = high n := by
      have h := congrArg List.getLast? eq
      simpa using h
    subst top
    obtain rfl : xs = (List.range n).map high := List.append_cancel_right eq
    refine ⟨shift (F.sup valLow + 1) s, fun x hx y _ hxy => shift_inc F s hx hxy, ?_, ?_, ?_⟩
    · intro y _ hy
      have low0 : high 0 ∈ (List.range n).map high :=
        List.mem_map.mpr ⟨0,List.mem_range.mpr nPos,rfl⟩
      have y0 := hy (high 0) low0
      cases y with
      | inl j => rfl
      | inr j => exact (Nat.not_lt_zero _ (Sum.Lex.inr_lt_inr_iff.mp y0)).elim
    · intro i a b ha hb _
      have hs {j : ℕ} {c : Carrier} (h : ((List.range n).map high)[j]? = some c) :
          c = high j := by
        have jn : j < n := by
          simpa using (List.getElem?_eq_some_iff.mp h).1
        simpa [List.getElem?_map, List.getElem?_range jn, eq_comm] using h
      rw [hs ha, hs hb]
      have hsi : ¬ i + s < s := by omega
      simp [shift, hsi]
    · rintro ys m ⟨rfl,rfl⟩ sub
      have inF : high n ∈ F := sub _ (by rw [chain_eq]; simp)
      exact (lt_irrefl _ (below _ inF)).elim

def chart (j : ℕ) : Carrier :=
  if j < 3 then low j else high (j - 3)

theorem chart_strictMono : StrictMono chart := by
  intro i j ij
  unfold chart
  by_cases hj : j < 3
  · rw [if_pos (ij.trans hj), if_pos hj]
    exact Sum.Lex.inl_lt_inl_iff.mpr ij
  · rw [if_neg hj]
    split
    · exact Sum.Lex.inl_lt_inr _ _
    · exact Sum.Lex.inr_lt_inr_iff.mpr (by omega)

/-- The literal seven-row excess probe: base, four roots, one excess. -/
def probe : List (List ℕ × ℕ) :=
  [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([0,1,2,4,5],2),
   ([0,1,2,5,6],2), ([0,1,2,6,7],2), ([3,4,5,6,7,8],2)]

theorem literal_probe_cert : Cert (system 5 2 (by decide)) probe chart := by
  refine ⟨fun i j h _ => chart_strictMono h, ?_⟩
  intro r hr
  simp only [probe, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  · simp [hd]
  · simp
  · simp [hd]
  · simp
  · simp [hd]
  · simp
  · simp [hd]
  · simp
  · simp [hd]
  · simp
  · simp [hd]
  · simp
  · intro _
    exact ⟨rfl,rfl⟩
  · simp

/-- The literal definition above is precisely the probe in the
canonical obstruction module, not a nearby shape. -/
theorem probe_cert :
    Cert (system 5 2 (by decide)) DiagramRecursion.cleanExcessProbe chart :=
  literal_probe_cert

/-- The result uses the original project's well-founded certificate
theorem, not an alternative rank relation. -/
theorem probe_ranked_from_system : LogicUnity.CrossRepo.RawMacroLeaves.Ranked
    DiagramRecursion.cleanExcessProbe := by
  letI : WellFoundedLT Carrier := ⟨Sum.lex_wf Nat.lt_wfRel.wf Nat.lt_wfRel.wf⟩
  exact clean_ranked_of_cert _ DiagramRecursion.cleanExcessProbe_valid
    DiagramRecursion.cleanExcessProbe_clean probe_cert

open Ordinal DiagramRecursion Clipping in
/-- The same six high points, read as ordinals in ω+ω, cannot form
a fact of the full canonical diagram. This is not a claim about
other, more widely spaced charts. -/
theorem not_canonical_at_chart :
    ¬ Fact [(ω : Ordinal.{0}),ω+1,ω+2,ω+3,ω+4,ω+5] 2 := by
  intro fct
  let xs : List Ordinal.{0} := [ω,ω+1,ω+2,ω+3,ω+4,ω+5]
  have h := (fact_iff_candidate (show xs.getLast? = some (ω+5) from rfl)).mp fct
  change candidate Fact (ω+5) xs 2 true at h
  obtain ⟨_,_,a,d,head,cut,_,f,P⟩ := h
  have ah : (ω : Ordinal.{0}) = a := Option.some.inj head
  have dh : (ω : Ordinal.{0})+3 = d := Option.some.inj cut
  subst a d
  have ad : (ω : Ordinal.{0}) ≤ ω + 3 := le_self_add
  let f0 : Map Fact (ω+3) (ω+5) true := f
  have moved : (f0.fn ⟨ω,ad⟩).val = ω+2 :=
    P.row 0 ⟨ω,ad⟩ (ω+2) (by rfl) (by rfl)
  have big : (3 : Ordinal.{0}) < ω ^ (ω : Ordinal.{0}) :=
    (natCast_lt_omega0 3).trans_le (right_le_opow ω one_lt_omega0)
  have close : (ω : Ordinal.{0})+3 < ω + ω ^ (ω : Ordinal.{0}) :=
    (isNormal_add_right ω).strictMono big
  have ae : (ω : Ordinal.{0}) < ω+2 :=
    by simpa only [add_zero] using ((isNormal_add_right (ω : Ordinal.{0})).strictMono (by norm_num : (0 : Ordinal.{0}) < 2))
  have blocked := no_short_overlap f0 ad close (moved.symm ▸ ae) P.fixed
  rw [moved] at blocked
  exact (not_lt_of_ge ((isNormal_add_right ω).monotone (by norm_num : (2 : Ordinal) ≤ 3))) blocked

end SingleChain

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.SingleChain.system
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.SingleChain.probe_cert

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.SingleChain.probe_ranked_from_system
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.SingleChain.not_canonical_at_chart
