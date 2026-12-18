import LogicUnity.CrossRepo.DotRelativeTripleExceptional

namespace LogicUnity.CrossRepo.DotNativeFourChainTie
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_le rel1_refl rel2_le_rel1 admissible_epsilon)
open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift
open RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeBelowEpsilonCaps
open RnKappaRecursion RnCarlsonRow2Recurrence RnChainVeblenCube
open DotRelativeTripleWall DotRelativeWitnessedRecurrence DotRelativeSecondEpsilon
open DotRelativeSecondEpsilonTriple DotSecondEpsilonLong DotSecondEpsilonGrid
open DotRelativeSecondEpsilonNative DotRelativeCanonicalHost DotRelativeTripleExceptional HeightStopsTerminalCaps NativeMuFirstLevel

def NativeTerminalTriple (R : Rows) (α : O) : Prop :=
  ∃ t, RelativeChainTop α 1 t ∧
    liftChart R α (nuVal R α (muVal R α)) t≤lh2 R (nuVal R α (muVal R α))

theorem eps_absorb_left_mul {α e : O} (ep : (ω:O)^α=α) (eE : (ω:O)^e=e) (ae : α<e) :
    α*e=e := by
  have I : α+e=e := (eE ▸ Ordinal.isPrincipal_add_omega0_opow e).add_eq_right ae
  calc
    α*e = (ω:O)^α*(ω:O)^e := by rw [ep,eE]
    _=(ω:O)^(α+e) := (opow_add _ _ _).symm
    _=e := by rw [I,eE]

/-- At the exact second-epsilon μ boundary, a native four-point chart
can host a triple iff the second-epsilon relative component itself
does. This is an exact criterion, not just a bound on possible hosts. -/
theorem terminal_triple_at_second_epsilon_iff {R : Rows}
    (hR : presents (·≤2) false R) {α d e : O} (aa : α<A) (ep : (ω:O)^α=α)
    (H : NextEps α d) (J : NextEps d e) (μ : muVal R α=e) :
    NativeTerminalTriple R α ↔ ∃ t,RelativeChainTop α 1 t ∧ rel1 α e t := by
  have ai := addIndec_of_eps ep
  have p := ai.pos
  obtain ⟨K,fix⟩ := kappa_at_secondEps ai H J
  have M : Min1 (rel1 α) e := fix ▸ relKappa_min1 K
  have eI := relKappa_relativeIndex K
  rw [fix] at eI
  have pow : (ω:O)^e=muVal R α := J.2.1.trans μ.symm
  have absorb := eps_absorb_left_mul ep J.2.1 (H.1.trans J.1)
  have before (t : O) (T : RelativeChainTop α 1 t) : e≤relRoot α t := by
    obtain ⟨a,b,F⟩ := (chainTop_one_iff p).1 T
    have et := (secondEps_le_triple_source ai H J F).trans (F.1.trans F.2.1).le
    exact le_of_not_gt fun gt=>no_rel1_across_min1 M gt et (relRoot_reaches _ _)
  constructor
  · intro native
    obtain ⟨t,T,tB⟩ := native
    obtain ⟨c,C⟩ := exists_canonicalHost p ⟨t,T⟩
    obtain ⟨q,qi⟩ := canonical_host_quotient ai C
    have Q := terminal_index_quotient_window hR aa ep pow C qi
    have qe := Q.2.1 ⟨t,T,tB⟩
    have cI : relativeIndex α c≤Ordinal.lift.{1} e := qi.trans_le
      (Ordinal.lift_le.2 ((mul_le_mul_right qe α).trans_eq absorb))
    have ce : c≤e := le_of_not_gt fun ec=>
      (relativeIndex_strict ec M).not_ge (cI.trans_eq eI.symm)
    obtain ⟨u,U,cu⟩ := C.witness
    have ec := (before u U).trans (relRoot_le cu)
    exact ⟨u,U,(ce.antisymm ec) ▸ cu⟩
  · rintro ⟨t,T,hit⟩
    have C : CanonicalHost α e 1 := ⟨M,⟨t,T,hit⟩,before⟩
    have qi : relativeIndex α e=Ordinal.lift.{1} (α*e) := eI.trans (congrArg (Ordinal.lift.{1}) absorb.symm)
    have Q := terminal_index_quotient_window hR aa ep pow C qi
    exact (Q.2.2 (eps_isSuccLimit J.2.1)).2 le_rfl

theorem actual_first_native_four_chain_hosts {R : Rows} (hR : presents (·≤2) false R) :
    NativeTerminalTriple R (nativeChainIndex 2) := by
  have Z := native_chain_first_terminal_host hR 1
  exact Z.1.2.2

theorem actual_first_native_four_chain_bounds_second_component {R : Rows} (hR : presents (·≤2) false R) :
    let α := nativeChainIndex 2
    let e := nextEps (nextEps α)
    BoundedReach (rel1 α) e := by
  let α := nativeChainIndex 2
  let e := nextEps (nextEps α)
  have eps := (native_chain_first_terminal_host hR 1).1.2.1
  have ai := addIndec_of_eps eps
  obtain ⟨t,T,_⟩ := actual_first_native_four_chain_hosts hR
  obtain ⟨a,b,V⟩ := (chainTop_one_iff ai.pos).1 T
  have H := nextEps_spec α
  have J := nextEps_spec (nextEps α)
  have et := (secondEps_le_triple_source ai H J V).trans (V.1.trans V.2.1).le
  exact ⟨t+1,et.trans_lt (lt_add_one t),fun r=>
    (lt_add_one t).not_ge (secondEps_le_reach_bound_of_triple ai H J V _ r)⟩

theorem actual_first_native_four_chain_tie_supplies_wall {R : Rows} (hR : presents (·≤2) false R)
    (μ : muVal R (nativeChainIndex 2)=nextEps (nextEps (nativeChainIndex 2))) :
    let α := nativeChainIndex 2
    let e := nextEps (nextEps α)
    ∃ t,IsLh (rel1 α) e t ∧ RelWitnessed α t ∧ RecData α e := by
  let α := nativeChainIndex 2
  let d := nextEps α
  let e := nextEps d
  have H := nextEps_spec α
  have J := nextEps_spec d
  have aa := nativeChainIndex_lt_A 2
  have eps := (native_chain_first_terminal_host hR 1).1.2.1
  have ai := addIndec_of_eps eps
  obtain ⟨t,T,R⟩ := (terminal_triple_at_second_epsilon_iff hR aa eps H J μ).1
    (actual_first_native_four_chain_hosts hR)
  obtain ⟨a,b,V⟩ := (chainTop_one_iff ai.pos).1 T
  have ⟨W,C,_⟩ := secondEps_triple_exact ai H J V R
  exact ⟨t,W,C,secondEps_data_of_hosted_triple ai H J V R⟩

#print axioms terminal_triple_at_second_epsilon_iff
#print axioms actual_first_native_four_chain_bounds_second_component
#print axioms actual_first_native_four_chain_tie_supplies_wall
end LogicUnity.CrossRepo.DotNativeFourChainTie
