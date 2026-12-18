import LogicUnity.CrossRepo.DotNativeFourStrictSecondEps

namespace LogicUnity.CrossRepo.DotNativeFourLimitHost
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel2 rel1_le rel1_laws rel2_le_rel1)
open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift
open RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeBelowEpsilonCaps
open RnKappaRecursion RnCarlsonRow2Recurrence RnChainVeblenCube
open HeightStopsTerminalCaps NativeMuFirstLevel
open DotRelativeSecondEpsilonTriple DotSecondEpsilonLong DotRelativeCanonicalHost DotRelativeTripleWall
open DotNativeFourChainTie DotSecondEpsilonLinkedPairBarrier

/-- A genuine relative chain host cannot sit at a successor cell of
the κ enumeration: that cell endpoint has no positive row-one reach. -/
theorem chain_host_quotient_prelimit {ρ c q : O} (hρ : AddIndec ρ)
    {n : ℕ} (C : CanonicalHost ρ c n) (qi : relativeIndex ρ c=Ordinal.lift.{1} (ρ*q)) :
    Order.IsSuccPrelimit q := by
  intro j jq
  have h : j+1=q := (Order.add_one_le_of_lt jq.lt).antisymm
    (le_of_not_gt fun gt=>jq.2 (lt_add_one j) gt)
  obtain ⟨i,_,K⟩ := exists_isKappaIndex_of_min1 C.minimal
  have eq := Ordinal.lift_inj.1 (((isKappaIndex_iff_relativeIndex.1 K).2).symm.trans qi)
  have H : HasRelKappa ρ i := ⟨c,K⟩
  have ij : ρ*j < i := by
    rw [eq,←h]
    exact ((Ordinal.isNormal_mul_right hρ.pos).strictMono.lt_iff_lt).2 (lt_add_one j)
  have endJ := relKappa_cell_endpoint hρ (hasRelKappa_of_lt H ij) (boundedReach_of_lt_hasRelKappa H ij)
  have ie : ρ*j+ρ=i := by rw [eq,←h,mul_add_one]
  have cEq := (relKappa_eq_of_isKappaIndex K).symm.trans (ie ▸ endJ.2.1)
  obtain ⟨t,⟨f,fm,fr,last⟩,R⟩ := C.witness
  have ct : c<t := by
    have fi : f nativeChainFirst<t := (fm (nativeChainFirst_lt_last n)).trans_eq last
    have fx := last ▸ rel2_le_rel1 (fr _ _ (nativeChainFirst_le _))
    exact ((C.first t ⟨f,fm,fr,last⟩).trans (relRoot_le fx)).trans_lt fi
  have rr := cEq ▸ R
  exact ct.not_ge ((endJ.2.2.2.1.2 rr).trans_eq cEq.symm)

theorem above_eps_prelimit {e q : O} (lt : e<q) (L : Order.IsSuccPrelimit q) :
    e+ω≤q := by
  by_contra! qB
  have E : e+(q-e)=q := Ordinal.add_sub_cancel_of_le lt.le
  have rB : q-e<ω := (add_lt_add_iff_left e).1 (E.trans_lt qB)
  obtain ⟨n,en⟩ := Ordinal.lt_omega0.1 rB
  cases n with
  | zero =>
    rw [en,Nat.cast_zero,add_zero] at E
    exact lt.ne E
  | succ n =>
    rw [en,Nat.cast_succ,←add_assoc] at E
    have Q : (e+(n:O))+1<q := by
      simpa only [Order.succ_eq_add_one] using L.succ_lt (by
        rw [←E]; exact lt_add_one _)
    exact Q.ne E

/-- The first native four-chain cannot appear in the entire finite
successor-exponent band above the second epsilon. Its canonical
relative host has a limit-quotient κ-index strictly beyond e. -/
theorem native_four_chain_mu_ge_second_times_omega_power {R : Rows}
    (hR : presents (·≤2) false R) :
    let α := nativeChainIndex 2
    let e := nextEps (nextEps α)
    e*(ω:O)^ω≤muVal R α := by
  let α := nativeChainIndex 2
  let d := nextEps α
  let e := nextEps d
  have H := nextEps_spec α
  have J := nextEps_spec d
  have aa := nativeChainIndex_lt_A 2
  have ep := (native_chain_first_terminal_host hR 1).1.2.1
  have ai := addIndec_of_eps ep
  obtain ⟨K,fix⟩ := kappa_at_secondEps ai H J
  have indexE := relKappa_relativeIndex K
  rw [fix] at indexE
  have M := (secondEps_long ai H J).1
  obtain ⟨η,_,eq⟩ := muVal_exists_opow hR aa ep
  obtain ⟨t,T,cap⟩ := actual_first_native_four_chain_hosts hR
  obtain ⟨c,C⟩ := exists_canonicalHost ai.pos ⟨t,T⟩
  obtain ⟨q,qi⟩ := canonical_host_quotient ai C
  obtain ⟨u,U,cu⟩ := C.witness
  obtain ⟨a,b,F⟩ := (chainTop_one_iff ai.pos).1 U
  have eu := (secondEps_le_triple_source ai H J F).trans (F.1.trans F.2.1).le
  have ec : e<c := by
    rcases lt_trichotomy e c with lt|eq|gt
    · exact lt
    · have rr : rel1 α c u := cu
      rw [←eq] at rr
      exact (secondEps_never_hosts_triple ai H J U rr).elim
    · exact (no_rel1_across_min1 M gt eu cu).elim
  have eqlt : e<q := by
    by_contra! qe
    have abs := eps_absorb_left_mul ep J.2.1 (H.1.trans J.1)
    have I : relativeIndex α c≤Ordinal.lift.{1} e :=
      qi.trans_le (Ordinal.lift_le.2 ((mul_le_mul_right qe α).trans_eq abs))
    exact (relativeIndex_strict ec M).not_ge (I.trans_eq indexE.symm)
  have qE := above_eps_prelimit eqlt (chain_host_quotient_prelimit ai C qi)
  have Q := terminal_index_quotient_window hR aa ep eq.symm C qi
  have E := qE.trans (Q.2.1 ⟨t,T,cap⟩)
  calc
    e*(ω:O)^ω = (ω:O)^e*(ω:O)^ω := by rw [J.2.1]
    _ = (ω:O)^(e+ω) := (Ordinal.opow_add _ _ _).symm
    _ ≤ (ω:O)^η := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone E
    _ = muVal R α := eq.symm

#print axioms chain_host_quotient_prelimit
#print axioms native_four_chain_mu_ge_second_times_omega_power
end LogicUnity.CrossRepo.DotNativeFourLimitHost
