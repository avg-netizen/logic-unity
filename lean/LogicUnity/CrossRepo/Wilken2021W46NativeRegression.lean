import LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth
import LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth
import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand

namespace LogicUnity.CrossRepo.Wilken2021W46NativeRegression
open Ordinal Order
open scoped Classical
open OriginalProblems.Patterns Proofs.N27 Proofs.N61 Alexander313.Carlson
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O)
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness (scopedLength)
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy (refScope reference_policy)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth
open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal lhVal)
open LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand (eps_lt_inf)

noncomputable section

local notation "initial" => LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.kappaDepth

private theorem in_first {x : O} (h : x<ε₀) : x < infOp 1 := h.trans (eps_lt_inf 0 zero_le)

private def root (x : O) (h : x<ε₀) : State := ⟨.unit,x,trivial,(in_first h).le,in_first h⟩

private def unitSize (x : O) : ℕ := scopedLength (refScope [1]) 1 x

private theorem unitSize_wf : WellFounded (fun a b : O => unitSize a<unitSize b) :=
  InvImage.wf unitSize Nat.lt_wfRel.wf

/-- The actual general fixed-point program specializes to the independently
imported initial recursion, not merely to a similar system of equations. -/
theorem general_agrees_initial {rows : Rows} (hR : presents (· ≤ 2) false rows) (x : O) (hx : x<ε₀) :
    global x (in_first hx)=initial x := by
  induction x using unitSize_wf.induction with
  | h x ih =>
    by_cases z : x=0
    · subst x
      rw [global_zero,LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.kappaDepth_zero]
    by_cases p : IsAddPrincipal x
    · by_cases o : x=1
      · subst x
        rw [global_one,LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.kappaDepth_principal p hx,
          log_one_right,LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.kappaDepth_zero]
        simp
      · have x1 : (1:O)<x := (one_le_iff_ne_zero.2 z).lt_of_ne (fun eq => o eq.symm)
        have ne : ¬ IsEps x := fun e => hx.not_ge (epsilon_zero_le_of_omega0_opow_le e.le)
        let s := root x hx
        let a := log ω (x/(1:O))
        have B : ∀ t∈s.stack.bases, IsE1 t := s.stack.bases_E s.legal
        have Q := current_quotient_guard (reference_policy s.stack.bases B)
          (s.stack.baseE s.legal) (s.stack.countable_base s.legal) x1 s.inside p ne
        have az : a<ε₀ := Q.1.trans_lt hx
        have r := ih a Q.2 az
        have al : a=log ω x := by simp [a]
        have eq := kappaDepth_log s p x1 ne
        change global x (in_first hx)=(LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.kappaDepth x)
        calc global x (in_first hx) =
            (LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.kappaPrincipal x,(global a (in_first az)).total) := eq
          _ = initial x := by
            rw [r,LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.kappaDepth_principal p hx,←al]
    · let s := root x hx
      let C := chosenCut s z p
      have gz : C.g<ε₀ := C.gle.trans_lt hx
      have dz : C.d<ε₀ := C.dle.trans_lt hx
      have ig := ih C.g C.g_smaller gz
      have ad := ih C.d C.d_smaller dz
      have ce : C.g+C.d=x := C.sum_eq
      have sh : C.g+C.d<ε₀ := by rwa [ce]
      have native := LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.arbitrary_initial_cut hR sh C.dpos
      calc global x (in_first hx) =
          ((global C.g (in_first gz)).total+(global C.d (in_first dz)).1,
            (global C.d (in_first dz)).2) := kappaDepth_sum s z p
        _ = initial (C.g+C.d) := by
          rw [ig,ad,native]
        _ = initial x := congrArg initial C.sum_eq

/-- The compiled recursion's outputs are literally the native component
root and endpoint on the entire first ε₀ initial segment. -/
theorem general_agrees_native {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x : O} (hx : x<ε₀) :
    (global x (in_first hx)).1=kappaVal rows x ∧ (global x (in_first hx)).total=lhVal x := by
  rw [general_agrees_initial hR x hx]
  exact LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.complete_initial_agreement hR hx

theorem general_is_native_endpoint {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x : O} (hx : x<ε₀) :
    rows 1 (global x (in_first hx)).1 (global x (in_first hx)).total ∧
      ∀ y, rows 1 (global x (in_first hx)).1 y → y≤(global x (in_first hx)).total := by
  obtain ⟨p,q⟩ := general_agrees_native hR hx
  rw [p,q]
  exact (LogicUnity.CrossRepo.RnKappaRecursion.kappaVal_spec hR
    (LogicUnity.CrossRepo.RnKappaRecursion.lt_canonicalAnswer_of_le_eps0 hx.le)).2.1

/-- Independent numerical control: the general program, rather than only
the specialized W30 one, computes ω² as root and 2 as depth. -/
theorem global_omegaSq {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ h : (ω : O)^((2:O)) < infOp 1, global ((ω : O)^(2:O)) h=((ω : O)^(2:O),2) := by
  have a : (2:O)<ε₀ := by simpa using natCast_lt_epsilon 2 (0:O)
  have h : (ω : O)^(2:O)<ε₀ := ((opow_lt_opow_iff_right one_lt_omega0).2 a).trans_eq (omega0_opow_epsilon 0)
  refine ⟨in_first h,?_⟩
  rw [general_agrees_initial hR _ h,LogicUnity.CrossRepo.Wilken2021W30InitialKappaDepth.omegaSq_κ_dp hR]

end
end LogicUnity.CrossRepo.Wilken2021W46NativeRegression


#print axioms LogicUnity.CrossRepo.Wilken2021W46NativeRegression.general_agrees_initial
#print axioms LogicUnity.CrossRepo.Wilken2021W46NativeRegression.general_agrees_native
#print axioms LogicUnity.CrossRepo.Wilken2021W46NativeRegression.general_is_native_endpoint
#print axioms LogicUnity.CrossRepo.Wilken2021W46NativeRegression.global_omegaSq
