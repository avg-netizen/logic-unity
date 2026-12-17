import LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
import LogicUnity.CrossRepo.Wilken2021W68SecondVeblenBand

namespace LogicUnity.CrossRepo.Wilken2021W69LocalMultipleKappa
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
open LogicUnity.CrossRepo.Wilken2021W33ResolvedANF hiding normalize
open LogicUnity.CrossRepo.Wilken2021W34LogMeasure (baseAtom baseAtom_value)
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W45FirstSegmentKappaDepth
open LogicUnity.CrossRepo.Wilken2021W47EpsilonOmegaDepth (chosenCut_is_canonical_head)
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents hiding O
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture
open LogicUnity.CrossRepo.Wilken2021W22Witness
noncomputable section

abbrev ev := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO

def atom (a : O) : Atom := ⟨a,0,.hole 0⟩

def repeats (a : O) : ℕ → Code
  | 0 => .hole 0
  | n+1 => .sum (atom a).code (repeats a n)

private theorem atom_eval {a : O} (h : IsE1 a) : (atom a).value=a := baseAtom_value h

private theorem mul_left_succ (a : O) (n : ℕ) : a + a*(n:O)=a*((n+1:ℕ):O) := by
  have k : (1:O)+(n:O)=((n+1:ℕ):O) := by
    rw [← Nat.cast_one,← Nat.cast_add,Nat.add_comm]
  rw [← k,mul_add,mul_one]

theorem repeats_value {a : O} (h : IsE1 a) (n : ℕ) : val (repeats a n)=a*(n:O) := by
  induction n with
  | zero => simp [repeats,val]
  | succ n ih =>
    change (atom a).value+val (repeats a n)=_
    rw [atom_eval h,ih,mul_left_succ]

theorem repeats_canon (s : State) (n : ℕ) :
    Canon (refScope s.stack.bases) s.stack.base (repeats s.stack.base n) := by
  let a := s.stack.base
  have e := s.stack.baseE s.legal
  have cap := s.stack.countable_base s.legal
  have L := baseLadder e
  have ha : (atom a).value=a := atom_eval e
  have front_le (m : ℕ) : front (repeats a m)≤(atom a).value := by
    cases m with
    | zero => exact zero_le
    | succ m => exact le_rfl
  induction n with
  | zero => exact Canon.nil _
  | succ n ih =>
    apply Canon.cons (a := atom a) e cap
      (show (0:O)< thetaLimSup (baseΩ a) 1 from (L.pos 1).trans (Omega_lt_thetaLimSup L 0)) _ (.nil _) ih
    · exact front_le n
    · change a=(if (0:ℕ)=0 then refScope s.stack.bases a (atom a).value else a)
      rw [if_pos rfl,ha,refScope_stay _ le_rfl]

private theorem local_on_base (s : State) {a : O} (e : IsEps a)
    (hot : s.stack=.push .unit a) (h : s.x=a) (ev1 : ev [a]=a) : kappaDepth s=(a,0) := by
  have po : IsAddPrincipal s.x := h.symm ▸ epsP₁₉ e
  have base : s.x=s.stack.base := by rw [h,hot]; rfl
  have pbase : IsAddPrincipal s.stack.base := base ▸ po
  rw [kappaDepth_unfold,body]
  simp [selectPlan,base,pbase,pbase.2]
  rw [principalκ,hot,h]
  change localKappaPrincipal 0 0 [a] a=a
  have cut : kappaCut 0 0 [a] a=[] := by
    simp [kappaCut,segPrefix,evalLast,upsilon_zero,one_lt_of_eps e]
  unfold localKappaPrincipal
  rw [cut]
  simpa using ev1

private theorem mult_nonprincipal {a : O} (apos : 0< a) (n : ℕ) :
    ¬ IsAddPrincipal (a*((n+2:ℕ):O)) := by
  intro h
  have nn : (1:O)<((n+2:ℕ):O) := by
    rw [← Nat.cast_one]
    exact_mod_cast (show 1<n+2 by omega)
  have l : a< a*((n+2:ℕ):O) :=
    (mul_one a).symm.trans_lt ((mul_lt_mul_iff_of_pos_left apos).2 nn)
  have r : a*((n+1:ℕ):O)< a*((n+2:ℕ):O) :=
    (mul_lt_mul_iff_of_pos_left apos).2 (by exact_mod_cast (show n+1< n+2 by omega))
  have bad : a + a*((n+1:ℕ):O) < a*((n+2:ℕ):O) := h.1 l r
  rw [mul_left_succ] at bad
  exact (lt_irrefl _) bad

theorem local_finite_multiples {a : O} (e : IsEps a) (ev1 : ev [a]=a) (n : ℕ) :
    ∀ (s : State), s.stack=.push .unit a → s.x=a*(n:O) → kappaDepth s=(a*(n:O),0) := by
  induction n with
  | zero =>
    intro s _ hx
    have z : s.x=0 := by simpa using hx
    rw [kappaDepth_unfold,body]
    simp [selectPlan,z]
  | succ n ih =>
    intro s hot hx
    cases n with
    | zero =>
      simpa using local_on_base s e hot (by simpa using hx) ev1
    | succ m =>
      have cast : (m+1+1:ℕ)=m+2 := rfl
      have arg : s.x=a*((m+2:ℕ):O) := hx
      have apos := zero_lt_one.trans (one_lt_of_eps e)
      have z : s.x≠0 := by
        rw [arg]
        exact mul_ne_zero apos.ne' (by exact_mod_cast (show (m+2:ℕ)≠0 by omega))
      have p : ¬ IsAddPrincipal s.x := arg.symm ▸ mult_nonprincipal apos m
      have base : s.stack.base=a := by rw [hot]; rfl
      have c := repeats_canon s (m+2)
      rw [base] at c
      have v : val (.sum (atom a).code (repeats a (m+1)))=s.x :=
        (repeats_value (.inr e) (m+2)).trans arg.symm
      have C : Canon (refScope s.stack.bases) s.stack.base (.sum (atom a).code (repeats a (m+1))) := by
        rw [base]
        exact c
      obtain ⟨g,d⟩ := chosenCut_is_canonical_head s z p C v
      rw [atom_eval (.inr e)] at g
      rw [repeats_value (.inr e)] at d
      have kG := local_on_base (s.cut (chosenCut s z p).g (chosenCut s z p).gle) e hot g ev1
      have kD := ih (s.cut (chosenCut s z p).d (chosenCut s z p).dle) hot d
      rw [kappaDepth_sum s z p,kG,kD]
      simp only [Pair.total,add_zero,mul_left_succ]

private theorem singleton_D_eval : ev [D]=D := by
  have H := (theta0_data stdLadder bigArg_dom (TLim_mono stdLadder
    (TLim.add (show TLim stdΩ 0 (stdΩ 1) from
      (thetaLim_zero stdLadder 1) ▸ TLim.high (by decide) (stdLadder.pos 3) (TLim.lowΩ (stdLadder.pos 0)))
      (show TLim stdΩ 0 (stdΩ 1) from
      (thetaLim_zero stdLadder 1) ▸ TLim.high (by decide) (stdLadder.pos 3) (TLim.lowΩ (stdLadder.pos 0)))) 0 le_rfl)).1
  have U := UpperClosed.sum (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide))
    (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide))
  have gt : stdΩ 0< D := D_one
  have len : locLen stdΩ D=1 := by
    apply locLen_one_of_next stdLadder H gt
    apply locNext_max stdLadder H gt H.self_mem gt
    intro b hb bl
    rcases theta_closed_cases stdLadder U bigArg_dom hb.1 hb.2.1 hb.2.2.2 with e|e
    · exact e ▸ le_rfl
    · exact (bl.not_ge e).elim
  have ts : tsBase 1 D=[D] := by
    rw [tsBase_mult (.inl rfl) (epsMult₁₉ D_eps) D_one D_inside]
    exact tsMult_of_locLen_one (by rwa [baseΩ_one])
  have seg := upsilonSeg_eq_zero_iff.2 (D_inside.trans_eq upsilon_one.symm)
  have ext : tsExt D=tsBase 1 D := by
    simpa [segPrefix,upsilon_zero] using tsExt_eq_base seg (Or.inl rfl)
  exact (ext.trans ts) ▸
    (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ (epsP₁₉ D_eps)

theorem local_q2_endpoint_pair : corePair [D] (D+D)=(D+D,0) := by
  have legal : (stackOf [D]).Legal :=
    ⟨trivial,D_eps,D_one,D_inside,D_inside.le,D_inside.le⟩
  have cap : (stackOf [D]).cap=D+D := by
    change lambdaOp (baseΩ 1) (baseΩ D) D=_
    rw [baseΩ_one,lambda_D]
  have ep : IsEps (infOp (1:O)) := opow_infOp (.inl rfl)
  have hI : D+D< infOp (stackOf [D]).base :=
    (principal_of_eps ep D_inside D_inside).trans_eq (Stack.shared_inf legal).symm
  have scope : CoreKappaScope [D] (D+D) := ⟨legal,cap.ge,hI⟩
  rw [corePair,dif_pos scope]
  have eq : D+D = D*((2:ℕ):O) := by simpa using mul_left_succ D 1
  exact (local_finite_multiples D_eps singleton_D_eval 2 _ rfl eq).trans (by rw [eq])

theorem q2_rho_quotient :
    let p := rhoExt (baseΩ D) (muBase 1 D)
    let v := (corePair [D] p).1 + (corePair [D] p).2
    v/D=2 ∧ v%D=0 := by
  dsimp only
  rw [chi_rho_at_mu.2,local_q2_endpoint_pair,add_zero]
  have eq : D+D=D*(2:O) := by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [eq,Ordinal.mul_div_cancel _ (zero_lt_one.trans D_one).ne',mul_mod]
  exact ⟨rfl,rfl⟩

theorem q2_local_multiplicity_bound (j : O) :
    let p := rhoExt (baseΩ D) (muBase 1 D)
    let v := (corePair [D] p).1 + (corePair [D] p).2
    D*j≤v ↔ j≤2 := by
  dsimp only
  rw [chi_rho_at_mu.2,local_q2_endpoint_pair,add_zero]
  have eq : D+D=D*(2:O) := by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [eq,mul_le_mul_iff_of_pos_left (zero_lt_one.trans D_one)]

end
end LogicUnity.CrossRepo.Wilken2021W69LocalMultipleKappa

open LogicUnity.CrossRepo.Wilken2021W69LocalMultipleKappa
#print axioms repeats_value
#print axioms repeats_canon
#print axioms local_finite_multiples
#print axioms local_q2_endpoint_pair
#print axioms q2_rho_quotient
#print axioms q2_local_multiplicity_bound
