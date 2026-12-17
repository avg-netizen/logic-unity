import LogicUnity.CrossRepo.Wilken2021W72FirstBandLambda
import LogicUnity.CrossRepo.Wilken2021W51MaximalStep

namespace LogicUnity.CrossRepo.Wilken2021W92FirstBandMaximalDescent
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture (D_eps D_inside)
open LogicUnity.CrossRepo.Wilken2021W68SecondVeblenBand (D_eq_phi20 D_epsilon_fixed)
open LogicUnity.CrossRepo.Wilken2021W71UniformFirstBand
open LogicUnity.CrossRepo.Wilken2021W72FirstBandLambda
noncomputable section

private theorem Fe : IsEps F := by change IsEps (veblen 2 0); rw [← D_eq_phi20]; exact D_eps
private theorem Fi : F < infOp 1 := by change veblen 2 0 < infOp 1; rw [← D_eq_phi20]; exact D_inside
private theorem Fix : ε_ F=F := by change ε_ (veblen 2 0)=veblen 2 0; rw [← D_eq_phi20]; exact D_epsilon_fixed
private theorem eps_lt {i : O} (hi : i < F) : ε_ i < F :=
  ((veblen_right_strictMono 1) hi).trans_eq Fix
private theorem index_of {z : O} (E : IsEps z) (zF : z < F) : ∃ i : O, i < F ∧ ε_ i=z := by
  have h : z∈range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro j hj
    rw [Order.lt_one_iff.mp hj,veblen_zero_apply]
    exact E
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,(veblen_right_strictMono 1).lt_iff_lt.1 (zF.trans_eq Fix.symm),rfl⟩

def latestUnit (z : O) : List O → O
  | [] => 1
  | a::r => if a ≤ z then a else latestUnit z r

private theorem latest_principal {z : O} {r : List O} (p : ∀ a∈r, IsAddPrincipal a) :
    IsAddPrincipal (latestUnit z r) := by
  induction r with
  | nil => exact ⟨isPrincipal_add_one,one_ne_zero⟩
  | cons a r ih =>
    rw [latestUnit]
    split
    · exact p a (by simp)
    · exact ih (fun a h => p a (by simp [h]))

private theorem latest_le {z : O} (p : IsAddPrincipal z) (r : List O) : latestUnit z r ≤ z := by
  induction r with
  | nil => exact one_le_iff_pos.2 p.2.bot_lt
  | cons a r ih => unfold latestUnit; split <;> assumption

inductive Tail where
  | head (z : O) (p : IsAddPrincipal z) (small : z < F)
  | pair (i : O) (small : i < F) (isOmega : Bool)

structure BandState where
  earlier : List O
  earlierPrincipal : ∀ a∈earlier, IsAddPrincipal a
  tail : Tail

def rank (s : BandState) : O × ℕ :=
  match s.tail with
  | .head z _ _ => (z, if latestUnit z s.earlier=z then 0 else 2)
  | .pair i _ _ => (ε_ i,1)

def literalChoice (s : BandState) : Option Next :=
  match s.tail with
  | .head z _ _ => choose 1 (latestUnit z s.earlier) z
  | .pair i _ w => choose 2 (ε_ i) (if w then ω else 1)

private theorem not_root {z : O} (p : IsAddPrincipal z) (h : z < F) : z ∉ range upsilon := by
  rintro ⟨i,rfl⟩
  have iz : i≠0 := fun eq => p.2 (by simp [eq,upsilon_zero])
  have le := upsilon_strictMono.monotone (one_le_iff_pos.2 (pos_iff_ne_zero.2 iz))
  rw [upsilon_one] at le
  exact (h.trans Fi).not_ge le

private theorem end_bounded {x : O} (hx : 0 < x) (hF : x < F) :
    IsAddPrincipal (tEnd x) ∧ tEnd x < F := ⟨tEnd_spec hx.ne',(tEnd_le hx.ne').trans_lt hF⟩

private theorem log_lt_not_eps {z : O} (p : IsAddPrincipal z) (no : ¬IsEps z) :
    log ω z < z := by
  have h : ω^log ω z=z := by
    obtain ⟨e,rfl⟩ := principal_eq_opow p.1 p.2
    rw [log_opow one_lt_omega0]
  exact (log_le_self _ _).lt_of_ne (fun eq => by
    apply no
    change ω^z=z
    rwa [eq] at h)

private theorem quotient_log {a z : O} (ap : IsAddPrincipal a) (zp : IsAddPrincipal z)
    (az : a < z) (ne : ¬IsEps z) : 0 < log ω (z/a) ∧ log ω (z/a) < z := by
  obtain ⟨_,p,l,_⟩ := principal_quotient ap zp az
  obtain ⟨e,eq⟩ := principal_eq_opow p.1 p.2
  have pos : 0 < e := by
    by_contra! n
    have z : e=0 := le_antisymm n zero_le
    rw [z,opow_zero] at eq
    exact l.ne eq
  exact ⟨by rw [← eq,log_opow one_lt_omega0]; exact pos,
    (log_mono_right _ (Ordinal.div_le_of_le_mul
      (le_mul_of_one_le_left zero_le (one_le_iff_pos.2 ap.2.bot_lt)))).trans_lt (log_lt_not_eps zp ne)⟩

private theorem pair_choice {i : O} (hi : i < F) :
    choose 2 (ε_ i) ω=some (.kappa (ε_ i+logend i)) := by
  have a1 := omega0_le_of_opow_self (omega0_opow_epsilon i)
  have m : segmentMu (ε_ i)=ω :=
    (segmentMu_one_of (one_lt_of_eps (omega0_opow_epsilon i)) (epsilon_band_data hi).2.1).trans (mu_full_band hi)
  have l : segmentLambda (ε_ i)=ε_ i+logend i := by
    rw [segmentLambda_core (epsilon_band_data hi).2.1,baseΩ_one,lambda_full_band_exact hi]
  simp [choose,a1.not_gt,m,l,one_lt_omega0.ne']

private theorem end_lambda {i : O} (hi : i < F) :
    let a := ε_ i
    let z := tEnd (a+logend i)
    (IsAddPrincipal z ∧ z < F) ∧ (z=a ∨ z < a) := by
  let a := ε_ i
  let q := logend i
  have ae : IsEps a := omega0_opow_epsilon i
  have ap := epsP₁₉ ae
  have al := eps_lt hi
  have qa := (logend_le_self i).trans_lt (first_band_index_lt hi)
  have h : a+q < F := (epsP₁₉ Fe).1 al (qa.trans al)
  have po : 0 < a+q := ap.2.bot_lt.trans_le le_self_add
  refine ⟨end_bounded po h,?_⟩
  by_cases qz : q=0
  · left
    change tEnd (a+q)=a
    rw [qz,add_zero,tEnd_of_principal ap.1 ap.2]
  · right
    change tEnd (a+q) < a
    rw [tEnd_add a qz]
    exact (tEnd_le qz).trans_lt qa

def afterLog (r : List O) (rp : ∀ a∈r, IsAddPrincipal a)
    (z : O) (zp : IsAddPrincipal z) (h : z < F) (less : latestUnit z r < z) (no : ¬ IsEps z) : BandState :=
  let x := log ω (z/latestUnit z r)
  let bd := quotient_log (latest_principal rp) zp less no
  let nz := end_bounded bd.1 (bd.2.trans h)
  ⟨r,rp,.head (tEnd x) nz.1 nz.2⟩

def afterLambda (r : List O) (rp : ∀ a∈r, IsAddPrincipal a) (i : O) (h : i < F) : BandState :=
  let a := ε_ i
  let x := a+logend i
  let nz := (end_lambda h).1
  ⟨a::r,fun b hb => (List.mem_cons.1 hb).elim (fun e => e.symm ▸ epsP₁₉ (omega0_opow_epsilon i)) (rp b),
    .head (tEnd x) nz.1 nz.2⟩

inductive Moves : BandState → Next → BandState → Prop where
  | logarithm (r : List O) (rp : ∀ a∈r, IsAddPrincipal a)
      (z : O) (zp : IsAddPrincipal z) (h : z < F) (less : latestUnit z r < z) (no : ¬ IsEps z) :
      Moves ⟨r,rp,.head z zp h⟩ (.kappa (log ω (z/latestUnit z r))) (afterLog r rp z zp h less no)
  | epsilon (r : List O) (rp : ∀ a∈r, IsAddPrincipal a) (i : O) (h : i < F)
      (less : latestUnit (ε_ i) r < ε_ i) :
      Moves ⟨r,rp,.head (ε_ i) (epsP₁₉ (omega0_opow_epsilon i)) (eps_lt h)⟩ (.nu ω) ⟨r,rp,.pair i h true⟩
  | lambda (r : List O) (rp : ∀ a∈r, IsAddPrincipal a) (i : O) (h : i < F) :
      Moves ⟨r,rp,.pair i h true⟩ (.kappa (ε_ i+logend i)) (afterLambda r rp i h)

theorem moves_choice {s t : BandState} {a : Next} (h : Moves s a t) :
    literalChoice s=some a := by
  cases h with
  | logarithm r rp z zp sm lt no =>
    simp [literalChoice,choose,lt,not_root zp sm,lt.ne,no]
  | epsilon r rp i sm lt =>
    have P := epsP₁₉ (omega0_opow_epsilon i)
    have nr := not_root P (eps_lt sm)
    have m : segmentMu (ε_ i)=ω :=
      (segmentMu_one_of (one_lt_of_eps (omega0_opow_epsilon i)) (epsilon_band_data sm).2.1).trans (mu_full_band sm)
    have E : IsEps (ε_ i) := omega0_opow_epsilon i
    simp [literalChoice,choose,lt,lt.ne,E,m,nr]
  | lambda _ _ _ hi => exact pair_choice hi

theorem moves_complete {s : BandState} {a : Next} (h : literalChoice s=some a) :
    ∃ t, Moves s a t := by
  obtain ⟨r,rp,t⟩ := s
  cases t with
  | head z zp sm =>
    have nr := not_root zp sm
    rcases (latest_le zp r).eq_or_lt with eq|lt
    · simp [literalChoice,choose,eq] at h
    · by_cases e : IsEps z
      · obtain ⟨i,hi,rfl⟩ := index_of e sm
        have k := Moves.epsilon r rp i hi lt
        have eq := Option.some.inj ((moves_choice k).symm.trans h)
        exact ⟨_,eq ▸ k⟩
      · have k := Moves.logarithm r rp z zp sm lt e
        have eq := Option.some.inj ((moves_choice k).symm.trans h)
        exact ⟨_,eq ▸ k⟩
  | pair i hi w =>
    cases w
    · have no : ¬ ε_ i < (1:O) := (one_lt_of_eps (omega0_opow_epsilon i)).not_gt
      simp [literalChoice,choose,no] at h
    · have k := Moves.lambda r rp i hi
      have eq := Option.some.inj ((moves_choice k).symm.trans h)
      exact ⟨_,eq ▸ k⟩

theorem moves_descent {s t : BandState} {a : Next} (h : Moves s a t) :
    Prod.Lex (· < ·) (· < ·) (rank t) (rank s) := by
  cases h with
  | logarithm r rp z zp sm lt no =>
    apply Prod.Lex.left
    have Q := quotient_log (latest_principal rp) zp lt no
    exact (tEnd_le Q.1.ne').trans_lt Q.2
  | epsilon r rp i sm lt =>
    change Prod.Lex (· < ·) (· < ·) ((ε_ i : O),1)
      ((ε_ i : O),if latestUnit (ε_ i) r=ε_ i then 0 else 2)
    rw [if_neg lt.ne]
    exact Prod.Lex.right _ (by decide)
  | lambda r rp i hi =>
    rcases (end_lambda hi).2 with e|lt
    · change Prod.Lex (· < ·) (· < ·)
        (tEnd (ε_ i+logend i),if latestUnit (tEnd (ε_ i+logend i)) (ε_ i::r)=tEnd (ε_ i+logend i) then 0 else 2)
        (ε_ i,1)
      change tEnd (ε_ i+logend i)=ε_ i at e
      rw [e]
      simpa [latestUnit] using (Prod.Lex.right (ε_ i) (show (0:ℕ) < 1 by decide))
    · exact Prod.Lex.left _ _ lt

def Prev (t s : BandState) : Prop := ∃ a, Moves s a t

theorem wf_maximal : WellFounded Prev := by
  apply Subrelation.wf (r := InvImage (Prod.Lex (α := O) (β := ℕ) (· < ·) (· < ·)) rank)
  · rintro t s ⟨a,h⟩; exact moves_descent h
  · exact InvImage.wf rank (Prod.lex (WellFoundedRelation.mk _ Ordinal.lt_wf) Nat.lt_wfRel).wf

theorem finite_maximal_extension (s : BandState) :
    ∃ t, Relation.ReflTransGen (fun x y => Prev y x) s t ∧ literalChoice t=none := by
  induction s using wf_maximal.induction with
  | _ s ih =>
    cases h : literalChoice s with
    | none => exact ⟨s,.refl,h⟩
    | some a =>
      obtain ⟨t,step⟩ := moves_complete h
      have e : Prev t s := ⟨a,step⟩
      obtain ⟨u,R,H⟩ := ih t e
      have stepR : Relation.ReflTransGen (fun x y => Prev y x) s t := Relation.ReflTransGen.single e
      exact ⟨u,stepR.trans R,H⟩

end
end LogicUnity.CrossRepo.Wilken2021W92FirstBandMaximalDescent
open LogicUnity.CrossRepo.Wilken2021W92FirstBandMaximalDescent
#print axioms moves_choice
#print axioms moves_complete
#print axioms moves_descent
#print axioms wf_maximal
#print axioms finite_maximal_extension
