import LogicUnity.CrossRepo.Wilken2021W101FiniteTailAdditiveInverse
import LogicUnity.CrossRepo.Wilken2021W73IntrinsicKappaSplit

namespace LogicUnity.CrossRepo.Wilken2021W102IntrinsicCountableAdditiveCut
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O floorBase_cover)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W73IntrinsicKappaSplit (canonical_val_lt_of_front)

theorem intrinsic_additive_cut {C : Block} (s : State C) (z : s.x≠0) (p : ¬ IsAddPrincipal s.x) :
    let C := chosenCut s z p
    C.g=ω^log ω s.x ∧ C.d=s.x-ω^log ω s.x := by
  let C := chosenCut s z p
  have nz := C.principal.2
  obtain ⟨e,ee⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 C.principal.1).resolve_left nz
  have ed : ω^e=C.g := ee
  have gLT : C.g<ω^(e+1) := by
    rw [← ed]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _)
  obtain ⟨r,hr,rv,fr⟩ := C.ordered
  have I : C.d<ω^(e+1) := by
    rw [← rv]
    exact canonical_val_lt_of_front hr (isPrincipal_add_omega0_opow _)
      (opow_pos _ omega0_pos) (fr.trans_lt gLT)
  have hX : s.x<ω^(e+1) := by
    rw [← C.sum_eq]
    exact isPrincipal_add_omega0_opow _ gLT I
  have eq : log ω s.x=e := (log_eq_iff one_lt_omega0 z _).2 ⟨ed ▸ C.gle,hX⟩
  rw [eq]
  refine ⟨ee.symm,?_⟩
  rw [ed]
  exact (Ordinal.add_sub_cancel C.g C.d).symm.trans (congrArg (· - C.g) C.sum_eq)

theorem finite_tail_same_segment {a : O} (_p : IsAddPrincipal a) (n : ℕ) :
    upsilonSeg (a+n)=upsilonSeg a := by
  let u := upsilonSeg a
  obtain ⟨L,lo,hi⟩ := upsilonSeg_spec a
  change upsilon (u.1+(u.2:O)) ≤ a at lo
  change a < upsilon (u.1+(u.2:O)+1) at hi
  let B := upsilon (u.1+(u.2:O)+1)
  have E : IsEps B := upsilon_succ_eps _
  have nB := (natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self E)
  exact upsilonSeg_unique L (lo.trans le_self_add) ((epsP₁₉ E).1 hi nB)

theorem finite_tail_countable {a : O} (p : IsAddPrincipal a) (ac : a < ω₁) (n : ℕ) :
    a+n < ω₁ := by
  let B := blockOf a ac
  have e := finite_tail_same_segment p n
  have z : a+n < infOp B.floor := by
    have Q := floorBase_cover (a+n)
    simpa [B,blockOf,Block.floor,LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.floorBase,e] using Q
  exact z.trans (infOp_lt_omega1 B.floorE B.small)

private theorem leading_finite {a : O} (p : IsAddPrincipal a) (n : ℕ) :
    ω^log ω (a+n)=a := by
  obtain ⟨e,rfl⟩ := principal_eq_opow p.1 p.2
  have pa : (0:O)<ω^e := opow_pos _ omega0_pos
  have s : (0:O)<ω^e+(n:O) := pa.trans_le le_self_add
  have A : ω^e < ω^(e+1) := (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one e)
  have M : (n:O) < ω^(e+1) := (natCast_lt_omega0 n).trans_le
    ((opow_one (ω:O)).symm.trans_le ((opow_le_opow_iff_right one_lt_omega0).2 le_add_self))
  have H := (log_eq_iff one_lt_omega0 s.ne' _).2
    ⟨le_self_add,isPrincipal_add_omega0_opow _ A M⟩
  rw [H]

private theorem finite_tail_not_principal {a : O} (p : IsAddPrincipal a) {n : ℕ}
    (np : 0 < n) : ¬ IsAddPrincipal (a+n) := by
  intro P
  have A : a < a+(n:O) := by
    have pos : (0:O) < (n:O) := by simpa only [Nat.cast_zero] using (Nat.cast_lt.2 np : ((0:ℕ):O) < (n:O))
    simpa using (add_lt_add_iff_left a).2 pos
  have L : (n:O)<a+n := by
    have H := add_le_add_left (one_le_iff_pos.2 p.2.bot_lt) (n:O)
    have E : (1:O)+(n:O)=((n+1:ℕ):O) := by
      rw [← Nat.cast_one,← Nat.cast_add]
      congr 1
      omega
    rw [E] at H
    exact (Nat.cast_lt.2 (Nat.lt_succ_self n)).trans_le H
  exact (lt_irrefl _) (P.1 A L)

private theorem block_eq {x y : O} (bx : x < ω₁) (by' : y < ω₁) (h : upsilonSeg x=upsilonSeg y) :
    blockOf x bx=blockOf y by' := by
  have ext (C D : Block) (l : C.limit=D.limit) (m : C.width=D.width) : C=D := by
    rcases C with ⟨p,q,L,b⟩
    rcases D with ⟨r,s,R,B⟩
    change p=r at l
    change q=s at m
    subst r
    subst s
    rfl
  exact ext _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem same_unit_value {C D : Block} (e : C=D) (x y : O) (H : x=y)
    (a : x < infOp C.floor) (b : y < infOp D.floor) :
    localCountableFix (⟨.unit,x,trivial,a.le,a⟩ : State C) =
      localCountableFix (⟨.unit,y,trivial,b.le,b⟩ : State D) := by
  subst y
  subst D
  rfl

theorem global_finite_tail {a : O} (p : IsAddPrincipal a) (ac : a < ω₁) {n : ℕ} (np : 0 < n) :
    globalFix (a+n) (finite_tail_countable p ac n)=((globalFix a ac).total+n,0) := by
  let x := a+(n:O)
  let xc := finite_tail_countable p ac n
  let s := rootState x xc
  have z : s.x≠0 := (p.2.bot_lt.trans_le le_self_add).ne'
  have P : ¬ IsAddPrincipal s.x := finite_tail_not_principal p np
  let K := chosenCut s z P
  obtain ⟨g,d⟩ : K.g=ω^log ω s.x ∧ K.d=s.x-ω^log ω s.x := intrinsic_additive_cut s z P
  have lead : ω^log ω s.x=a := leading_finite p n
  rw [lead] at g d
  have de : K.d=(n:O) := d.trans (Ordinal.add_sub_cancel a (n:O))
  have head : localCountableFix (s.cut K.g K.gle)=globalFix a ac := by
    obtain hs : K.g < infOp (blockOf x xc).floor := K.gle.trans_lt s.inside
    rw [globalFix_unfold ac p.2]
    change localCountableFix (⟨.unit,K.g,trivial,hs.le,hs⟩ : State (blockOf x xc)) =
      localCountableFix (⟨.unit,a,trivial,(floorBase_cover a).le,floorBase_cover a⟩ : State (blockOf a ac))
    change K.g=a at g
    have same := block_eq xc ac (finite_tail_same_segment p n)
    exact same_unit_value same K.g a g hs (floorBase_cover a)
  have tail : localCountableFix (s.cut K.d K.dle)=((n:O),0) := fixed_nat _ n _ de
  rw [globalFix_unfold xc z,localCountableFix,fixed_sum _ _ z P]
  change ((localCountableFix (s.cut K.g K.gle)).total+(localCountableFix (s.cut K.d K.dle)).1,
    (localCountableFix (s.cut K.d K.dle)).2)=_
  rw [head,tail]

end LogicUnity.CrossRepo.Wilken2021W102IntrinsicCountableAdditiveCut
open LogicUnity.CrossRepo.Wilken2021W102IntrinsicCountableAdditiveCut
#print axioms intrinsic_additive_cut
#print axioms finite_tail_same_segment
#print axioms finite_tail_countable
#print axioms global_finite_tail
