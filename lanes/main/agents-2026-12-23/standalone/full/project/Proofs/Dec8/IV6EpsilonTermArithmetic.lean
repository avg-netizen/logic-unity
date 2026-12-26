-- Origin: logic-lineages, module Proofs.Dec8.IV6EpsilonTermArithmetic; 175 of 207 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6BandTermCaps
import Proofs.Dec8.IV6EpsilonTermOrder

/-! # IV6EpsilonTermArithmetic

15 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8.EpsTerm:
`head`, `coeff`, `tail`, `View`, `view`, `View.pow_le`, `sum_eq_transport`, `isAtom_iff_epsilon`,
`trailingCode`, `trailingCode_spec`, `cap_eq_transport`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

set_option maxHeartbeats 2400000

universe u

namespace EpsTerm

variable {ι : Type u}

def head : EpsTerm ι → EpsTerm ι
  | .node e _ _ => e
  | t => t

def coeff : EpsTerm ι → ℕ
  | .node _ n _ => n
  | _ => 1

def tail : EpsTerm ι → EpsTerm ι
  | .node _ _ r => r
  | _ => .zero

def weight : EpsTerm ι → ℕ
  | .zero => 0
  | .eps _ => 1
  | .node e _ r => e.weight+r.weight+1

theorem tail_weight_lt {t : EpsTerm ι} (h : t≠.zero) : t.tail.weight<t.weight := by
  cases t <;> simp_all [tail,weight]

structure View (f : ι→Ord) (t : EpsTerm ι) : Prop where
  head_ok : t.head.Valid f
  tail_ok : t.tail.Valid f
  coeff_pos : 0<t.coeff
  tail_lt : t.tail.val f<(ω : Ord)^t.head.val f
  shape : t.val f=(ω : Ord)^t.head.val f*t.coeff+t.tail.val f

theorem view {f : ι→Ord} (ef : ∀ i,(ω : Ord)^f i=f i) {t : EpsTerm ι}
    (hT : t.Valid f) (h : t≠.zero) : View f t := by
  cases t with
  | zero => exact False.elim (h rfl)
  | eps a =>
    refine ⟨trivial,trivial,Nat.one_pos,opow_pos _ omega0_pos,?_⟩
    simp [val,head,coeff,tail,ef a]
  | node e n r => exact ⟨hT.1,hT.2.1,hT.2.2.1,hT.2.2.2.1,rfl⟩

theorem View.pow_le {f : ι→Ord} {t : EpsTerm ι} (v : View f t) :
    (ω : Ord)^t.head.val f≤t.val f :=
  v.shape ▸ omega_term_ge_head _ v.coeff_pos _

theorem View.lt_pow {f : ι→Ord} {t : EpsTerm ι} (v : View f t) {e : Ord} (h : t.head.val f<e) :
    t.val f<(ω : Ord)^e := by
  rw [v.shape]
  exact (omega_term_lt_next_head _ _ v.tail_lt).trans_le
    ((Ordinal.isNormal_opow one_lt_omega0).monotone (Order.succ_le_of_lt h))

theorem sum_eq_transport [LinearOrder ι] {f g : ι→Ord}
    (mf : StrictMono f) (mg : StrictMono g)
    (ef : ∀ i,(ω : Ord)^f i=f i) (eg : ∀ i,(ω : Ord)^g i=g i)
    (x y z : EpsTerm ι)
    (hx : x.Valid f) (hy : y.Valid f) (hz : z.Valid f)
    (hx' : x.Valid g) (hy' : y.Valid g) (hz' : z.Valid g) :
    x.val f+y.val f=z.val f ↔ x.val g+y.val g=z.val g := by
  by_cases x0 : x=.zero
  · subst x
    simpa only [val,zero_add] using eq_transport mf mg ef eg hy hz hy' hz'
  by_cases y0 : y=.zero
  · subst y
    simpa only [val,add_zero] using eq_transport mf mg ef eg hx hz hx' hz'
  by_cases z0 : z=.zero
  · subst z
    exact iff_of_false
      ((val_pos_of_ne_zero ef hx x0).trans_le le_self_add).ne'
      ((val_pos_of_ne_zero eg hx' x0).trans_le le_self_add).ne'
  have XF := view ef hx x0
  have XG := view eg hx' x0
  have YF := view ef hy y0
  have YG := view eg hy' y0
  have ZF := view ef hz z0
  have ZG := view eg hz' z0
  have hLess := lt_transport mf mg ef eg XF.head_ok YF.head_ok XG.head_ok YG.head_ok
  have hMore := lt_transport mf mg ef eg YF.head_ok XF.head_ok YG.head_ok XG.head_ok
  have hSame := eq_transport mf mg ef eg XF.head_ok YF.head_ok XG.head_ok YG.head_ok
  rcases lt_trichotomy (x.head.val f) (y.head.val f) with hl|he|hg
  · have absorb {v : ι→Ord} (VX : View v x) (VY : View v y) (lt : x.head.val v<y.head.val v) :
        x.val v+y.val v=y.val v :=
      (isPrincipal_add_omega0_opow _ : IsPrincipal (· + ·) _).add_eq_right_of_le (VX.lt_pow lt) VY.pow_le
    rw [absorb XF YF hl,absorb XG YG (hLess.mp hl)]
    exact eq_transport mf mg ef eg hy hz hy' hz'
  · have merge {v : ι→Ord} (VX : View v x) (VY : View v y) (VZ : View v z)
        (h : x.head.val v=y.head.val v) :
        x.val v+y.val v=z.val v ↔
          y.head.val v=z.head.val v ∧ x.coeff+y.coeff=z.coeff ∧ y.tail.val v=z.tail.val v := by
      have absorb : x.tail.val v+y.val v=y.val v :=
        (isPrincipal_add_omega0_opow _ : IsPrincipal (· + ·) _).add_eq_right_of_le
          (h ▸ VX.tail_lt) VY.pow_le
      rw [VX.shape,add_assoc,absorb,VY.shape,h,←add_assoc,←mul_add,←Nat.cast_add,VZ.shape]
      exact eq_omega_terms (Nat.add_pos_left VX.coeff_pos _) VZ.coeff_pos VY.tail_lt VZ.tail_lt
    rw [merge XF YF ZF he,merge XG YG ZG (hSame.mp he)]
    exact and_congr (eq_transport mf mg ef eg YF.head_ok ZF.head_ok YG.head_ok ZG.head_ok)
      (and_congr_right fun _ => eq_transport mf mg ef eg YF.tail_ok ZF.tail_ok YG.tail_ok ZG.tail_ok)
  · have addSmall {v : ι→Ord} (VX : View v x) (VZ : View v z)
        (small : y.val v<(ω : Ord)^x.head.val v) :
        x.val v+y.val v=z.val v ↔ x.head.val v=z.head.val v ∧
          x.coeff=z.coeff ∧ x.tail.val v+y.val v=z.tail.val v := by
      rw [VX.shape,VZ.shape,add_assoc]
      exact eq_omega_terms VX.coeff_pos VZ.coeff_pos
        ((isPrincipal_add_omega0_opow _ : IsPrincipal (· + ·) _) VX.tail_lt small) VZ.tail_lt
    rw [addSmall XF ZF (YF.lt_pow hg),addSmall XG ZG (YG.lt_pow (hMore.mp hg))]
    exact and_congr (eq_transport mf mg ef eg XF.head_ok ZF.head_ok XG.head_ok ZG.head_ok)
      (and_congr_right fun _ => sum_eq_transport mf mg ef eg x.tail y z.tail
        XF.tail_ok hy ZF.tail_ok XG.tail_ok hy' ZG.tail_ok)
termination_by x.weight
decreasing_by exact tail_weight_lt x0

theorem isAtom_iff_epsilon {f : ι→Ord} (ef : ∀ i,(ω : Ord)^f i=f i)
    (t : EpsTerm ι) (ht : t.Valid f) : t.IsAtom ↔ (ω : Ord)^t.val f=t.val f := by
  induction t with
  | zero =>
    change False ↔ ω^(0 : Ord)=0
    simp
  | eps a => exact iff_of_true trivial (ef a)
  | node e n r ihE _ =>
    obtain ⟨he,hr,hn,hR,proper⟩ := ht
    apply iff_of_false (by simp [IsAtom])
    intro eqa
    let x := (.node e n r : EpsTerm ι).val f
    have E : ω^e.val f*n+r.val f=ω^x*(1 : ℕ)+(0 : Ord) := by
      change (ω : Ord)^x=ω^e.val f*n+r.val f at eqa
      simpa only [Nat.cast_one,mul_one,add_zero] using eqa.symm
    obtain ⟨E',n1,rz⟩ := (eq_omega_terms hn Nat.one_pos hR (opow_pos _ omega0_pos)).mp E
    have htE : (ω : Ord)^e.val f=e.val f := by rw [E']; exact eqa
    exact proper ⟨(ihE he).mpr htE,n1,(val_zero_iff ef hr).mp rz⟩

noncomputable def trailingCode : EpsTerm ι → EpsTerm ι
  | .zero => .zero
  | .eps a => .eps a
  | .node e _ r => if r=.zero then e else r.trailingCode

theorem trailingCode_spec {f : ι→Ord} (ef : ∀ i,(ω : Ord)^f i=f i)
    (t : EpsTerm ι) (ht : t.Valid f) (pos : 0<t.val f) :
    t.trailingCode.Valid f ∧ t.trailingCode.val f=trailingPower (t.val f) := by
  induction t with
  | zero => cases (lt_irrefl _ pos)
  | eps a =>
    refine ⟨trivial,le_antisymm ?_ (trailingPower_le pos)⟩
    exact (powOmega_dvd_trailingPower_iff pos (f a)).mp (by change ω^f a ∣ f a; rw [ef a])
  | node e n r _ ih =>
    by_cases zr : r=.zero
    · subst r
      refine ⟨?_,?_⟩
      · simpa [trailingCode] using ht.1
      · simpa [trailingCode,val] using (trailingPower_of_pure_term (e.val f) ht.2.2.1).symm
    · obtain ⟨ok,eq⟩ := ih ht.2.1 (val_pos_of_ne_zero ef ht.2.1 zr)
      exact ⟨by simpa only [trailingCode,if_neg zr] using ok,
        by simpa only [trailingCode,if_neg zr,val] using
          eq.trans (trailingPower_of_sum_term _ _ (val_pos_of_ne_zero ef ht.2.1 zr) ht.2.2.2.1).symm⟩

theorem node_cap_spec {f : ι→Ord} (ef : ∀ i,(ω : Ord)^f i=f i)
    {e r : EpsTerm ι} {n : ℕ} (h : (EpsTerm.node e n r).Valid f) :
    nonEpsilonCap ((EpsTerm.node e n r).val f)=
      if n=1 ∧ r=.zero ∧ e≠.zero then (EpsTerm.node e n r).val f+e.trailingCode.val f
      else (EpsTerm.node e n r).val f := by
  by_cases H : n=1 ∧ r=.zero ∧ e≠.zero
  · obtain ⟨rfl,rfl,hE⟩ := H
    have epos := val_pos_of_ne_zero ef h.1 hE
    rw [if_pos ⟨rfl,rfl,hE⟩]
    simp only [val,Nat.cast_one,mul_one,add_zero,nonEpsilonCap_of_power epos]
    rw [(trailingCode_spec ef e h.1 epos).2]
  · rw [if_neg H]
    unfold nonEpsilonCap
    refine dif_neg fun ⟨u,up,eq⟩ => ?_
    have E : (ω : Ord)^e.val f*n+r.val f=ω^u*(1 : ℕ)+(0 : Ord) := by
      simpa only [Nat.cast_one,mul_one,add_zero,val] using eq
    obtain ⟨eu,n1,r0⟩ := (eq_omega_terms h.2.2.1 Nat.one_pos h.2.2.2.1 (opow_pos _ omega0_pos)).mp E
    have ne : e≠.zero := by intro ze; subst e; exact up.ne' eu.symm
    exact H ⟨n1,(val_zero_iff ef h.2.1).mp r0,ne⟩

theorem cap_eq_transport [LinearOrder ι] {f g : ι→Ord}
    (mf : StrictMono f) (mg : StrictMono g)
    (ef : ∀ i,(ω : Ord)^f i=f i) (eg : ∀ i,(ω : Ord)^g i=g i)
    (x y : EpsTerm ι) (hx : x.Valid f) (hy : y.Valid f)
    (hx' : x.Valid g) (hy' : y.Valid g) (non : ¬x.IsAtom) :
    nonEpsilonCap (x.val f)=y.val f ↔ nonEpsilonCap (x.val g)=y.val g := by
  cases x with
  | zero =>
    have h : nonEpsilonCap 0=0 := by
      unfold nonEpsilonCap
      exact dif_neg fun ⟨u,_,E⟩ => (opow_pos u omega0_pos).ne' E.symm
    simpa only [val,h] using eq_transport mf mg ef eg hx hy hx' hy'
  | eps a => exact (non trivial).elim
  | node e n r =>
    rw [node_cap_spec ef hx,node_cap_spec eg hx']
    split
    · rename_i H
      have s := (trailingCode_spec ef e hx.1 (val_pos_of_ne_zero ef hx.1 H.2.2)).1
      have t := (trailingCode_spec eg e hx'.1 (val_pos_of_ne_zero eg hx'.1 H.2.2)).1
      exact sum_eq_transport mf mg ef eg _ _ _ hx s hy hx' t hy'
    · exact eq_transport mf mg ef eg hx hy hx' hy'

end EpsTerm

end Proofs.Dec8
