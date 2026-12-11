import LogicUnity.CrossRepo.DoubleOmegaAnchorTailCopy
import LogicUnity.CrossRepo.OmegaMultipleSuccessorPolynomialCarry

/-! Arbitrary finite-power carries after two exact anchor blocks.
Both anchors and the lower polynomial use one finite copy. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem two_anchor_low {a : O} (ea : (ω:O)^a=a) : a≤doubleOmegaCopies 2 a := by
  have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
  have E : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [E]
  exact A.le.trans le_self_add

theorem two_anchor_protected_tail_step (hR : presents (·≤1) true R)
    {D : ℕ} {floor a r : O} {G : O→O} (P : ProtectedPowerTail R D floor G)
    (ea : (ω:O)^a=a) (fa : floor<a) (ra : r<a) :
    R 1 a (doubleOmegaCopies 2 a+G a+(r+1)) ↔
      ∀ p<a, ∃ e, p<e ∧ e<a ∧ floor<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (doubleOmegaCopies 2 e+G e+r) := by
  constructor
  · intro H
    obtain ⟨q,_,cap,protect⟩ := P.trace ea fa
    have bound := (le_self_add : nestedPower a D≤nestedPower a D+a).trans
      (nested_power_end_le_double_anchor ea D)
    have Ga : G a≤doubleOmegaAnchor a := by
      have L := P.small ea fa (r:=0) (epsilon_pos ea)
      rw [add_zero] at L
      exact L.le.trans bound
    exact protected_two_anchor_tail_reflect_through hR (by decide) D ea fa ra Ga q
      (fun x hx=>(cap x hx).le.trans bound)
      (fun f C fix e fl nested=>protect f C fix e fl (fun i hi=>nested i hi.le)) H
  · intro H
    obtain ⟨term,TERM⟩ := P.term
    have full {x : O} (e : (ω:O)^x=x) (fl : floor<x) (rt : r<x) :
        let t := attachDoubleOmegaAnchors 2 (term r)
        t.IsNew ∧ t.Valid x ∧ t.val x=doubleOmegaCopies 2 x+G x+r := by
      obtain ⟨V,E⟩ := TERM e fl rt
      have L : (term r).val x<doubleOmegaAnchor x := by
        rw [E]
        exact (P.small e fl rt).trans_le
          (le_self_add.trans (nested_power_end_le_double_anchor e D))
      obtain ⟨N,W,Eq⟩ := attachDoubleOmegaAnchors_ok e (by decide : 0<(2:ℕ)) V L
      exact ⟨N,W,by rw [Eq,E,add_assoc]⟩
    obtain ⟨N,V,E⟩ := full ea fa ra
    have j := rowOne_succ_of_cofinal_bandTerms hR ea V N (by
      intro p pa
      obtain ⟨e,ep,ea',fl,rt,ep',row⟩ := H p pa
      obtain ⟨_,V',E'⟩ := full ep' fl rt
      exact ⟨e,ea',ep,ep',V',E'.symm ▸ row⟩)
    rwa [E,Order.succ_eq_add_one,add_assoc] at j

noncomputable def PowerContext.twoAnchorTop {d D : ℕ} (C : PowerContext d D) (a : O) : O :=
  doubleOmegaCopies 2 a+C.prefix a

private noncomputable def twoAnchorSource {D : ℕ} (C : PowerContext 0 D) (u a : O) : O :=
  C.twoAnchorTop a+a*u

private theorem two_anchor_extend {d D : ℕ} (C : PowerContext (d+1) D) (q a : O) :
    (C.extend q).twoAnchorTop a=C.twoAnchorTop a+nestedPower a d*q := by
  simp only [PowerContext.twoAnchorTop,PowerContext.prefix,add_assoc]

private theorem two_anchor_source_chart (hR : presents (·≤1) true R) {D : ℕ} (C : PowerContext 0 D) :
    SourceOffsetChart R C.floor (twoAnchorSource C) (twoAnchorSource C) := by
  refine ⟨?_,?_,?_,fun _ _ _=>Iff.rfl,?_,?_⟩
  · intro a ea
    exact (isNormal_add_right _).comp (isNormal_mul_right (epsilon_pos ea))
  · intro a ea _ _
    exact (two_anchor_low ea).trans (le_self_add.trans le_self_add)
  · intro a u ea _ _
    exact (two_anchor_low ea).trans (le_self_add.trans le_self_add)
  · intro a u _ _ _
    simp only [twoAnchorSource,mul_add,mul_one,add_assoc]
  · intro a u r ea fa ra
    have P := PowerTail.protected hR (C.plug (.source u))
    have trace : ProtectedPowerTail R D (max C.floor u) (fun b=>C.prefix b+b*u) := by
      have E : (C.plug (.source u)).eval=(fun b=>C.prefix b+b*u) := by
        funext b
        exact C.plug_eval _ b
      rwa [E,C.plug_floor] at P
    simpa only [twoAnchorSource,PowerContext.twoAnchorTop,add_assoc] using
      two_anchor_protected_tail_step hR trace ea fa ra

/-- The whole finite carry above an already described proper
ordinal coefficient, even if that coefficient is infinite. -/
theorem PowerContext.twoAnchorCarry (hR : presents (·≤1) true R)
    (n : ℕ) :
    ∀ {D : ℕ} (C : PowerContext n D) {f : O→O}, EpsilonBase f →
      ∀ {start : O}, (start=0 ∨ start=1) →
      (∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i) →
      (∀ {a : O}, (ω : O)^a=a → C.floor<a →
        (R 1 a (C.twoAnchorTop a) ↔ a∈Set.range (veblenWith f start))) →
      ∀ {a : O}, (ω : O)^a=a → C.floor<a →
        (R 1 a (C.twoAnchorTop a+nestedPower a n) ↔ Sd n f a=a) := by
  induction n with
  | zero =>
    intro D C f hf start st eps base a ea fa
    have sq : nestedPower a 0=a*a := by
      change a^((2:ℕ):O)=a*a
      rw [opow_natCast,pow_two]
    rw [sq]
    change R 1 a (C.twoAnchorTop a+a*a) ↔ diagonal f a=a
    have H := (two_anchor_source_chart hR C).phase hR hf.normal st eps
      (fun {b} eb fb=>by simpa only [twoAnchorSource,mul_zero,add_zero] using base eb fb)
      a a ea fa le_rfl
    simpa only [twoAnchorSource,epsilon_shift ea st,range_self_diagonal hf] using H
  | succ n ih =>
    intro D C f hf start st eps base a ea fa
    let Y (u x : O) := C.twoAnchorTop x+nestedPower x n*u
    have seed : ∀ {x : O}, (ω : O)^x=x → C.floor<x → (R 1 x (Y 1 x) ↔ Sd n f x=x) := by
      intro x eb fb
      have F : (C.extend 0).floor=C.floor := by simp [PowerContext.floor]
      have E (x : O) : (C.extend 0).twoAnchorTop x=C.twoAnchorTop x := by
        rw [two_anchor_extend,mul_zero,add_zero]
      have H := ih (C.extend 0) hf st eps
        (fun {x} ex fx=>by simpa only [E] using base ex (by simpa only [F] using fx))
        eb (by simpa only [F] using fb)
      simpa only [Y,mul_one,E] using H
    have step : ∀ {v : O}, 0<v →
        (∀ {x : O}, (ω : O)^x=x → C.floor<x → v<x →
          (R 1 x (Y v x) ↔ coefficientTest (Sd n) f v x)) →
        ∀ {x : O}, (ω : O)^x=x → C.floor<x → v<x →
          (R 1 x (Y (v+1) x) ↔ Sd n (Lv (Sd n) f v) x=x) := by
      intro v _ bv x eb fb vb
      have F : (C.extend v).floor=max C.floor v := rfl
      have E (x : O) : (C.extend v).twoAnchorTop x=Y v x := two_anchor_extend C v x
      have shift : squarePhaseShift v=0 ∨ squarePhaseShift v=1 := by
        unfold squarePhaseShift
        split <;> simp
      have H := ih (C.extend v) (epsilonBase_Lv n hf v) shift (generic_coefficient_stage_eps n hf v)
        (fun {x} ex fx=>by
          rw [F,max_lt_iff] at fx
          rw [E]
          exact (bv ex fx.1 fx.2).trans (generic_coefficient_range n hf v x))
        eb (F.symm ▸ max_lt fb vb)
      simpa only [E,Y,mul_add,mul_one,add_assoc] using H
    have phase := ordinal_coefficient_chart_schema hR
      (fun q=>(epsilonBase_Lv n hf q).normal)
      (fun q _=>Sd_fixed_implies_base_fixed n (epsilonBase_Lv n hf q))
      (floor:=C.floor) (Y:=Y)
      (fun eb=>(isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon eb n)))
      (fun {x} eb _ _ _=>(two_anchor_low eb).trans (le_self_add.trans le_self_add))
      seed step a (epsilon_pos ea) a ea fa le_rfl
    rw [generic_coefficient_self n hf ea] at phase
    simpa only [Y,nestedPower_step] using phase

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.PowerContext.twoAnchorCarry
