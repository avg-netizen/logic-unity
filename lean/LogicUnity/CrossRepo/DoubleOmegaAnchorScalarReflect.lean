import LogicUnity.CrossRepo.DoubleOmegaAnchorScalarSyntax

/-! Infinite proper coefficients absorb the two sentinels on
their left. The finite copy still protects those sentinels and
the leading anchor separately. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}
set_option maxHeartbeats 3500000

structure ProtectedPreAnchorTail (R : Rows) (N D : ℕ) (floor : O) (V : O→O) : Prop where
  small : ∀ {a r : O}, (ω:O)^a=a → floor<a → r<a → V a+r<doubleOmegaAnchor a
  term : ∃ T : O→BandTerm, ∀ {a r : O}, (ω:O)^a=a → floor<a → r<a →
    (T r).Valid a ∧ (T r).val a=V a+r
  trace : ∀ {a : O}, (ω:O)^a=a → floor<a →
    ∃ Q : Finset O, V a∈Q ∧ (∀ x∈Q,x≤doubleOmegaAnchor a) ∧
      ∀ f : O→O, AddCopy R 1 Q f → (∀ x∈Q,x<a→f x=x) → (ω:O)^(f a)=f a → floor<f a →
        (∀ i≤D,nestedPower (f a) i≤f (nestedPower a i)) →
        (∀ i≤N,higherOmegaPower (f a) i≤f (higherOmegaPower a i)) →
        omegaMultiplePower (f a) 2≤f (omegaMultiplePower a 2) → V (f a)≤f (V a)

private theorem higher_le_anchor {a : O} (ea : (ω:O)^a=a) (N : ℕ) :
    higherOmegaPower a N≤doubleOmegaAnchor a := by
  apply (show higherOmegaPower a N≤higherOmegaPowerEnd a N by
    unfold higherOmegaPowerEnd; split <;> exact le_self_add).trans
  exact higher_omega_end_le_double_anchor ea N

theorem ProtectedHigherOmegaTail.toPreAnchor {N D : ℕ} {floor : O} {V : O→O}
    (P : ProtectedHigherOmegaTail R N D floor V) : ProtectedPreAnchorTail R N D floor V := by
  refine ⟨fun e fl rt=>(P.small e fl rt).trans_le (higher_le_anchor e N),P.term,?_⟩
  intro a ea fa
  obtain ⟨Q,m,b,Z⟩ := P.trace ea fa
  exact ⟨Q,m,fun x hx=>(b x hx).le.trans (higher_le_anchor ea N),
    fun f C fix e fl nested higher _=>Z f C fix e fl (fun i hi=>nested i hi.le) (fun i hi=>higher i hi.le)⟩

theorem ProtectedPreAnchorTail.fixed_atom (R : Rows) (b : O) :
    ProtectedPreAnchorTail R 0 0 b (fun _=>b) := by
  have small {a r : O} (ea : (ω:O)^a=a) (ba : b<a) (ra : r<a) : b+r<a :=
    (ea ▸ isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) a) ba ra
  refine ⟨fun ea ba ra=>(small ea ba ra).trans
    (epsilon_lt_multipleSuccessorPower ea (by decide) 1),⟨fun r=>.old (b+r),fun ea ba ra=>⟨small ea ba ra,rfl⟩⟩,?_⟩
  intro a ea ba
  refine ⟨{b},by simp,?_,?_⟩
  · intro x h
    obtain rfl : x=b := Finset.mem_singleton.mp h
    exact (ba.trans (epsilon_lt_multipleSuccessorPower ea (by decide) 1)).le
  · intro f _ fix _ _ _ _ _
    exact (fix b (Finset.mem_singleton_self _) ba).ge

private theorem doubleOmegaScalar_absorbs_two {c a : O} (cw : ω≤c) :
    doubleOmegaCopies 2 a+doubleOmegaScalar c a=doubleOmegaScalar c a := by
  rw [doubleOmegaCopies,doubleOmegaScalar,←mul_add,Nat.cast_two,
    show (2:O)=1+1 by norm_num,add_assoc,one_add_of_omega0_le cw,one_add_of_omega0_le cw]

theorem double_omega_scalar_short_succ (hR : presents (·≤1) true R) {N D : ℕ} {floor : O} {V : O→O}
    (tail : ProtectedPreAnchorTail R N D floor V) {c a r : O} (cw : ω≤c)
    (room : ∀ {x : O}, (ω:O)^x=x → max c floor<x → scaleTail c≤V x)
    (ea : (ω:O)^a=a) (ca : max c floor<a) (ra : r<a) :
    R 1 a (doubleOmegaScalar c a+V a+(r+1)) ↔
      ∀ p<a, ∃ e, p<e ∧ e<a ∧ max c floor<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (doubleOmegaScalar c e+V e+r) := by
  classical
  have cp : 0<c := omega0_pos.trans_le cw
  constructor
  · intro H
    let G (x : O) := doubleOmegaScalar c x+V x
    obtain ⟨S,ms,cs,fs⟩ := finite_doubleOmegaScalar_trace hR ea cp ((le_max_left _ _).trans_lt ca)
    obtain ⟨T,mt,ct,ft⟩ := tail.trace ea ((le_max_right _ _).trans_lt ca)
    let Q := insert (G a) (S∪T)
    have mS : S⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have mT : T⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    have E (x : O) : doubleOmegaCopies 2 x+G x=doubleOmegaScalar c x+V x := by
      change doubleOmegaCopies 2 x+(doubleOmegaScalar c x+V x)=doubleOmegaScalar c x+V x
      rw [←add_assoc,doubleOmegaScalar_absorbs_two cw]
    have QB : ∀ x∈Q,x≤doubleOmegaCopies 2 a+G a+r := by
      rw [E]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact le_self_add
      rcases Finset.mem_union.mp hx with hS|hT
      · exact (cs x hS).trans ((add_le_add_right (room ea ca) _).trans le_self_add)
      · have A : doubleOmegaAnchor a≤doubleOmegaScalar c a := by
          simpa only [doubleOmegaScalar,mul_one] using mul_le_mul_right (one_lt_omega0.le.trans cw) (doubleOmegaAnchor a)
        exact (ct x hT).trans (A.trans (le_self_add.trans le_self_add))
    have lift (f : O→O) (C : AddCopy R 1 Q f) (fix : ∀ x∈Q,x<a→f x=x)
        (ef : (ω:O)^(f a)=f a) (cf : max c floor<f a)
        (nested : ∀ i≤D,nestedPower (f a) i≤f (nestedPower a i))
        (higher : ∀ i≤N,higherOmegaPower (f a) i≤f (higherOmegaPower a i))
        (double : omegaMultiplePower (f a) 2≤f (omegaMultiplePower a 2))
        (head : doubleOmegaAnchor (f a)≤f (doubleOmegaAnchor a)) : G (f a)≤f (G a) := by
      have first := fs f (C.restrict mS) (fun x h=>fix x (mS h)) ef ((le_max_left _ _).trans_lt cf) head
      have last := ft f (C.restrict mT) (fun x h=>fix x (mT h)) ef ((le_max_right _ _).trans_lt cf)
        nested higher double
      exact (add_le_add first last).trans_eq
        (C.add _ (mS ms) _ (mT mt) _ (Finset.mem_insert_self _ _) rfl)
    simpa only [E] using protected_anchor_head_trace hR (by decide : 2≤(2:ℕ)) D N
      ea ca ra Q QB lift (by rwa [E])
  · intro cof
    obtain ⟨T,new,V⟩ := doubleOmegaScalar_term floor (fun x s=>V x+s) tail.small tail.term c cp
    obtain ⟨VK,E⟩ := V ea ((le_max_left _ _).trans_lt ca) ((le_max_right _ _).trans_lt ca) ra
    have J := rowOne_succ_of_cofinal_bandTerms hR ea VK (new r) (by
      intro p pa
      obtain ⟨d,pd,da,fl,rd,de,reach⟩ := cof p pa
      obtain ⟨v,e⟩ := V de ((le_max_left _ _).trans_lt fl) ((le_max_right _ _).trans_lt fl) rd
      exact ⟨d,da,pd,de,v,(by rw [e,←add_assoc]; exact reach)⟩)
    rw [E,Order.succ_eq_add_one,add_assoc] at J
    simpa only [add_assoc] using J

theorem double_omega_scalar_buffered_step (hR : presents (·≤1) true R)
    {c a r : O} (cw : ω≤c) (ea : (ω:O)^a=a) (ca : c<a) (ra : r<a) :
    R 1 a (doubleOmegaScalar c a+scaleTail c+(r+1)) ↔
      ∀ p<a, ∃ d, p<d ∧ d<a ∧ c<d ∧ r<d ∧ (ω:O)^d=d ∧
        R 1 d (doubleOmegaScalar c d+scaleTail c+r) := by
  have E : max c (scaleTail c)=c := max_eq_left (scaleTail_le c)
  have H := double_omega_scalar_short_succ hR (ProtectedPreAnchorTail.fixed_atom R (scaleTail c))
    cw (fun _ _=>le_rfl) ea (E.symm ▸ ca) ra
  simpa only [E] using H

theorem double_omega_scalar_plus_source (hR : presents (·≤1) true R)
    {c : O} (cw : ω≤c) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B₀ : ∀ {a : O}, (ω:O)^a=a → c<a → (R 1 a (doubleOmegaScalar c a) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : c<a) :
    R 1 a (doubleOmegaScalar c a+a) ↔ a∈Set.range (deriv f) := by
  have M : CofinalEndpoint R (fun x=>doubleOmegaScalar c x+scaleTail c) f c := by
    refine ⟨hf.normal,fe,?_,?_,?_⟩
    · intro x ex _
      have A := epsilon_lt_multipleSuccessorPower ex (by decide : 0<(2:ℕ)) 1
      change x<doubleOmegaAnchor x at A
      have B : doubleOmegaAnchor x≤doubleOmegaScalar c x := by
        simpa only [doubleOmegaScalar,mul_one] using mul_le_mul_right (one_lt_omega0.le.trans cw) (doubleOmegaAnchor x)
      exact A.le.trans (B.trans le_self_add)
    · intro x ex xc
      exact (doubleOmegaScalar_buffer_iff hR ex (one_lt_omega0.trans_le cw) xc).trans (B₀ ex xc)
    · intro x r ex xc xr
      exact double_omega_scalar_buffered_step hR cw ex xc xr
  have F := M.whole_source hR ea ca
  have Z : scaleTail c+a=a := ea ▸ add_omega0_opow (by
    rw [ea]
    exact (scaleTail_le c).trans_lt ca)
  exact (by simpa only [add_assoc,Z] using F :
    R 1 a (doubleOmegaScalar c a+a) ↔ f a=a).trans (mem_range_deriv hf.normal).symm

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.double_omega_scalar_buffered_step

#print axioms LogicUnity.CrossRepo.double_omega_scalar_plus_source
