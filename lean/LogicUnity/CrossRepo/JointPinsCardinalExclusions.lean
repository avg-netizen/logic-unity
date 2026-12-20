import LogicUnity.CrossRepo.JointPinsCardinalOuter

/-!
# Excluding outer rows and order atoms from the independence obstruction

The same four-point pattern is forbidden for all the outer rows
and all comparison atoms. The measure-one set is independent of the
fixed parameters in the probe.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

namespace Traces.Width
variable {H : Set Ω} {n : ℕ} {L K : List ℕ} {x y : ℕ → Ω} {a b c d : Ω}

theorem pattern (h : H ∈ M.U) {P : Probe} (w : Shatters (family Ω P) H) :
    ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, ∃ d ∈ H, a < b ∧ b < c ∧ c < d ∧
      ∃ x y : ℕ → Ω, truth P a x y ∧ ¬ truth P b x y ∧ truth P c x y ∧ truth P d x y := by
  obtain ⟨a,u⟩ := M.U.nonempty_of_mem h
  obtain ⟨b,v,l⟩ := M.above h a
  obtain ⟨c,z,r⟩ := M.above h b
  obtain ⟨d,k,s⟩ := M.above h c
  have j : [a,b,c,d].Pairwise (· < ·) := by
    simp [l,r,s,l.trans r,r.trans s,(l.trans r).trans s]
  have t : ∀ i ∈ [a,b,c,d], i ∈ H := by simp [u,v,z,k]
  obtain ⟨_,⟨x,y,rfl⟩,e⟩ := w _ j t [true,false,true,true] rfl
  refine ⟨a,u,b,v,c,z,d,k,l,r,s,x,y,?_⟩
  simpa [Bool.eq_false_iff,bit_eq] using e

theorem outer_excluded (M : NormalMeasure Ω) (o : Outer n L K) :
    ¬ ∃ H ∈ M.U, Shatters (family Ω (.inr (n,L,K))) H := by
  rintro ⟨D,t,j⟩
  obtain ⟨B,h,u⟩ := mobile M
  have q : Shatters (family Ω (.inr (n,L,K))) (D ∩ B) :=
    fun R l m => j R l fun _ z => (m _ z).1
  obtain ⟨a,ha,b,hb,c,hc,d,hd,l,r,s,x,y,e,f,g,k⟩ := pattern (M.U.inter_mem t h) q
  exact f (four u ha.2 hb.2 hc.2 hd.2 l r s o e g k)

theorem lt_mid (l : a < b) (r : b < c) {i j : ℕ}
    (p : plug L a x i < plug L a x j) (q : plug L c x i < plug L c x j) :
    plug L b x i < plug L b x j := by
  by_cases w : i ∈ L
  · exact lt_of_le_of_lt (weak r i) (q.trans_eq (fixed (fun g =>
      p.ne ((moving w).trans (moving g).symm))))
  exact lt_of_eq_of_lt (fixed w) (p.trans_le (weak l j))

theorem order_excluded (M : NormalMeasure Ω) (L : List ℕ) (i j : ℕ) :
    (¬ ∃ H ∈ M.U, Shatters (family Ω (.inl (.lt i j,L))) H) ∧
    (¬ ∃ H ∈ M.U, Shatters (family Ω (.inl (.eq i j,L))) H) := by
  constructor
  · rintro ⟨B,h,u⟩
    obtain ⟨a,_,b,_,c,_,_,_,l,r,_,x,_,e,f,g,_⟩ := pattern h u
    exact f (lt_mid (L:=L) (x:=x) (i:=i) (j:=j) l r e g)
  rintro ⟨B,h,u⟩
  obtain ⟨a,_,b,_,c,_,_,_,l,r,_,x,_,e,f,g,_⟩ := pattern h u
  change plug L a x i = plug L a x j at e
  change plug L c x i = plug L c x j at g
  apply f
  change plug L b x i = plug L b x j
  by_cases p : i ∈ L <;> by_cases q : j ∈ L <;>
    simp only [plug,p,q,if_true,if_false] at e g ⊢
  · exact ((l.trans r).ne (e.trans g.symm)).elim
  · exact ((l.trans r).ne (e.symm.trans g)).elim
  exact e

end Traces.Width

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.pattern
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.outer_excluded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.order_excluded
