import LogicUnity.CrossRepo.DotWilkenBridgePacketFanMinimum

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteGuardReflection
open Ordinal OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnCarlsonIncompressible (IsIsoOn)
open RnKappaRecursion
open DotWilkenBridgePacketDescent DotWilkenBridgePacketFanMinimum
open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection)

noncomputable section
set_option maxHeartbeats 2100000

def FiniteGuard (R : Rows) (G : O→O→Prop) : Prop :=
  ∀ r d, G r d → ∃ S : Finset O, r∈S ∧ d∈S ∧
    (∀ p∈S,r≤p ∧ p≤d) ∧ ∀ f, IsIsoOn R S f → G (f r) (f d)

/-- Reflect an outer finite chart and its independently supported
inner demand together, retaining every sign on their joint support. -/
theorem reflect_finite_guard_before_host {R : Rows} (hR : presents (·≤2) false R)
    {D : O→O→Prop} (D0 : FiniteRootedDemand R D)
    {a r x e d : O} (aA : a<A) (K : kappaVal R a=a)
    (ra : a≤r) (da : d<lhVal a) {G : O→O→Prop}
    (G0 : FiniteGuard R G) (P : Packet R r x e d) (H : G r d) (W : D x e) :
    ∃ b<a, ∃ r x e, Packet R r x e b ∧ G r b ∧ D x e := by
  obtain ⟨U0,r0,d0,B0,C0⟩ := G0 r d H
  obtain ⟨T,xT,eT,TB,TC⟩ := D0.2 x e W
  let U := T∪U0
  have Tsub : T⊆U := Finset.subset_union_left
  have Usub : U0⊆U := Finset.subset_union_right
  have rU : r∈U := Usub r0
  have dU : d∈U := Usub d0
  have xU := Tsub xT
  have eU := Tsub eT
  have B (p : O) (hp : p∈U) : p<lhVal a := by
    rcases Finset.mem_union.1 hp with pT|p0
    · exact (TB p pT).2.trans_lt (P.2.2.1.trans_lt da)
    · exact (B0 p p0).2.trans_lt da
  have A1 : R 1 a (lhVal a) := by
    have J : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
    simpa only [K] using J
  have ag := RnWilken313.agree hR
  rw [ag.1] at A1
  obtain ⟨f,F,_,S⟩ := ((R1_iff_finiteReflection a (lhVal a)).1 A1).2 U B
  have ORD (p : O) (pU : p∈U) (q : O) (qU : q∈U) : f p<f q ↔ p<q := S.2.1 p pU q qU
  have R1 (p : O) (pU : p∈U) (q : O) (qU : q∈U) : R 1 (f p) (f q) ↔ R 1 p q := by
    rw [ag.1]; exact S.2.2.1 p pU q qU
  have R2 (p : O) (pU : p∈U) (q : O) (qU : q∈U) : R 2 (f p) (f q) ↔ R 2 p q := by
    rw [ag.2]; exact S.2.2.2 p pU q qU
  have wl (p : O) (pU : p∈U) (q : O) (qU : q∈U) (H : p≤q) : f p≤f q := by
    rcases H.lt_or_eq with J|rfl
    · exact ((ORD p pU q qU).2 J).le
    · exact le_rfl
  obtain ⟨RX,XE,ED,RD,XE1,RX2⟩ := P
  have P' : Packet R (f r) (f x) (f e) (f d) :=
    ⟨(ORD _ rU _ xU).2 RX,wl _ xU _ eU XE,wl _ eU _ dU ED,
      (R2 _ rU _ dU).2 RD,(R1 _ xU _ eU).2 XE1,fun J=> RX2 ((R2 _ rU _ xU).1 J)⟩
  have H' : G (f r) (f d) := C0 f
    ⟨fun p p0 q q0=>(ORD p (Usub p0) q (Usub q0)).2,
      fun p p0 q q0=>(R1 p (Usub p0) q (Usub q0)).symm,
      fun p p0 q q0=>(R2 p (Usub p0) q (Usub q0)).symm⟩
  have W' : D (f x) (f e) :=
    TC f ⟨fun p pT q qT=>(ORD p (Tsub pT) q (Tsub qT)).2,
      fun p pT q qT=>(R1 p (Tsub pT) q (Tsub qT)).symm,
      fun p pT q qT=>(R2 p (Tsub pT) q (Tsub qT)).symm⟩
  exact ⟨f d,F d dU,f r,f x,f e,P',H',W'⟩

#print axioms reflect_finite_guard_before_host
end
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteGuardReflection
