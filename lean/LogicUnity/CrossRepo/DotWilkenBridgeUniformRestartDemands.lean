import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartFan
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomCore
import LogicUnity.CrossRepo.DotWilkenBridgeAnchoredRoomReverse

namespace LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartDemands
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeWideRestartSeed
open DotWilkenBridgeSeededTailNormalize
open RnCarlsonIncompressible (covering_lt_of_rowOne)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2100000
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeStrictRoomDemands
open RnKappaIndex (laws)

def PhaseDemands (R : Rows) (n : ℕ) (Y Z : Finset O) (t : O) : Prop :=
  ∃ x y z s d, GridFan R x y z s n d ∧ d≤t ∧ R 1 x t ∧
    ∃ f : O→O, SeedMap R Y f ∧ (∀ p∈Y,d<f p ∧ f p≤t) ∧
      ∃ g : O→O, SeedMap R Z g ∧ ∀ p∈Z,x<g p ∧ g p≤t

theorem reflect_phase_demands {R : Rows}
    (hR : presents (·≤2) false R) {Y Z : Finset O} {a t L : O} {n : ℕ}
    (H : R 1 a L) (T : t<L) (J : PhaseDemands R n Y Z t) :
    ∃ e<a, PhaseDemands R n Y Z e := by
  obtain ⟨x,y,z,s,d,F,DT,XT,f,G,Q,f₀,G₀,Q₀⟩ := J
  obtain ⟨D,DX,_,_,_,DD,Bounds,Map⟩ := F.support
  classical
  let S := insert t ((D ∪ Y.image f) ∪ Z.image f₀)
  have incl (p : O) (P : p∈D) : p∈S :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ P))
  have tS : t∈S := Finset.mem_insert_self _ _
  have fS (p) (P : p∈Y) : f p∈S := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ P)))
  have fS₀ (p) (P : p∈Z) : f₀ p∈S :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ P))
  have SL (p) (P : p∈S) : p<L := by
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at P
    rcases P with rfl|(P|⟨p,P,rfl⟩)|⟨p,P,rfl⟩
    · exact T
    · exact ((Bounds _ P).2.trans DT).trans_lt T
    · exact (Q p P).2.trans_lt T
    · exact (Q₀ p P).2.trans_lt T
  obtain ⟨g,C,Ga,_⟩ := covering_lt_of_rowOne hR H SL
  have mono {p q : O} (P : p∈S) (Q : q∈S) (L : p≤q) : g p≤g q := by
    rcases L.lt_or_eq with V|rfl
    · exact (C.1 p P q Q V).le
    · exact le_rfl
  have M : GridFan R (g x) (g y) (g z) (g s) n (g d) := Map g
    (fun p P q Q=>C.1 p (incl p P) q (incl q Q))
    (fun p P q Q _=>C.2.1 p (incl p P) q (incl q Q))
    (fun p P q Q _=>C.2.2 p (incl p P) q (incl q Q))
  have rt : R 1 (g x) (g t) := C.2.1 x (incl x DX) t tS XT
  refine ⟨g t,Ga _ tS,g x,g y,g z,g s,g d,M,mono (incl d DD) tS DT,rt,
    g ∘ f,⟨?_,?_,?_⟩,?_,g ∘ f₀,⟨?_,?_,?_⟩,?_⟩
  · intro p P q Q L
    exact C.1 _ (fS p P) _ (fS q Q) (G.1 p P q Q L)
  · intro p P q Q L U
    exact C.2.1 _ (fS p P) _ (fS q Q) (G.2.1 p P q Q L U)
  · intro p P q Q L U
    exact C.2.2 _ (fS p P) _ (fS q Q) (G.2.2 p P q Q L U)
  · intro p P
    exact ⟨C.1 _ (incl d DD) _ (fS p P) (Q p P).1,mono (fS p P) tS (Q p P).2⟩
  · intro p P q Q L
    exact C.1 _ (fS₀ p P) _ (fS₀ q Q) (G₀.1 p P q Q L)
  · intro p P q Q L U
    exact C.2.1 _ (fS₀ p P) _ (fS₀ q Q) (G₀.2.1 p P q Q L U)
  · intro p P q Q L U
    exact C.2.2 _ (fS₀ p P) _ (fS₀ q Q) (G₀.2.2 p P q Q L U)
  · intro p P
    exact ⟨C.1 _ (incl x DX) _ (fS₀ p P) (Q₀ p P).1,mono (fS₀ p P) tS (Q₀ p P).2⟩

theorem phase_room_realizes_demands {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} {n : ℕ} (AA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (Q : phaseIndex a n≤muVal R a) (H : PhaseRoom R a n r)
    (Y Z : Finset O) (YB : ∀ p∈Y,0<p ∧ p≤r) (ZB : ∀ p∈Z,0<p ∧ p<a) :
    PhaseDemands R n Y Z (phaseCrest R a n+r) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let q := phaseIndex a n
  let v := nuVal R a q
  let d := phaseCrest R a n
  have C := actual_phase_fan hR AA E Q
  rw [K] at C
  obtain ⟨y,z,s,F⟩ := C
  have B := phase_room_in_bar hR AA E K Q H (le_rfl : phaseOffset a n r≤phaseOffset a n r)
  have Reach : R 1 v (d+r) := by
    simpa only [v,q,d,phaseCrest,phaseOffset,add_assoc] using (bar_rowone hR a1 AA ai Q B)
  have V : a∣v := K ▸ (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have D : a∣d := dvd_add V (dvd_mul_right _ _)
  refine ⟨v,y,z,s,d,F,le_self_add,Reach,(d+·),
    shift_positive_seed_at_grid hR AA E K D (fun p P=>⟨(YB p P).1,(YB p P).2.trans_lt H.1⟩),?_,
    (v+·),shift_positive_seed_at_grid hR AA E K V ZB,?_⟩
  · intro p P
    exact ⟨lt_add_of_pos_right _ (YB p P).1,(add_le_add_iff_left _).2 (YB p P).2⟩
  · intro p P
    refine ⟨lt_add_of_pos_right _ (ZB p P).1,?_⟩
    change v+p≤v+a*(phaseExp a n+1)+r
    have W : (1:O)≤phaseExp a n+1 := one_le_iff_pos.2 (lt_add_one _).bot_lt
    exact ((add_le_add_iff_left _).2 ((ZB p P).2.le.trans
      ((mul_one a).symm.trans_le (mul_le_mul_right W a)))).trans le_self_add

#print axioms reflect_phase_demands
#print axioms phase_room_realizes_demands
end
end LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartDemands
