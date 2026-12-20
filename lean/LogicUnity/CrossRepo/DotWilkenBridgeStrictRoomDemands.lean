import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomCore
import LogicUnity.CrossRepo.DotWilkenBridgeAnchoredRoomReverse

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomDemands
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

def RestartDemands (R : Rows) (Y Z : Finset O) (t : O) : Prop :=
  ∃ x y z s d, BeyondCyclePat R x y z s d ∧ d≤t ∧ R 1 x t ∧
    ∃ f : O→O, SeedMap R Y f ∧ (∀ p∈Y,d<f p ∧ f p≤t) ∧
      ∃ g : O→O, SeedMap R Z g ∧ ∀ p∈Z,x<g p ∧ g p≤t

theorem reflect_restart_demands {R : Rows}
    (hR : presents (·≤2) false R) {Y Z : Finset O} {a t L : O}
    (H : R 1 a L) (T : t<L) (J : RestartDemands R Y Z t) :
    ∃ e<a, RestartDemands R Y Z e := by
  obtain ⟨x,u,v,s,d,F,st,xt,f,G,Q,f₀,G₀,Q₀⟩ := J
  classical
  let S := insert x (insert u (insert v (insert s (insert d (insert t (Y.image f ∪ Z.image f₀))))))
  have xS : x∈S := by simp [S]
  have uS : u∈S := by simp [S]
  have vS : v∈S := by simp [S]
  have sS : s∈S := by simp [S]
  have dS : d∈S := by simp [S]
  have tS : t∈S := by simp [S]
  have fS (p) (P : p∈Y) : f p∈S := by
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨p,P,rfl⟩))))))
  have fS₀ (p) (P : p∈Z) : f₀ p∈S := by
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨p,P,rfl⟩))))))
  have SL (p) (P : p∈S) : p<L := by
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at P
    have dL := st.trans_lt T
    have sL := F.2.2.2.1.trans dL
    have vL := F.2.2.1.trans sL
    have uL := F.2.1.trans vL
    rcases P with rfl|rfl|rfl|rfl|rfl|rfl|(⟨p,P,rfl⟩|⟨p,P,rfl⟩)
    · exact F.1.trans uL
    · exact uL
    · exact vL
    · exact sL
    · exact dL
    · exact T
    · exact (Q p P).2.trans_lt T
    · exact (Q₀ p P).2.trans_lt T
  obtain ⟨g,C,Ga,_⟩ := covering_lt_of_rowOne hR H SL
  have mono {p q : O} (P : p∈S) (Q : q∈S) (L : p≤q) : g p≤g q := by
    rcases L.lt_or_eq with R|rfl
    · exact (C.1 p P q Q R).le
    · exact le_rfl
  refine ⟨g t,Ga _ tS,g x,g u,g v,g s,g d,⟨C.1 _ xS _ uS F.1,C.1 _ uS _ vS F.2.1,
    C.1 _ vS _ sS F.2.2.1,C.1 _ sS _ dS F.2.2.2.1,C.2.2 _ xS _ uS F.2.2.2.2.1,
    C.2.2 _ xS _ vS F.2.2.2.2.2.1,C.2.2 _ xS _ dS F.2.2.2.2.2.2.1,
    C.2.1 _ uS _ sS F.2.2.2.2.2.2.2⟩,
    mono dS tS st,C.2.1 _ xS _ tS xt,g ∘ f,⟨?_,?_,?_⟩,?_,g ∘ f₀,⟨?_,?_,?_⟩,?_⟩
  · intro p P q Q L
    exact C.1 _ (fS p P) _ (fS q Q) (G.1 p P q Q L)
  · intro p P q Q L U
    exact C.2.1 _ (fS p P) _ (fS q Q) (G.2.1 p P q Q L U)
  · intro p P q Q L U
    exact C.2.2 _ (fS p P) _ (fS q Q) (G.2.2 p P q Q L U)
  · intro p P
    exact ⟨C.1 _ dS _ (fS p P) (Q p P).1,mono (fS p P) tS (Q p P).2⟩


  · intro p P q Q L
    exact C.1 _ (fS₀ p P) _ (fS₀ q Q) (G₀.1 p P q Q L)
  · intro p P q Q L U
    exact C.2.1 _ (fS₀ p P) _ (fS₀ q Q) (G₀.2.1 p P q Q L U)
  · intro p P q Q L U
    exact C.2.2 _ (fS₀ p P) _ (fS₀ q Q) (G₀.2.2 p P q Q L U)
  · intro p P
    exact ⟨C.1 _ xS _ (fS₀ p P) (Q₀ p P).1,mono (fS₀ p P) tS (Q₀ p P).2⟩

theorem shift_positive_seed_at_grid {R : Rows} (hR : presents (·≤2) false R)
    {a w : O} (AA : a<A) (E : IsEps a) (K : kappaVal R a=a) (D : a∣w)
    {Y : Finset O} (B : ∀ p∈Y,0<p ∧ p<a) :
    SeedMap R Y (w+·) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨j,J⟩ := D
  have W : w=kappaVal R a*j := K.symm ▸ J
  refine ⟨fun p _ q _ L=>(add_lt_add_iff_left w).2 L,?_,?_⟩
  · intro p P q Q L R1
    rw [W]
    exact (smallInterval_recurrence hR a1 AA ai j p q (B p P).1 L.le
      ((B q Q).2.le.trans_eq K.symm)).1.2 R1
  · intro p P q Q L R2
    rw [W]
    exact (smallInterval_recurrence hR a1 AA ai j p q (B p P).1 L.le
      ((B q Q).2.le.trans_eq K.symm)).2.2 R2

theorem strict_room_realizes_restart_demands {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (AA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (S : a^ω<muVal R a) (H : RestartRoom R a r)
    (Y Z : Finset O) (YB : ∀ p∈Y,0<p ∧ p≤r) (ZB : ∀ p∈Z,0<p ∧ p<a) :
    RestartDemands R Y Z (restartCrest R a+r) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let q := restartIndex a
  let v := nuVal R a q
  let d := restartCrest R a
  obtain ⟨Q,P,_⟩ := native_actual_grid_pentagon hR AA E
    ((DotWilkenBridgeNativeCycleLimitRoom.idx_power E).trans_lt S)
  rw [K] at P
  have P' : RestartPentagon R v d := P
  have B := restart_room_in_bar hR AA E K Q H (le_rfl : restartOffset a r≤restartOffset a r)
  have Reach : R 1 v (d+r) := by
    simpa only [v,q,d,restartCrest,restartIndex,restartOffset,add_assoc] using (bar_rowone hR a1 AA ai Q B)
  have V : a∣v := K ▸ (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have D : a∣d := dvd_add V (dvd_mul_right _ _)
  obtain ⟨y,z,s,PF,RR⟩ := P'
  refine ⟨v,y,z,s,d,PF,le_self_add,Reach, (d+·),
    shift_positive_seed_at_grid hR AA E K D (fun p P=>⟨(YB p P).1,(YB p P).2.trans_lt H.1⟩),?_,
    (v+·),shift_positive_seed_at_grid hR AA E K V ZB,?_⟩
  · intro p P
    exact ⟨lt_add_of_pos_right _ (YB p P).1,(add_le_add_iff_left _).2 (YB p P).2⟩
  · intro p P
    refine ⟨lt_add_of_pos_right _ (ZB p P).1,?_⟩
    change v+p≤v+a*(a*ω+2)+r
    have W : (1:O)≤a*ω+2 := one_le_iff_pos.2 (lt_add_of_pos_right _ zero_lt_two).bot_lt
    exact ((add_le_add_iff_left _).2 ((ZB p P).2.le.trans
      ((mul_one a).symm.trans_le (mul_le_mul_right W a)))).trans le_self_add

#print axioms reflect_restart_demands
#print axioms strict_room_realizes_restart_demands
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomDemands
