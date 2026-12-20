import LogicUnity.CrossRepo.ImageCoreCofinalLiftSingleAnswers

/-!
# Exact one-point coinduction for the image system

To prove an arbitrary postfixed family of facts at a fixed
roof, it suffices to answer singleton requests in that family.
This gives an equivalent description of the actual facts and
a reduction for missing terminal truths.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


def OneStep (d : Ω) (P : List Ω → ℕ → Prop) :=
  ∀ xs l, P xs l → Suitable (xs ++ [d]) l →
    ∀ a, ReqAt (xs ++ [d]) l [a] →
      ∃ b, Answer (BelowR Fact d) (xs ++ [d]) l [a] [b] ∧ P (extendPair xs l a b) (l+1)

variable {P : List Ω → ℕ → Prop}

theorem OneStep.all (v : OneStep d P) (h : P xs l)
    (s : Suitable (xs ++ [d]) l) (u : ReqAt (xs ++ [d]) l us) :
    ∃ ys, Answer (BelowR Fact d) (xs ++ [d]) l us ys ∧
      P (expand xs us ys l) (l+us.length) := by
  induction us generalizing l xs with
  | nil => exact (u.1 rfl).elim
  | cons a us ih =>
    obtain ⟨b,k,t⟩ := v _ _ h s _ (req_one u)
    rcases Classical.em (us = []) with rfl|ne
    · exact ⟨[b],k,t⟩
    have len : xs.length = 2*l := by simpa using s.1
    have j := s.2
    have r : Suitable (extendPair xs l a b ++ [d]) (l+1) :=
      ⟨by simp [extendPair_len len],by omega⟩
    have q := req_rest len (by omega) u ne ((answer_one_iff len).mp k).1
    obtain ⟨ys,m,w⟩ := ih t r q
    refine ⟨b :: ys,answer_cons len k m,?_⟩
    rw [extendPair_expand len] at w
    rwa [List.length_cons,show l+(us.length+1)=l+1+us.length by omega]

theorem single_coinduct (v : OneStep d P)
    (basic : ∀ xs l, P xs l → Basic (BelowR Fact d) d (xs ++ [d]) l)
    (h : P xs l) : Fact (xs ++ [d]) l := by
  let G : Set (List Ω × ℕ) := {w | ∃ ys, w.1 = ys ++ [d] ∧ P ys w.2}
  suffices t : G ≤ Φ (BelowR Fact d) d G from
    coinduct d G t (xs ++ [d],l) ⟨xs,rfl,h⟩
  rintro ⟨_,n⟩ ⟨ys,rfl,m⟩
  refine ⟨by simp,basic _ _ m,?_⟩
  intro s us e
  obtain ⟨zs,c,j⟩ := v.all m s e
  exact ⟨zs,c,_,final_eq (by simpa using s.1),j⟩

theorem fact_steps (d : Ω) : OneStep d (fun xs l => Fact (xs ++ [d]) l) := by
  intro xs l h s a e
  obtain ⟨ys,t,k⟩ := (fact_unfold (c:=d) (by simp) h).2 s _ e
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp t.1
  rw [final_eq (by simpa using s.1)] at k
  exact ⟨b,t,k⟩

theorem fact_iff_single :
    Fact (xs ++ [d]) l ↔ ∃ P, P xs l ∧ OneStep d P ∧
      ∀ ys n, P ys n → Basic (BelowR Fact d) d (ys ++ [d]) n := by
  refine ⟨fun h => ⟨_,h,fact_steps d,fun _ _ k => (fact_unfold (c:=d) (by simp) k).1⟩,?_⟩
  rintro ⟨P,h,v,k⟩
  exact single_coinduct v k h

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.OneStep.all
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.single_coinduct
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.fact_steps
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.fact_iff_single
