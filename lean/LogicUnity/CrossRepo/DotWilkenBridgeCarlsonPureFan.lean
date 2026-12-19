import LogicUnity.CrossRepo.DotWilkenBridgeExactPureFan

namespace LogicUnity.CrossRepo.DotWilkenBridgeCarlsonPureFan
open Ordinal OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open RnKappaIndex (laws)
open RnKappaRecursion
open RnTernaryVeblen (P)
open DotWilkenBridgeNativeGridFanWitness DotWilkenBridgePairedCofinality
open DotWilkenBridgeExactPureFan
noncomputable section

private theorem list_to_P {R : Rows} (v : O) :
    ∀ j (l : List O), l.length=j+1 → l.Pairwise (fun x y=>x<y ∧ R 1 x y) →
      (∀ x∈l,v<x ∧ R 2 v x) → ∃ d∈l,P R j v d := by
  intro j
  induction j with
  | zero =>
    intro l len pw Q
    cases l with
    | nil => simp at len
    | cons d r =>
      exact ⟨d,by simp,Q d (by simp)⟩
  | succ j IH =>
    intro l len pw Q
    rcases List.eq_nil_or_concat l with rfl|⟨l,d,rfl⟩
    · simp at len
    · have C : List.concat l d=l++[d] := List.concat_eq_append ..
      rw [C] at len pw Q ⊢
      have J : l.length=j+1 := by simp only [List.length_append,List.length_singleton] at len; omega
      obtain ⟨b,B,T⟩ := IH l J (List.pairwise_append.1 pw).1
        (fun x X=>Q x (List.mem_append_left _ X))
      have J' := (List.pairwise_append.1 pw).2.2 b B d (by simp)
      have dL : d∈l++[d] := by simp
      exact ⟨d,dL,⟨⟨b,T,J'⟩,(Q d dL).2⟩⟩

private theorem P_to_list {R : Rows} (hR : presents (·≤2) false R) :
    ∀ j {v d : O}, P R j v d →
      ∃ l : List O,l.length=j+1 ∧ l.Pairwise (fun x y=>x<y ∧ R 1 x y) ∧
        ∀ x∈l,v<x ∧ x≤d ∧ R 2 v x ∧ R 1 x d := by
  intro j
  induction j with
  | zero =>
    intro v d H
    exact ⟨[d],rfl,by simp,fun x X=>by
      have J : x=d := by simpa using X
      subst x
      exact ⟨H.1,le_rfl,H.2,(laws hR).refl d⟩⟩
  | succ j IH =>
    intro v d H
    obtain ⟨⟨b,B,bd,Rb⟩,Rvd⟩ := H
    obtain ⟨l,L,F,G⟩ := IH (v:=v) (d:=b) B
    refine ⟨l++[d],by simp [L],List.pairwise_append.2 ⟨F,by simp,?_⟩,?_⟩
    · intro x X y Y
      have D : y=d := by simpa using Y
      subst y
      obtain ⟨V,Xb,X2,X1⟩ := G x X
      exact ⟨Xb.trans_lt bd,(laws hR).trans X1 Rb⟩
    · intro x X
      rcases List.mem_append.1 X with X|X
      · obtain ⟨V,Xb,X2,X1⟩ := G x X
        exact ⟨V,Xb.trans bd.le,X2,(laws hR).trans X1 Rb⟩
      · have D : x=d := by simpa using X
        subst x
        exact ⟨(P.lt B).trans bd,le_rfl,Rvd,(laws hR).refl d⟩

theorem pure_fan_under_iff_Carlson_P {R : Rows} (hR : presents (·≤2) false R)
    (j : Nat) (u : O) : PureFanUnder R (j+1) u ↔ ∃ v d : O,d≤u ∧ P R j v d := by
  constructor
  · rintro ⟨v,l,L,F,G⟩
    obtain ⟨d,D,T⟩ := list_to_P v j l L F (fun x X=>⟨(G x X).1,(G x X).2.2⟩)
    exact ⟨v,d,(G d D).2.1,T⟩
  · rintro ⟨v,d,D,T⟩
    obtain ⟨l,L,F,G⟩ := P_to_list hR j T
    exact ⟨v,l,L,F,fun x X=>⟨(G x X).1,(G x X).2.1.trans D,(G x X).2.2.1⟩⟩

theorem Carlson_P_exact_least_top {R : Rows} (hR : presents (·≤2) false R) (n : Nat) :
    IsLeast {d : O | ∃ v,P R (n+1) v d} (lhVal (nBase R n)) := by
  let w := lhVal (nBase R n)
  have H (u : O) : (∃ v d : O,d≤u ∧ P R (n+1) v d) ↔ w≤u :=
    (pure_fan_under_iff_Carlson_P hR (n+1) u).symm.trans (native_minimum_pure_fan_top_exact hR n u)
  obtain ⟨v,d,D,Pd⟩ := (H w).2 le_rfl
  have J := (H d).1 ⟨v,d,le_rfl,Pd⟩
  have E : d=lhVal (nBase R n) := D.antisymm J
  exact ⟨⟨v,E ▸ Pd⟩,fun x ⟨v,Px⟩=>(H x).1 ⟨v,x,le_rfl,Px⟩⟩

#print axioms pure_fan_under_iff_Carlson_P
#print axioms Carlson_P_exact_least_top
end
end LogicUnity.CrossRepo.DotWilkenBridgeCarlsonPureFan

