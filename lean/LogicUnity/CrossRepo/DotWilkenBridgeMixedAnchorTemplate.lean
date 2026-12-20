import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomReduction
import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakPhaseAnchor

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedAnchorTemplate
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenBridgeStackedRoofSyntax (RoofPredicate Transports)
open RnDepthTwo (Ex)
open Proofs.N27 Proofs.N61
open RnCarlsonIncompressible RnCarlsonRecurrence RnCarlsonRow2Recurrence
open private conjList conjList_scope conjList_eval from LogicUnity.CrossRepo.RnBeyondCoreFirstPair
noncomputable section
set_option maxHeartbeats 6000000

/-- A finite displayed chart, allowing repeated samples, with the last two
slots reserved for the upper endpoint and the root. Only positive row
facts are required; all ordinal comparisons are retained. -/
structure Recipe where
  n : ℕ
  pt : ℕ→O
  lower : ∀ i<n+2,pt (n+1)≤pt i
  upper : ∀ i<n+2,pt i≤pt n

def Recipe.Keeps (P : Recipe) (S R : Rows) (f : ℕ→O) : Prop :=
  ∀ i<P.n+2,∀ j<P.n+2,
    (P.pt i≤P.pt j → f i≤f j) ∧ (P.pt i<P.pt j → f i<f j) ∧
      (P.pt i≤P.pt j → S 1 (P.pt i) (P.pt j) → R 1 (f i) (f j)) ∧
      (P.pt i≤P.pt j → S 2 (P.pt i) (P.pt j) → R 2 (f i) (f j))

def Recipe.roof (P : Recipe) (S : Rows) : RoofPredicate :=
  fun R x e=>∃ f : ℕ→O,f (P.n+1)=x ∧ f P.n=e ∧ P.Keeps S R f

theorem recipe_moves (P : Recipe) (S : Rows) : Transports (P.roof S) := by
  intro R x e F G Strict Rows
  obtain ⟨f,Hx,He,C⟩ := G
  have L (i) (I : i<P.n+2) : x≤f i := Hx ▸ (C (P.n+1) (by omega) i I).1 (P.lower i I)
  have U (i) (I : i<P.n+2) : f i≤e := He ▸ (C i I P.n (by omega)).1 (P.upper i I)
  refine ⟨F∘f,congrArg F Hx,congrArg F He,?_⟩
  intro i I j J
  have M (Q : f i≤f j) : F (f i)≤F (f j) := by
    rcases Q.lt_or_eq with C|C
    · exact (Strict _ _ (L i I) C (U j J)).le
    · exact (congrArg F C).le
  exact ⟨fun Q=>M ((C i I j J).1 Q),
    fun Q=>Strict _ _ (L i I) ((C i I j J).2.1 Q) (U j J),
    fun Q J0=>(Rows _ _ (L i I) ((C i I j J).1 Q) (U j J)).1 ((C i I j J).2.2.1 Q J0),
    fun Q J0=>(Rows _ _ (L i I) ((C i I j J).1 Q) (U j J)).2 ((C i I j J).2.2.2 Q J0)⟩

private def pairAtoms (S : Rows) (p : ℕ→O) (i j : ℕ) : List Matrix :=
  [(if p i≤p j then .le i j else .neg (.le i j))] ++
    (if p i≤p j ∧ S 1 (p i) (p j) then [.row 1 i j] else []) ++
    (if p i≤p j ∧ S 2 (p i) (p j) then [.row 2 i j] else [])

private def recipeAtoms (P : Recipe) (S : Rows) : List Matrix :=
  let I := List.range (P.n+2)
  I.flatMap (fun i=>I.flatMap (pairAtoms S P.pt i))

private theorem atom_eval_pair {S R : Rows} {p f : ℕ→O} {i j : ℕ} :
    (∀ h∈pairAtoms S p i j,h.eval R (·≤2) false f) ↔
      (p i≤p j→f i≤f j) ∧ (p j<p i→f j<f i) ∧
      (p i≤p j→S 1 (p i) (p j)→R 1 (f i) (f j)) ∧
      (p i≤p j→S 2 (p i) (p j)→R 2 (f i) (f j)) := by
  classical
  by_cases H : p i≤p j
  · have H0 := H.not_gt
    by_cases H1 : S 1 (p i) (p j) <;> by_cases H2 : S 2 (p i) (p j) <;>
      simp [pairAtoms,H,H0,H1,H2,Matrix.eval]
  · have H0 := not_le.mp H
    simp [pairAtoms,H,H0,Matrix.eval,not_le]

private theorem recipe_eval_iff {S R : Rows} {P : Recipe} {v : ℕ→O} :
    (conjList (recipeAtoms P S)).eval R (·≤2) false v ↔ P.Keeps S R v := by
  rw [conjList_eval]
  have Decomp :
      (∀ h∈recipeAtoms P S,h.eval R (·≤2) false v) ↔
        ∀ i<P.n+2,∀ j<P.n+2,∀ h∈pairAtoms S P.pt i j,h.eval R (·≤2) false v := by
    constructor
    · intro H i I j J h K
      exact H h (List.mem_flatMap.2 ⟨i,List.mem_range.2 I,List.mem_flatMap.2 ⟨j,List.mem_range.2 J,K⟩⟩)
    · intro H h G
      obtain ⟨i,I,V⟩ := List.mem_flatMap.1 G
      obtain ⟨j,J,K⟩ := List.mem_flatMap.1 V
      exact H i (List.mem_range.1 I) j (List.mem_range.1 J) h K
  rw [Decomp]
  constructor
  · intro V i I j J
    have F := atom_eval_pair.1 (V i I j J)
    have G := atom_eval_pair.1 (V j J i I)
    exact ⟨F.1,G.2.1,F.2.2.1,F.2.2.2⟩
  · intro V i I j J
    have F := V i I j J
    exact atom_eval_pair.2 ⟨F.1,(V j J i I).2.1,F.2.2.1,F.2.2.2⟩

theorem recipe_ex (P : Recipe) (S R : Rows) : Ex R (P.roof S R) := by
  classical
  refine ⟨P.n,conjList (recipeAtoms P S),conjList_scope (by omega) _ ?_,fun x e=>?_⟩
  · intro q Q
    obtain ⟨i,I,Q⟩ := List.mem_flatMap.1 Q
    obtain ⟨j,J,Q⟩ := List.mem_flatMap.1 Q
    have Il := List.mem_range.1 I
    have Jl := List.mem_range.1 J
    unfold pairAtoms at Q
    by_cases H : P.pt i≤P.pt j <;> by_cases H1 : S 1 (P.pt i) (P.pt j) <;>
      by_cases H2 : S 2 (P.pt i) (P.pt j) <;> simp [H,H1,H2] at Q <;>
      rcases Q with rfl | (rfl | rfl) <;> exact ⟨Il,Jl⟩
  · constructor
    · rintro ⟨f,X,E,K⟩
      refine ⟨f,fun i I=>E ▸ (K i (by omega) P.n (by omega)).1 (P.upper i (by omega)),E,X,
        recipe_eval_iff.2 K⟩
    · rintro ⟨f,_,E,X,K⟩
      exact ⟨f,X,E,recipe_eval_iff.1 K⟩

def CrossCover (S R : Rows) (D : Finset O) (f : O→O) : Prop :=
  (∀ u∈D,∀ v∈D,u<v → f u<f v) ∧
  (∀ u∈D,∀ v∈D,S 1 u v → R 1 (f u) (f v)) ∧
  (∀ u∈D,∀ v∈D,S 2 u v → R 2 (f u) (f v))

theorem sampled_roof_has_cross_cover {R : Rows} (hR : presents (·≤2) false R) {D : Finset O} {x e : O}
    (X : x∈D) (E : e∈D) (B : ∀ p∈D,x≤p ∧ p≤e)
    :
    ∃ Q : RoofPredicate,(∀ R,Ex R (Q R)) ∧ Transports Q ∧ Q R x e ∧
      ∀ R' l t,Q R' l t→∃ f,f x=l ∧ f e=t ∧ CrossCover R R' D f := by
  classical
  let L := D.toList
  let n := L.length
  let p (i : ℕ) : O := if I : i<n then L[i]'I else if i=n then e else x
  have pL (i) (I : i<n) : p i=L[i]'I := by simp only [p,dif_pos I]
  have pE : p n=e := by simp [p]
  have pX : p (n+1)=x := by simp [p]
  have Pin (i) (I : i<n+2) : p i∈D := by
    by_cases J : i<n
    · rw [pL _ J]
      exact Finset.mem_toList.1 (List.getElem_mem J)
    · have J0 : i=n ∨ i=n+1 := by omega
      rcases J0 with rfl|rfl
      · rwa [pE]
      · rwa [pX]
  let P0 : Recipe := ⟨n,p,(fun i I=>pX.symm ▸ (B _ (Pin _ I)).1),
    (fun i I=>pE.symm ▸ (B _ (Pin _ I)).2)⟩
  have All (z) (Z : z∈D) : ∃ i : ℕ,i<n ∧ p i=z := by
    obtain ⟨i,I,F⟩ := List.getElem_of_mem (Finset.mem_toList.2 Z)
    exact ⟨i,I,(pL i I).trans F⟩
  let ind (z : O) := if Z : z∈D then (All z Z).choose else n
  have ind_spec (z) (Z : z∈D) : ind z<n ∧ p (ind z)=z := by
    simpa only [ind,dif_pos Z] using (All z Z).choose_spec
  refine ⟨P0.roof R,(fun R'=>recipe_ex P0 R R'),recipe_moves P0 R,⟨p,pX,pE,?_⟩,?_⟩
  · intro i I j J
    exact ⟨id,id,fun _=>id,fun _=>id⟩
  · rintro R' l t ⟨v,Vx,Ve,T⟩
    simp only [P0,Recipe.Keeps] at T
    let f : O→O := fun j=>v (ind j)
    have IX := ind_spec x X
    have IE := ind_spec e E
    have EqV {i j : ℕ} (I : i<n+2) (J : j<n+2) (H : p i=p j) :
        v i=v j := ((T i I j J).1 H.le).antisymm ((T j J i I).1 H.symm.le)
    have fx : f x=l := (EqV (by omega) (by omega) (IX.2.trans pX.symm)).trans Vx
    have fe : f e=t := (EqV (by omega) (by omega) (IE.2.trans pE.symm)).trans Ve
    have Cover : CrossCover R R' D f := by
      refine ⟨?_,?_,?_⟩
      · intro u U v V A
        have SU := ind_spec u U
        have SV := ind_spec v V
        exact (T (ind u) (by omega) (ind v) (by omega)).2.1 (SU.2.trans_lt (A.trans_eq SV.2.symm))
      · intro u U v V A
        have SU := ind_spec u U
        have SV := ind_spec v V
        have le := (RnKappaIndex.laws hR).le A
        exact (T (ind u) (by omega) (ind v) (by omega)).2.2.1
          (SU.2.trans_le (le.trans_eq SV.2.symm)) (by simpa only [SU.2,SV.2] using A)
      · intro u U v V A
        have SU := ind_spec u U
        have SV := ind_spec v V
        have le := (RnKappaIndex.laws hR).le (RnSerialCalibration.rows2_rows1 hR A)
        exact (T (ind u) (by omega) (ind v) (by omega)).2.2.2
          (SU.2.trans_le (le.trans_eq SV.2.symm)) (by simpa only [SU.2,SV.2] using A)
    exact ⟨f,fx,fe,Cover⟩

#print axioms recipe_moves
#print axioms recipe_ex
#print axioms sampled_roof_has_cross_cover
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedAnchorTemplate
