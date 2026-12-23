import LogicUnity.CrossRepo.DotWitnessReverseAtomicExact

namespace LogicUnity.CrossRepo.DotWitnessReverseAtomicFiber

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RealizeCompletion
open AppSemanticCompletion AppMixedSuffix RealizeQiSource RealizeTapeRecognition RealizeTapePointwise RoadmapFront
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables RealizeQiLeast ReflectionCompletion
open JointPinsRoom.Full.Critical (extend extend_strict)
open DotWitnessReversePartialCut DotWitnessReversePartialOnto
open DotWitnessReverseAtomicRaw (block_split)

variable {P : Pat} {k t : ℕ} {H : Leveled}
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

def AtomicReply (H : Leveled) (C : Cut P k [t]) (xs : List ℕ) (r : ℕ) : Prop :=
    ∃ w : (initial H).A,
    RowActs (initial H) w ((P[k]'C.fit).1.map (read xs)) (P[k]'C.fit).2 ∧
      (initial H).act w (read xs t) = r

def newValue (k : ℕ) (ys : List ℕ) := read ys (k+2)

private theorem req_bound (C : Cut P k [t]) : t ≤ P.length+1 := by
  have E := (C.window t (List.mem_singleton_self _)).2
  have T := (gap_bounds (C.valid.rows k C.fit) C.suit).2.1
  have := C.fit
  omega

theorem observed (H : Leveled) (C : Cut P k [t]) {ys : List ℕ}
    (Y : Admitted (cutTape P k [t]) ys) :
    AtomicReply H C (cutProject P k 1 ys) (newValue k ys) := by
  have Q := ((supported_iff H).mp Y).2.2.2
  have M : finalRow (P[k]'C.fit) (k+1) [t] ∈ cutTape P k [t] := by
    rw [cut_shape C,block_split]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_singleton_self _)))
  obtain ⟨w,W⟩ := Q _ M
  obtain ⟨R,A⟩ := recover (C.valid.rows k C.fit) C.suit C.ord C.window W
  have E (i : ℕ) (I : i ≤ P.length+1) :
      read (cutProject P k 1 ys) i = (read ys ∘ bump (k+1) 1) i :=
    read_sample (by omega : i<P.length+2)
  refine ⟨w,?_,?_⟩
  · have EQ : (P[k]'C.fit).1.map (read (cutProject P k 1 ys)) =
        (P[k]'C.fit).1.map (read ys ∘ bump (k+1) 1) := by
      apply List.map_congr_left
      intro a L
      exact E a (by have := (C.valid.rows k C.fit).entry_le L; have := C.fit; omega)
    rw [EQ]
    exact R
  · rw [E t (req_bound C)]
    change ([(initial H).act w ((read ys ∘ bump (k+1) 1) t)] : List ℕ) =
      [read ys (k+2)] at A
    exact List.cons.inj A |>.1

theorem lift_reply (H : Leveled) (C : Cut P k [t]) {xs : List ℕ} {r : ℕ}
    (X : Admitted P xs) (F : AtomicReply H C xs r) :
    ∃ y, Admitted (cutTape P k [t]) y ∧ cutProject P k 1 y = xs ∧ newValue k y = r := by
  obtain ⟨w,W,R⟩ := F
  have ER : (P[k]'C.fit).1.map (extend xs) = (P[k]'C.fit).1.map (read xs) := by
    apply List.map_congr_left
    intro a L
    exact extend_at X.length (by have := (C.valid.rows k C.fit).entry_le L; have := C.fit; omega)
  rw [←ER] at W
  have RF := replace_one (loaded_rows H X) C.fit W
  let words := (wordsAt H P xs).set k w
  let D := compData (initial H).act (extend xs) words (k+1) [t]
  have AT := realize_comp_exact C.valid RF (extend_strict X)
    (i:=k+1) (by omega) C.fit (r:=P[k]'C.fit) (by simp) C.suit [t]
    (by simpa using C.ord) (by simpa using C.window)
  have E : comp P (k+1) [t] = cutTape P k [t] := by
    rw [RawCompletionLocality.splice_relation _ (List.getElem?_eq_getElem C.fit) (by simp)]
    simp only [List.insertionSort]
    rw [cut_shape C]
    rfl
  change StrictMono D.1 ∧ Valid (comp P (k+1) [t]) ∧
    Rows (initial H) D.1 (comp P (k+1) [t]) D.2 ∧ _ at AT
  rw [E] at AT
  let y := sample ((cutTape P k [t]).length+2) D.1
  have Y : Admitted (cutTape P k [t]) y := sampled AT.2.1
    (fun _ _ L _ => AT.1 L) (support_of_rows AT.2.2.1)
  have W' : words[k]? = some w := by
    have B : k < (wordsAt H P xs).length := C.fit.trans_eq (loaded_rows H X).length_eq
    dsimp [words]
    rw [List.getElem?_eq_getElem (by simpa using B),List.getElem_set,if_pos rfl]
  have Data : D.1 = compPts (extend xs) (k+1) 1 [r] := by
    dsimp [D]
    have E0 : [t].insertionSort (· ≤ ·) = [t] := rfl
    simp only [compData,E0,List.length_singleton,Nat.one_ne_zero,if_false,
      Nat.add_sub_cancel,W',List.map_cons,List.map_nil]
    rw [extend_at X.length (req_bound C),R]
  refine ⟨y,Y,?_,?_⟩
  · unfold cutProject
    apply ext_read (by simp [sample,X.length])
    intro i I
    have L : i < P.length+2 := by simpa [sample] using I
    rw [read_sample L,Function.comp_apply]
    have B : bump (k+1) 1 i < (cutTape P k [t]).length+2 := by
      have Len := (cut_valid C).2
      simp only [List.length_singleton] at Len
      rw [Len]
      unfold bump
      split <;> omega
    change read (sample ((cutTape P k [t]).length+2) D.1) (bump (k+1) 1 i) = _
    rw [read_sample B,Data]
    exact (compPts_bump _ _ _ _ _).trans (extend_at X.length (by omega))
  · unfold newValue
    have L : k+2 < (cutTape P k [t]).length+2 := by
      have Len := (cut_valid C).2
      simp only [List.length_singleton] at Len
      have := C.fit
      omega
    change read (sample ((cutTape P k [t]).length+2) D.1) (k+2)=r
    rw [read_sample L,Data,compPts_mid (by simp) (by omega) (by omega)]
    simp only [show k+2-(k+1)-1=0 by omega,List.getElem_cons_zero]

theorem atomic_compare (C : Cut P k [t]) {ys zs : List ℕ}
    (Y : Admitted (cutTape P k [t]) ys) (Z : Admitted (cutTape P k [t]) zs) :
    ys ⊑ zs ↔ cutProject P k 1 ys ⊑ cutProject P k 1 zs ∧ newValue k ys≤newValue k zs := by
  have Len := (cut_valid C).2
  simp only [List.length_singleton] at Len
  have L : ys.length=zs.length := Y.length.trans Z.length.symm
  have A : k+2<ys.length := by rw [Y.length,Len]; have := C.fit; omega
  constructor
  · intro H
    exact ⟨project_mono C Y Z H,(pointwise_iff L).mp H _ A⟩
  · rintro ⟨P0,Q⟩
    apply (pointwise_iff L).mpr
    intro i I
    by_cases B : i=k+2
    · subst i
      exact Q
    have N : i<P.length+3 := by rw [Y.length,Len] at I; omega
    obtain ⟨j,J,E⟩ : ∃ j<P.length+2, bump (k+1) 1 j=i := by
      rcases le_or_gt i (k+1) with Lo|Hi
      · exact ⟨i,by have := C.fit; omega,by simp [bump,not_lt.mpr Lo]⟩
      · exact ⟨i-1,by omega,by unfold bump;rw [if_pos (by omega)];omega⟩
    have F := (pointwise_iff P0.length_eq).mp P0 j (by simpa [cutProject,sample] using J)
    change read (sample (P.length+2) (read ys ∘ bump (k+1) 1)) j ≤
      read (sample (P.length+2) (read zs ∘ bump (k+1) 1)) j at F
    rw [read_sample J,read_sample J,Function.comp_apply,Function.comp_apply,E] at F
    exact F

def Wedge (H : Leveled) (C : Cut P k [t]) (xs : List ℕ) (r : ℕ) : Prop :=
  Admitted P xs ∧ AtomicReply H C xs r ∧
    ∀ zs, Admitted P zs → zs ⊑ xs → ∀ q, AtomicReply H C zs q → q≤r →
      zs=xs ∧ q=r

/-- A singleton's lower front is exactly its scalar-reply wedges.
The witness word may vary freely on the smaller chart. -/
theorem wedge_iff (H : Leveled) (C : Cut P k [t]) {xs : List ℕ} {r : ℕ} :
    Wedge H C xs r ↔
      ∃ y ∈ front H (cutTape P k [t]), cutProject P k 1 y=xs ∧ newValue k y=r := by
  constructor
  · rintro ⟨X,R,B⟩
    obtain ⟨y,Y,P0,Q0⟩ := lift_reply H C X R
    refine ⟨y,(exact_front H).mpr ⟨Y,?_⟩,P0,Q0⟩
    intro z Z L
    have K := (atomic_compare C Z Y).mp L
    rw [P0,Q0] at K
    obtain ⟨S,T⟩ := B _ (cut_projected H C Z) K.1 _ (observed H C Z) K.2
    change cutProject P k 1 z=xs at S
    have M := (atomic_compare C Y Z).mpr
      ⟨by rw [P0,S]; exact (pointwise_iff rfl).mpr (fun _ _ => le_rfl),by rw [Q0,T]⟩
    exact RealizeCompletion.antisymm L M
  · rintro ⟨y,Y,P0,Q0⟩
    have M := (exact_front H).mp Y
    refine ⟨P0 ▸ cut_projected H C M.1, Q0 ▸ P0 ▸ observed H C M.1,?_⟩
    intro z Z L q Q U
    obtain ⟨v,V,E,F⟩ := lift_reply H C Z Q
    have A := (atomic_compare C V M.1).mpr
      ⟨by rwa [E,P0],by rwa [F,Q0]⟩
    have Same := M.2 _ V A
    exact ⟨E.symm.trans ((congrArg (cutProject P k 1) Same).trans P0),
      F.symm.trans ((congrArg (newValue k) Same).trans Q0)⟩

/-- A bad singleton always changes some named row pin under every
strict old dominator, even if earlier requests have been inserted. -/
theorem wedge_pins {H : Leveled} {C : Cut P k [t]} {xs zs : List ℕ} {r : ℕ}
    (B : Wedge H C xs r) (Z : Admitted P zs) (L : zs ⊑ xs)
    (Keep : ∀ i ∈ (P[k]'C.fit).1, read zs i=read xs i) : zs=xs := by
  obtain ⟨w,W,A⟩ := B.2.1
  let q := (initial H).act w (read zs t)
  have EQ : (P[k]'C.fit).1.map (read zs) = (P[k]'C.fit).1.map (read xs) :=
    List.map_congr_left Keep
  have R : AtomicReply H C zs q := ⟨w,EQ.symm ▸ W,rfl⟩
  have U := (pointwise_iff L.length_eq).mp L t (by rw [Z.length]; have := req_bound C; omega)
  have E : q≤r := (((initial H).act_strictMono w).monotone U).trans_eq A
  exact (B.2.2 zs Z L q R E).1

#print axioms wedge_iff
#print axioms wedge_pins

#print axioms observed
#print axioms lift_reply
#print axioms atomic_compare

end LogicUnity.CrossRepo.DotWitnessReverseAtomicFiber
