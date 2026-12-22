import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.RealizeQiTrace

namespace LogicUnity.CrossRepo.RoadWitnessReduce
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeTapeRecognition

variable {N l u : ℕ} {w : LaverFBridge.LTerm}

/-- A row acts with a stride iff the critical level is the head and each entry is sent
to the entry one stride later. -/
theorem row_zip (xs : List ℕ) (k : ℕ) :
    AppFiniteSourceSupply.Row N w xs k ↔ (∃ h : 0 < xs.length, sigN N w = xs[0]) ∧
      ∀ p ∈ xs.zip (xs.drop k), actN N w p.1 = p.2 := by
  unfold AppFiniteSourceSupply.Row
  refine and_congr Iff.rfl ⟨fun h p hp => ?_,fun h i hi => ?_⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    have b : i + k < xs.length := by
      simp only [List.length_zip,List.length_drop] at hi
      omega
    have e := h i b
    simp only [List.getElem_zip,List.getElem_drop]
    rw [e]
    congr 1
    omega
  · have m : (xs[i],xs[i+k]) ∈ xs.zip (xs.drop k) := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i,by simp only [List.length_zip,List.length_drop]; omega,?_⟩
      simp only [List.getElem_zip,List.getElem_drop]
      congr 2
      omega
    exact h _ m

theorem zip_big {a b roof : ℕ} {A B Tl Y : List ℕ} (hA : (a :: A).length = l)
    (hB : (b :: B).length = l) (hT : Tl.length = u) (hY : Y.length = u) :
    ((a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof]).zip
        (((a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof]).drop (l+u)) =
      (a :: A).zip (b :: B) ++ Tl.zip Y ++ [(b,roof)] := by
  have e : (a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof] =
      ((a :: A) ++ Tl) ++ ((b :: B) ++ Y ++ [roof]) := by simp [List.append_assoc]
  have d : (((a :: A) ++ Tl) ++ ((b :: B) ++ Y ++ [roof])).drop (l+u) =
      (b :: B) ++ Y ++ [roof] := List.drop_left' (by rw [List.length_append,hA,hT])
  rw [e,d]
  have f : (b :: B) ++ Y ++ [roof] = ((b :: B) ++ Y) ++ [roof] := rfl
  conv_lhs => arg 2; rw [f]
  rw [List.zip_append (by rw [List.length_append,List.length_append,hA,hB,hT,hY]),
    List.zip_append (by rw [hA,hB])]
  simp

theorem zip_small {a b roof : ℕ} {A B : List ℕ} (hA : (a :: A).length = l)
    (hB : (b :: B).length = l) :
    ((a :: A) ++ (b :: B) ++ [roof]).zip (((a :: A) ++ (b :: B) ++ [roof]).drop l) =
      (a :: A).zip (b :: B) ++ [(b,roof)] := by
  have e : (a :: A) ++ (b :: B) ++ [roof] = (a :: A) ++ ((b :: B) ++ [roof]) := by
    simp [List.append_assoc]
  have d : ((a :: A) ++ ((b :: B) ++ [roof])).drop l = (b :: B) ++ [roof] :=
    List.drop_left' hA
  rw [e,d,List.zip_append (by rw [hA,hB])]
  simp

/-- **The completed row and the old row.** A word acts on the completed row
`A, T, B, Y, roof` with stride `l+u` iff it acts on the old row `A, B, roof` with stride `l`
and sends the requests `T` to the replies `Y`. -/
theorem row_complete {a b roof : ℕ} {A B Tl Y : List ℕ} (hA : (a :: A).length = l)
    (hB : (b :: B).length = l) (hT : Tl.length = u) (hY : Y.length = u) :
    AppFiniteSourceSupply.Row N w ((a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof]) (l+u) ↔
      AppFiniteSourceSupply.Row N w ((a :: A) ++ (b :: B) ++ [roof]) l ∧ ∀ p ∈ Tl.zip Y, actN N w p.1 = p.2 := by
  rw [row_zip,row_zip,zip_big hA hB hT hY,zip_small hA hB]
  have h1 : (∃ h : 0 < ((a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof]).length,
      sigN N w = ((a :: A) ++ Tl ++ (b :: B) ++ Y ++ [roof])[0]) ↔ sigN N w = a := by
    constructor
    · rintro ⟨_,e⟩; exact e
    · intro e; exact ⟨by simp,e⟩
  have h2 : (∃ h : 0 < ((a :: A) ++ (b :: B) ++ [roof]).length,
      sigN N w = ((a :: A) ++ (b :: B) ++ [roof])[0]) ↔ sigN N w = a := by
    constructor
    · rintro ⟨_,e⟩; exact e
    · intro e; exact ⟨by simp,e⟩
  rw [h1,h2]
  simp only [List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨⟨s,fun p hp => h p (hp.elim (fun x => Or.inl (Or.inl x)) Or.inr)⟩,
      fun p hp => h p (Or.inl (Or.inr hp))⟩
  · rintro ⟨⟨s,h⟩,t⟩
    refine ⟨s,fun p hp => ?_⟩
    rcases hp with (x|x)|x
    · exact h p (Or.inl x)
    · exact t p x
    · exact h p (Or.inr x)

theorem foldr_max_le {xs : List ℕ} {m : ℕ} (h : ∀ x ∈ xs, x ≤ m) : xs.foldr max 0 ≤ m := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    rw [List.foldr_cons]
    exact max_le (h y (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem foldr_max_eq {xs : List ℕ} {m : ℕ} (mem : m ∈ xs) (h : ∀ x ∈ xs, x ≤ m) :
    xs.foldr max 0 = m :=
  le_antisymm (foldr_max_le h) (RealizeRowSolver.mem_max mem)

end LogicUnity.CrossRepo.RoadWitnessReduce
