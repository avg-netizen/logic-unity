import Third
/-! Third reading, second round: the additions marked [3]. Nothing here is a step of the proof. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Words LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
namespace Third
/-- One clause of (St), as in the text: the stream of the rest is asked only through `g`. -/
def clause (R : Pat → Option Mixed) (La : Pat) (o : ℕ) (g : List ℕ → Pat → Option Events) (xs : List ℕ) (U : Pat) : Option Events :=
  if U = [] then some [] else
    let next := fun (e : Event) (V : Pat) => (g (xs ++ [U.length - V.length]) V).map (e :: ·)
    ((List.range xs.length).findSome? fun l => if U.take 1 = [node (o + (xs.take l).sum) (o + xs.sum)] then next (.link l) (U.drop 1) else none) <|>
    (let B := up o xs.sum La
     if U.take B.length = B then
       let W := U.drop B.length
       (List.range (W.length + 1)).findSome? fun m =>
         let Q := ren (unrel (o - 4 + La.length)) (ren (dn o xs.sum) (W.take m))
         if up o xs.sum (ren (rel (o - 3) (o - 4 + La.length)) Q) = W.take m then (R Q).bind fun p => next (.kid p) (W.drop m) else none
     else none)
/-- The value of a clause depends on `g` only at (xs⌢(|U|−|V|), V) with V a proper final part of U: the set S of item 9 contains each argument that is called. -/
theorem clause_local (R : Pat → Option Mixed) (La : Pat) (o : ℕ) (hL : 0 < La.length) (xs : List ℕ) (U : Pat) (g g' : List ℕ → Pat → Option Events)
    (h : ∀ i, 0 < i → i ≤ U.length → g (xs ++ [U.length - (U.drop i).length]) (U.drop i) = g' (xs ++ [U.length - (U.drop i).length]) (U.drop i)) :
    clause R La o g xs U = clause R La o g' xs U := by
  unfold clause
  by_cases e : U = []
  · simp [e]
  have pos : 0 < U.length := List.length_pos_iff.mpr e
  simp only [if_neg e]
  rw [h 1 (by omega) (by omega)]
  congr 1
  split
  swap; · rfl
  rename_i b
  have bl : (up o xs.sum La).length = La.length := by simp [up, ren]
  have le : La.length ≤ U.length := by have := congrArg List.length b; rw [List.length_take, bl] at this; omega
  have key : ∀ m, m ∈ List.range ((U.drop (up o xs.sum La).length).length + 1) → g (xs ++ [U.length - ((U.drop (up o xs.sum La).length).drop m).length]) ((U.drop (up o xs.sum La).length).drop m) =
      g' (xs ++ [U.length - ((U.drop (up o xs.sum La).length).drop m).length]) ((U.drop (up o xs.sum La).length).drop m) := by
    intro m hm
    rw [List.mem_range, List.length_drop, bl] at hm
    rw [List.drop_drop, bl]
    exact h _ (by omega) (by omega)
  generalize List.range ((U.drop (up o xs.sum La).length).length + 1) = r at key ⊢
  induction r with
  | nil => rfl
  | cons m r ih =>
    simp only [List.findSome?_cons, key m (by simp)]
    rw [ih fun x hx => key x (by simp [hx])]
theorem St_clause (R : Pat → Option Mixed) (La : Pat) (o n : ℕ) (xs : List ℕ) (U : Pat) : St R La o (n+1) xs U = clause R La o (St R La o n) xs U := rfl
/-- With fuel at least the number of rows left, the stream does not depend on the fuel. -/
theorem St_fuel (R : Pat → Option Mixed) (La : Pat) (o : ℕ) (hL : 0 < La.length) (n n' : ℕ) (xs : List ℕ) (U : Pat) (h : U.length ≤ n) (h' : U.length ≤ n') : St R La o n xs U = St R La o n' xs U := by
  have z : ∀ n xs, St R La o n xs [] = some [] := by intro n xs; cases n <;> simp [St]
  induction n generalizing n' xs U with
  | zero => have : U = [] := List.length_eq_zero_iff.mp (by omega); subst this; rw [z, z]
  | succ n ih =>
    cases n' with
    | zero => have : U = [] := List.length_eq_zero_iff.mp (by omega); subst this; rw [z, z]
    | succ n' =>
      rw [St_clause, St_clause]
      refine clause_local R La o hL xs U _ _ fun i a b => ih _ _ _ ?_ ?_ <;> rw [List.length_drop] <;> omega
/-- The stream without fuel satisfies the clause of section 2. -/
theorem St_free (R : Pat → Option Mixed) (La : Pat) (o : ℕ) (hL : 0 < La.length) (xs : List ℕ) (U : Pat) :
    St R La o U.length xs U = clause R La o (fun ys V => St R La o V.length ys V) xs U := by
  rw [St_fuel R La o hL U.length (U.length + 1) xs U le_rfl (by omega), St_clause]
  exact clause_local R La o hL xs U _ _ fun i a b => St_fuel R La o hL _ _ _ _ (by rw [List.length_drop]; omega) le_rfl
theorem L_pos (S : ℕ → Pat) (P Q : Pat) (j : ℕ) : 4 ≤ (L S P Q j).length := by simp [L, dbl, Bl, ren]; omega
#print axioms clause_local
#print axioms St_free
end Third
