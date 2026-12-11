import LogicUnity.Lanes.AstraC3.PaddedMoment

/-! A sparse comparison of weighted features. Sort the two lists of weighted
keys and add consecutive weights with the same key. Equality of the compressed
lists certifies equality at every key. Soundness only uses permutation and
addition, so it does not depend on the chosen sorting code being injective. -/

namespace LogicUnity.Lanes.AstraC4.SparsePadBalance
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3

variable {κ : Type} [DecidableEq κ]

private def addHead (p : κ × ℕ) : List (κ × ℕ) → List (κ × ℕ)
  | [] => [p]
  | q :: qs => if p.1 = q.1 then (p.1, p.2 + q.2) :: qs else p :: q :: qs

private theorem at_addHead (j : κ) (p : κ × ℕ) (rows : List (κ × ℕ)) :
    keyWeight j (addHead p rows) = (if j = p.1 then p.2 else 0) + keyWeight j rows := by
  cases rows with
  | nil => simp [addHead, keyWeight]
  | cons q qs =>
    by_cases h : p.1 = q.1
    · by_cases h' : j = q.1 <;> simp [addHead, keyWeight, h, h', Nat.add_assoc]
    · simp [addHead, keyWeight, h]

private theorem at_pack (j : κ) (rows : List (κ × ℕ)) :
    keyWeight j (rows.foldr addHead []) = keyWeight j rows := by
  induction rows with
  | nil => rfl
  | cons p ps ih => rw [List.foldr_cons, at_addHead, ih]; rfl

/-- Sort on a fixed number of bits by structural recursion, permitting kernel reduction. -/
private def radix (code : κ → ℕ) : ℕ → List (κ × ℕ) → List (κ × ℕ)
  | 0, rows => rows
  | _+1, [] => []
  | _+1, [p] => [p]
  | d+1, p :: q :: qs =>
    let rows := p :: q :: qs
    let low := fun (x : κ × ℕ) => !(code x.1).testBit d
    radix code d (rows.filter low) ++ radix code d (rows.filter (fun x => !low x))

omit [DecidableEq κ] in
private theorem radix_perm (code : κ → ℕ) (d : ℕ) (rows : List (κ × ℕ)) :
    (radix code d rows).Perm rows := by
  induction d generalizing rows with
  | zero => exact List.Perm.refl _
  | succ d ih =>
    match rows with
    | [] => exact List.Perm.refl _
    | [p] => exact List.Perm.refl _
    | p :: q :: qs => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def pack (code : κ → ℕ) (rows : List (κ × ℕ)) : List (κ × ℕ) :=
  (radix code 12 rows).foldr addHead []

theorem at_pack_sorted (j : κ) (code : κ → ℕ) (rows : List (κ × ℕ)) :
    keyWeight j (pack code rows) = keyWeight j rows := by
  rw [pack, at_pack]
  exact ((radix_perm code 12 rows).map _).sum_eq

def rowsOf (features : PadPoint → List (κ × ℕ)) (data : List PadEdge)
    (side : PadEdge → PadPoint) : List (κ × ℕ) :=
  data.flatMap fun e => (features (side e)).map fun p => (p.1, e.weight * p.2)

private theorem at_scaled (j : κ) (w : ℕ) (rows : List (κ × ℕ)) :
    keyWeight j (rows.map fun p => (p.1, w * p.2)) = w * keyWeight j rows := by
  induction rows with
  | nil => simp [keyWeight]
  | cons p ps ih =>
    simp only [List.map_cons]
    change (if j = p.1 then w * p.2 else 0) + keyWeight j (ps.map fun q => (q.1, w * q.2)) =
      w * ((if j = p.1 then p.2 else 0) + keyWeight j ps)
    rw [ih, Nat.mul_add]
    split <;> simp

private theorem at_rows (j : κ) (features : PadPoint → List (κ × ℕ)) (data : List PadEdge)
    (side : PadEdge → PadPoint) :
    keyWeight j (rowsOf features data side) = featureTally features data side j := by
  induction data with
  | nil => rfl
  | cons e es ih =>
    change keyWeight j (_ ++ rowsOf features es side) = _
    rw [show ∀ a b : List (κ × ℕ), keyWeight j (a ++ b) = keyWeight j a + keyWeight j b by
      intro a b; simp [keyWeight], at_scaled, ih]
    rfl

/-- Each chunk can be reduced independently. Packing their union gives the
same count at each key as reading the original routes. -/
def totals (code : κ → ℕ) (features : PadPoint → List (κ × ℕ)) (chunks : List (List PadEdge))
    (side : PadEdge → PadPoint) : List (κ × ℕ) :=
  pack code (chunks.flatMap fun data => pack code (rowsOf features data side))

private theorem at_flatMap {α : Type} (j : κ) (chunks : List α) (f : α → List (κ × ℕ)) :
    keyWeight j (chunks.flatMap f) = (chunks.map fun c => keyWeight j (f c)).sum := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simpa [keyWeight] using congrArg (keyWeight j (f c) + ·) ih

theorem keyWeight_totals (j : κ) (code : κ → ℕ) (features : PadPoint → List (κ × ℕ))
    (chunks : List (List PadEdge)) (s : PadEdge → PadPoint) :
    keyWeight j (totals code features chunks s) = featureTally features chunks.flatten s j := by
  simp only [totals, at_pack_sorted, at_flatMap, at_rows, featureTally]
  simp [List.map_flatten, Function.comp_def]

theorem balanced {code : κ → ℕ} {features : PadPoint → List (κ × ℕ)} {chunks : List (List PadEdge)}
    (h : totals code features chunks PadEdge.src = totals code features chunks PadEdge.dst) (j : κ) :
    featureTally features chunks.flatten PadEdge.src j = featureTally features chunks.flatten PadEdge.dst j := by
  rw [← keyWeight_totals j code, ← keyWeight_totals j code, h]

/-- Filtering out other buckets cannot change the weight of a key in this bucket. -/
theorem keyWeight_filter_of_true (j : κ) (f : κ → Bool) (hj : f j = true)
    (rows : List (κ × ℕ)) :
    keyWeight j (rows.filter (fun p => f p.1)) = keyWeight j rows := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : f p.1 = true
    · simp only [List.filter_cons, h, if_true]
      simpa only [keyWeight,List.map_cons,List.sum_cons] using
        congrArg (fun n => (if j = p.1 then p.2 else 0) + n) ih
    · have ne : j ≠ p.1 := fun e => h (e ▸ hj)
      simp only [List.filter_cons, Bool.eq_false_iff.mpr h, Bool.false_eq_true, if_false]
      rw [ih]
      simp [keyWeight, ne]

/-- The list of features read from the certificate contains every feature used
by each of its edges. No separate finite alphabet needs to be trusted. -/
def keys (features : PadPoint → List (κ × ℕ)) (data : List PadEdge) : List κ :=
  data.flatMap fun e => (features e.src ++ features e.dst).map Prod.fst

theorem covers (features : PadPoint → List (κ × ℕ)) (data : List PadEdge) :
    data.all (usesFeatureKeys features (keys features data)) = true := by
  apply List.all_eq_true.mpr
  intro e he
  apply List.all_eq_true.mpr
  intro p hp
  exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨p, hp, rfl⟩⟩)

end LogicUnity.Lanes.AstraC4.SparsePadBalance
