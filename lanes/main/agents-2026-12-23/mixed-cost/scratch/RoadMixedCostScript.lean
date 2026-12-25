import RoadMixedCostSize

/-!
# MIXED, COST 4: the script of a word can be exponentially large

`Script.read` copies parts of scripts. For the words `W m = 0,1,…,m+1,m+1,m,…,2` with `2m+2` letters the script has exactly `2^(m+3) - 5` nodes, for `m ≥ 1`.
`cnf` and `scriptToCnf` visit every node of a tree, so the plain program for the expression of a source takes exponentially many steps on the sources `fam m`, whose tapes over
the epsilon step have only `2m+43` rows and the stem. (The value is short, by `RoadMixedCostChain`; with equal parts shared the scripts are small: `RoadMixedCostShare`.)
-/

namespace LogicUnity.CrossRepo.RoadMixedCost

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords
open LogicUnity.CrossRepo.PointerCover
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Script
open LogicUnity.CrossRepo.RoadFiniteProof.Sec (items process_fold)
local notation "stp" => LogicUnity.CrossRepo.RoadFiniteProof.Sec.step
open GeminiFiniteProofS2 (AllOccursEq select_true_of_allOccursEq)
open BOPath.Above.Product (Segment epsStep epsilon_jump)
open Mixed.Parse (occurs)

/-- Number of nodes of a script as a tree. -/
def sz : Script → ℕ
  | .nil => 1
  | .say _ => 1
  | .seq s t => 1 + sz s + sz t
  | .loop s a => 1 + sz s + sz a

theorem sz_select (i : ℕ) (b : Bool) (s : Script) : sz (select i b s) = sz s := by
  induction s with
  | nil => rfl
  | say p => simp only [select]; split <;> rfl
  | seq s t u v => simp only [select, sz, u, v]
  | loop s a u _ => simp only [select, sz, u]

theorem no_occurs (i : ℕ) (s : Script) (h : AllOccursEq i s) (q : ℕ) : ¬ occurs q (select i false s) := by
  induction s with
  | nil => exact id
  | say p =>
    have : p = i := h p rfl
    simp [select, this, occurs]
  | seq s t u v => rintro (k | k); exacts [u (fun q r => h q (.inl r)) k, v (fun q r => h q (.inr r)) k]
  | loop s a u _ => exact u h

abbrev one : Script := .say 0

/-- Letters that are not the slot are appended. -/
theorem fold_say (i : ℕ) : ∀ (l : List ℕ) (x : Script), (∀ p ∈ l, p ≠ i) → items ((l.map Script.say).foldl (stp i) x) = items x ++ l.map Script.say
  | [], x, _ => (List.append_nil _).symm
  | p :: l, x, h => by
    have hp : p ≠ i := h p List.mem_cons_self
    rw [List.map_cons, List.foldl_cons, fold_say i l _ (fun q k => h q (List.mem_cons_of_mem _ k))]
    simp only [RoadFiniteProof.Sec.step, hp, ↓reduceIte, items, List.append_assoc, List.singleton_append]

theorem items_read (l : List ℕ) : ∀ D, (∀ p ∈ l, p < D) → items (read D l) = l.map Script.say := by
  induction l with
  | nil => intro D _; rfl
  | cons p l ih =>
    intro D h
    rw [Script.read, process_fold, ih (D + 1) (fun q k => Nat.lt_succ_of_lt (h q (List.mem_cons_of_mem _ k))),
      fold_say D l _ (fun q k => (h q (List.mem_cons_of_mem _ k)).ne)]
    rfl

/-- `m+1, m, …, 2`. -/
def ds : ℕ → List ℕ
  | 0 => []
  | m + 1 => (m + 2) :: ds m

theorem ds_le : ∀ (m p : ℕ), p ∈ ds m → p ≤ m + 1
  | m + 1, p, h => by
    rcases h with _ | ⟨_, h⟩
    · exact le_rfl
    · exact (ds_le m p h).trans (Nat.le_succ _)

theorem ds_len : ∀ m, (ds m).length = m
  | 0 => rfl
  | m + 1 => by rw [ds, List.length_cons, ds_len m]

theorem state (c : ℕ) : ∀ r, ∃ Y : Script, AllOccursEq (r + 1) Y ∧ Y.live = true ∧ sz Y + 5 = 8 * 2 ^ c ∧
    items (read (r + 2) (List.range' (r + 1) (c + 2) ++ ds (c + r + 1))) = .loop Y one :: (ds r).map Script.say := by
  induction c with
  | zero =>
    intro r
    refine ⟨.loop (.say (r + 1)) one, fun q h => Eq.symm h, rfl, rfl, ?_⟩
    have e : List.range' (r + 1) (0 + 2) ++ ds (0 + r + 1) = (r + 1) :: ((r + 2) :: (r + 2) :: ds r) := by
      rw [Nat.zero_add r]; rfl
    rw [e, Script.read, process_fold, items_read _ (r + 3) (by
      intro p h
      rcases h with _ | ⟨_, _ | ⟨_, h⟩⟩
      · omega
      · omega
      · have := ds_le r p h; omega)]
    simp only [List.map_cons, List.foldl_cons]
    rw [fold_say _ _ _ (fun p h => by have := ds_le r p h; omega)]
    simp [RoadFiniteProof.Sec.step, items, live]
  | succ c ih =>
    intro r
    obtain ⟨Y, a, l, z, e⟩ := ih (r + 1)
    have st := select_true_of_allOccursEq a
    refine ⟨.loop (.seq (.say (r + 1)) (select (r + 2) false Y)) (.loop Y one), ?_, rfl, ?_, ?_⟩
    · rintro q (h | h)
      · exact Eq.symm h
      · exact (no_occurs _ _ a q h).elim
    · simp only [sz, sz_select]; rw [pow_succ]; omega
    · have w : List.range' (r + 1) (c + 1 + 2) ++ ds (c + 1 + r + 1) = (r + 1) :: (List.range' (r + 1 + 1) (c + 2) ++ ds (c + (r + 1) + 1)) := by
        rw [show c + 1 + r + 1 = c + (r + 1) + 1 by ring]; rfl
      rw [w, Script.read, process_fold, e, ds, List.map_cons, List.foldl_cons, List.foldl_cons,
        fold_say _ _ _ (fun p h => by have := ds_le r p h; omega)]
      have st' : select (r + 2) true Y = Y := st
      simp [RoadFiniteProof.Sec.step, items, live, st', l]

/-- The words. -/
def W (m : ℕ) : Word := List.range' 0 (m + 2) ++ ds m

theorem W_len (m : ℕ) : (W m).length = 2 * m + 2 := by
  rw [W, List.length_append, List.length_range', ds_len]; ring

/-- **The script of a word with `2m+2` letters has `2^(m+3) - 5` nodes**, for `m = c+1`. -/
theorem script_size (c : ℕ) : sz (read 1 (W (c + 1))) + 5 = 2 ^ (c + 4) := by
  obtain ⟨Y, a, l, z, e⟩ := state c 0
  have w : W (c + 1) = 0 :: (List.range' (0 + 1) (c + 2) ++ ds (c + 0 + 1)) := rfl
  have st : select 1 true Y = Y := select_true_of_allOccursEq a
  rw [w, Script.read, process_fold, e]
  simp only [ds, List.map_nil, List.foldl_cons, List.foldl_nil, RoadFiniteProof.Sec.step, st, l, ↓reduceIte, sz, sz_select]
  rw [show c + 4 = c + 3 + 1 by ring, pow_succ, show c + 3 = 3 + c by ring, pow_add]; omega

theorem ds_get : ∀ (m k : ℕ) (h : k < (ds m).length), (ds m)[k] ≤ m + 1 := fun m _ h => ds_le m _ (List.getElem_mem h)

/-- The sources: one leaf, no nesting. -/
def fam (m : ℕ) : Mixed := .move .seed .seed 1 (fun _ => .seed) (W m)

theorem fam_legal (m : ℕ) : (fam m).legal := by
  refine ⟨trivial, trivial, fun _ => trivial, Mixed.Normal.scoped_iff.mp fun k h => ?_⟩
  rw [W_len] at h
  by_cases hk : k < m + 2
  · simp only [W]
    rw [List.getElem_append_left (by rw [List.length_range']; exact hk), List.getElem_range']; omega
  · simp only [W]
    rw [List.getElem_append_right (by rw [List.length_range']; omega)]
    have := ds_get m (k - (List.range' 0 (m + 2)).length) (by rw [ds_len, List.length_range']; omega)
    omega

theorem ds_pos : ∀ (m p : ℕ), p ∈ ds m → 1 ≤ p
  | m + 1, p, h => by
    rcases h with _ | ⟨_, h⟩
    · omega
    · exact ds_pos m p h

/-- **Their tapes have `2m+43` rows** (and three rows of the stem). -/
theorem fam_rows (m : ℕ) : ((fam m).rows epsStep).length = 2 * m + 43 := by
  rw [rows_len (T := epsStep) epsilon_jump.toSegment]
  have c : (epsStep 5).length = 2 := rfl
  have ones : ∀ (f : ℕ → ℕ) (l : List ℕ), (∀ p ∈ l, f p = 1) → (l.map f).sum = l.length := by
    intro f l h
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.map_cons, List.sum_cons, h p List.mem_cons_self, ih fun q k => h q (List.mem_cons_of_mem _ k), List.length_cons, Nat.add_comm]
  have w : W m = 0 :: (List.range' 1 (m + 1) ++ ds m) := rfl
  rw [c, fam, rl, w, List.map_cons, List.sum_cons, ones _ _ (fun p h => dif_neg (by
    rcases List.mem_append.mp h with h | h
    · have := (List.mem_range'_1.mp h).1; omega
    · have := ds_pos m p h; omega))]
  rw [List.length_append, List.length_range', ds_len]
  simp only [rl, Nat.zero_lt_one, ↓reduceDIte]
  omega

#print axioms script_size
#print axioms fam_legal
#print axioms fam_rows

end LogicUnity.CrossRepo.RoadMixedCost
