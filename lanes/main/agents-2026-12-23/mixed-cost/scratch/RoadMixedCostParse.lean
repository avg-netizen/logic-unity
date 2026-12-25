import RoadMixedCostSize

/-!
# MIXED, COST 5: the parser is only called on segments of the tape

`segs U` is the list of the segments of the pattern `U`, each with its labels pulled back by the length of what stands before it: `(ℓ+1)²` patterns for `ℓ` rows.

* `move_local`: on a segment of `U`, the clause for moves (`readMove`) uses its reader only on segments of the same `U`. The renamings of nested payloads compose to one renaming.
* `descend_local`: so one step of the parser on the segments of `U` is determined by two tables, each with one entry for each segment.

Together with the fuel and the stage as further indices this bounds the number of different calls of the parser by a polynomial in the number of rows.
-/

namespace LogicUnity.CrossRepo.RoadMixedCost

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open BOPath.Above BOPath.Above.Product
open Diagram (baseStep)

/-- The segment from row `a` to row `b`, with its labels pulled back. -/
def seg (U : Pat) (a b : ℕ) : Pat := rename (unjump a) ((U.take b).drop a)

def segs (U : Pat) : List Pat := (List.range (U.length + 1)).flatMap fun a => (List.range (U.length + 1)).map fun b => seg U a b

theorem segs_len (U : Pat) : (segs U).length = (U.length + 1) ^ 2 := by
  simp [segs, List.length_flatMap, sq]

theorem seg_mem (U : Pat) (a b : ℕ) : seg U a b ∈ segs U := by
  have cut : ∀ a b, seg U a b = seg U (min a U.length) (min b U.length) := by
    intro a b
    have h : U.take (min b U.length) = U.take b := by
      rcases le_total b U.length with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, List.take_length, List.take_of_length_le h]
    unfold seg
    rw [h]
    rcases le_total a U.length with k | k
    · rw [min_eq_left k]
    · rw [min_eq_right k, List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; rfl
  rw [cut]
  exact List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), rfl⟩⟩

theorem rename_comp (f g : ℕ → ℕ) (P : Pat) : rename f (rename g P) = rename (fun i => f (g i)) P := by
  simp only [rename, List.map_map]
  congr 1; funext x; simp [mapRow, Function.comp_def]

theorem rename_id {f : ℕ → ℕ} (h : ∀ i, f i = i) (P : Pat) : rename f P = P := by
  have : f = id := funext h
  subst this
  have e : mapRow (id : ℕ → ℕ) = id := by funext x; simp [mapRow]
  rw [rename, e, List.map_id]

theorem unjump_comp (a n i : ℕ) : unjump n (unjump a i) = unjump (a + n) i := by
  unfold unjump; split_ifs <;> omega

theorem seg_self (U : Pat) : seg U 0 U.length = U := by
  rw [seg, List.take_length, List.drop_zero, rename_id]
  intro i; unfold unjump; split_ifs <;> omega

/-- A segment of a segment is a segment. -/
theorem seg_seg (U : Pat) (a b c e : ℕ) : seg (seg U a b) c e = seg U (a + c) (min b (a + e)) := by
  have h : ((rename (unjump a) ((U.take b).drop a)).take e).drop c = rename (unjump a) ((U.take (min b (a + e))).drop (a + c)) := by
    simp only [rename, ← List.map_take, ← List.map_drop]
    rw [List.take_drop, List.take_take, List.drop_drop, min_comm]
  rw [seg, seg, h, rename_comp, seg]
  congr 1; funext i; exact unjump_comp a c i

theorem self_mem (U : Pat) : U ∈ segs U := by have := seg_mem U 0 U.length; rwa [seg_self] at this

theorem sub_mem {U P : Pat} (h : P ∈ segs U) (c e : ℕ) : seg P c e ∈ segs U := by
  obtain ⟨a, _, k⟩ := List.mem_flatMap.mp h
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp k
  rw [seg_seg]; exact seg_mem _ _ _

theorem take_mem {U P : Pat} (h : P ∈ segs U) (e : ℕ) : P.take e ∈ segs U := by
  have := sub_mem h 0 e
  rwa [seg, List.drop_zero, rename_id (fun i => by unfold unjump; split_ifs <;> omega)] at this

variable {T L : ℕ → Pat} {R S : Reader} {U P : Pat} {o : ℕ} {α : Type}

theorem findSome_congr {β : Type} {f g : β → Option α} : ∀ {l : List β}, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h x List.mem_cons_self, findSome_congr fun y k => h y (List.mem_cons_of_mem _ k)]

/-- Reading a payload: only the pulled back payloads that pass the test are given to the reader. -/
theorem read_congr (a : Placement) (V : Pat) {c c' : Mixed → Pat → Option α}
    (h : V.take a.fixed.length = a.fixed → ∀ n, n ≤ (V.drop a.fixed.length).length →
      a.send (a.back ((V.drop a.fixed.length).take n)) = (V.drop a.fixed.length).take n →
      R (a.back ((V.drop a.fixed.length).take n)) = S (a.back ((V.drop a.fixed.length).take n)) ∧
      ∀ p, R (a.back ((V.drop a.fixed.length).take n)) = some p → c p ((V.drop a.fixed.length).drop n) = c' p ((V.drop a.fixed.length).drop n)) :
    a.read R V c = a.read S V c' := by
  unfold Placement.read
  split
  · next e =>
    dsimp only
    refine findSome_congr fun n hn => ?_
    split
    · next k =>
      obtain ⟨h1, h2⟩ := h e n (by have := List.mem_range.mp hn; omega) k
      rw [← h1]
      cases r : R (a.back ((V.drop a.fixed.length).take n)) with
      | none => rfl
      | some p => exact h2 p r
    · rfl
  · rfl

/-- The renaming of a child block is one renaming with the full offset. -/
theorem child_back (h4 : 4 ≤ o) (W l : ℕ) (hl : 0 < l) (i : ℕ) : unjump (o - 4 + l + W) (sh o W (jump (o - 3) (o - 4 + l) i)) = i := by
  unfold unjump sh jump sh; split_ifs <;> omega

theorem stream_local (hL : ∀ j, 0 < (L j).length) (h4 : 4 ≤ o) (hP : P ∈ segs U) (h : ∀ Q ∈ segs U, R Q = S Q) :
    ∀ (n : ℕ) (xs : List ℕ), readStream R L o n xs (P.drop (o - 4 + xs.sum)) = readStream S L o n xs (P.drop (o - 4 + xs.sum)) := by
  intro n
  induction n with
  | zero => intro xs; rfl
  | succ n ih =>
    intro xs
    rw [readStream, readStream]
    split
    · rfl
    · next ne =>
      have pos : 0 < (P.drop (o - 4 + xs.sum)).length := List.length_pos_iff.mpr ne
      have cont : ∀ k, k ≤ (P.drop (o - 4 + xs.sum)).length →
          readStream R L o n (xs ++ [(P.drop (o - 4 + xs.sum)).length - ((P.drop (o - 4 + xs.sum)).drop k).length]) ((P.drop (o - 4 + xs.sum)).drop k) =
          readStream S L o n (xs ++ [(P.drop (o - 4 + xs.sum)).length - ((P.drop (o - 4 + xs.sum)).drop k).length]) ((P.drop (o - 4 + xs.sum)).drop k) := by
        intro k hk
        have e : (P.drop (o - 4 + xs.sum)).length - ((P.drop (o - 4 + xs.sum)).drop k).length = k := by rw [List.length_drop (i := k)]; omega
        have q : (P.drop (o - 4 + xs.sum)).drop k = P.drop (o - 4 + (xs ++ [k]).sum) := by
          rw [List.drop_drop, List.sum_append, List.sum_singleton, Nat.add_assoc]
        rw [e, q]; exact ih _
      unfold readLine
      congr 1
      · refine findSome_congr fun i _ => ?_
        split
        · dsimp only; rw [cont 1 pos]
        · rfl
      · funext _
        refine read_congr _ _ fun fit m hm good => ?_
        have lf : (Placement.child L o xs).fixed.length = (L o).length := lift_len ..
        rw [lf] at fit hm good ⊢
        have room : (L o).length ≤ (P.drop (o - 4 + xs.sum)).length := by
          have := congrArg List.length fit
          rw [List.length_take, lf] at this; omega
        rw [List.length_drop] at hm
        set Y := ((P.drop (o - 4 + xs.sum)).drop (L o).length).take m with hY
        have isseg : (Placement.child L o xs).back Y = seg P (o - 4 + (L o).length + xs.sum) (o - 4 + (L o).length + xs.sum + m) := by
          have e1 : Y = (P.take (o - 4 + (L o).length + xs.sum + m)).drop (o - 4 + (L o).length + xs.sum) := by
            rw [hY, List.drop_drop, ← List.take_drop]
            congr 2; omega
          have e2 : rename (unjump (o - 4 + (L o).length + xs.sum)) ((Placement.child L o xs).send ((Placement.child L o xs).back Y)) = (Placement.child L o xs).back Y :=
            (rename_comp _ (sh o xs.sum) _).trans ((rename_comp _ (jump (o - 3) (o - 4 + (L o).length)) _).trans
              (rename_id (child_back h4 xs.sum (L o).length (hL o)) _))
          rw [good] at e2
          rw [← e2, seg, ← e1]
        refine ⟨by rw [isseg]; exact h _ (sub_mem hP _ _), fun p _ => ?_⟩
        rw [List.drop_drop]
        dsimp only
        rw [cont _ (by omega)]

theorem base_pos (T : ℕ → Pat) (P Q : Pat) (j : ℕ) : 0 < (baseStep T P Q j).length := by
  simp [baseStep, inscribe, Product.attach, writeAt, placed, relabel, atBlock, extendBy, pairAt, arityPair]

/-- **The clause for moves uses the reader only on segments.** -/
theorem move_local (u : Sound T R) (h : ∀ Q ∈ segs U, R Q = S Q) (hP : P ∈ segs U) : readMove T R P = readMove T S P := by
  unfold readMove
  refine findSome_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  dsimp only
  split
  · next fit =>
    rw [← h _ (take_mem hP i)]
    cases r : R (P.take i) with
    | none => rfl
    | some p =>
      obtain ⟨_, ep⟩ := u r
      rw [Option.bind_some, Option.bind_some]
      refine read_congr _ _ fun _ m hm good => ?_
      have lp : (P.take i).length = i := by rw [List.length_take]; omega
      have lf : (Placement.start T (P.take i)).fixed.length = i + (T (slot (P.take i))).length + (4 + i) := by
        change (firstRows T (P.take i) []).length = _
        rw [start_len, lp]; rfl
      have ln : slot (P.take i) + (T (slot (P.take i))).length - 4 + (atBlock (P.take i) (slot (P.take i)) (slot (P.take i) + (T (slot (P.take i))).length)).length =
          (Placement.start T (P.take i)).fixed.length := by
        have la : ∀ j k, (atBlock (P.take i) j k).length = 4 + i := by
          intro j k
          simp only [atBlock, extendBy, pairAt, placed, relabel, arityPair, List.length_append, List.length_map, lp, List.length_cons, List.length_nil]
          omega
        rw [lf, la, slot_eq, lp]
        omega
      set f := (Placement.start T (P.take i)).fixed.length with hf
      have isseg : (Placement.start T (P.take i)).back ((P.drop f).take m) = seg P f (f + m) := by
        change rename (unjump (slot (P.take i) + (T (slot (P.take i))).length - 4 + (atBlock (P.take i) (slot (P.take i)) (slot (P.take i) + (T (slot (P.take i))).length)).length)) _ = _
        rw [ln, seg, List.take_drop]
      refine ⟨by rw [isseg]; exact h _ (sub_mem hP _ _), fun q hq => ?_⟩
      obtain ⟨_, eq⟩ := u hq
      have lq : (q.rows T).length = m := by
        rw [eq, isseg, seg, rename, List.length_map, List.length_drop, List.length_take]
        rw [List.length_drop] at hm; omega
      have so : slot (firstRows T (p.rows T) (q.rows T)) - 4 = f + m := by
        rw [slot_eq, start_len, ep, lp, lq, lf]; omega
      have s := stream_local (L := baseStep T (p.rows T) (q.rows T)) (o := slot (firstRows T (p.rows T) (q.rows T))) (base_pos T _ _)
        (by rw [slot_eq]; omega) hP h ((P.drop f).drop m).length []
      rw [List.sum_nil, Nat.add_zero, so, ← List.drop_drop] at s
      unfold finish
      dsimp only
      rw [s]
  · rfl

/-- **One step of the parser on the segments of `U` is determined by two tables on the segments of `U`**: one for the same stage, one for the next stage. -/
theorem descend_local (n : ℕ) (T : ℕ → Pat) (S₁ S₂ : Reader) (h₁ : ∀ Q ∈ segs U, descend n T Q = S₁ Q) (h₂ : ∀ Q ∈ segs U, descend n (nextBase T) Q = S₂ Q) :
    ∀ P ∈ segs U, descend (n + 1) T P =
      if P = factorRows then some .seed
      else if P.take 5 = factorRows ∧ (T 5).length + 19 ≤ P.length then readMove T S₁ P <|> (S₂ P).map Mixed.raise
      else none := by
  intro P hP
  rw [descend, move_local (descend_sound n T) h₁ hP, h₂ P hP]

#print axioms segs_len
#print axioms move_local
#print axioms descend_local

end LogicUnity.CrossRepo.RoadMixedCost
