import LogicUnity.CrossRepo.RoadMixedFastRows

/-!
# MIXED, FAST 2: the parser without a search for lengths

* `wordD`, `word_eq`: the word of a move is read from left to right. At each position there is at most one way to go on: a link if the row is one, otherwise a child whose length is given by `cut`. No position is tried twice.
* `moveD`, `move_eq`: the clause for moves tries the lengths of the first part; everything after it is determined.
* `tail_step`: the library's parser of a tail satisfies an equation without fuel.
-/

namespace LogicUnity.CrossRepo.RoadMixedFast

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.RoadMixedCost
open BOPath.Above BOPath.Above.Product
open Diagram (baseStep)
open BOGainMultiplication (stub)

variable {T L : ℕ → Pat} {R : Reader} {j k o : ℕ} {α : Type}

/-- The renaming of a child block that starts `w` rows after slot `o`; the step has `l` rows. -/
def sK (o l w i : ℕ) : ℕ := sh o w (jump (o - 3) (o - 4 + l) i)
def bK (o l w i : ℕ) : ℕ := unjump (o - 4 + l) (unshift o w i)

/-- The link whose row is `r`. -/
def linkAt (o : ℕ) (xs : List ℕ) (r : Row × ℕ) : Option ℕ :=
  (List.range xs.length).find? fun i => r == nodeRow (o + (xs.take i).sum) (o + xs.sum)

def wordD (R : Reader) (B : Pat) (o : ℕ) : ℕ → List ℕ → Pat → Option Events
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n + 1, xs, r :: V =>
    match linkAt o xs r with
    | some i => (wordD R B o n (xs ++ [1]) V).map (.link i :: ·)
    | none =>
      if (r :: V).take B.length = liftAt o xs.sum B then
        let W := (r :: V).drop B.length
        let N := cut (fits (sK o B.length xs.sum) (bK o B.length xs.sum)) (o + xs.sum) W
        (R (rename (bK o B.length xs.sum) (W.take N))).bind fun p => (wordD R B o n (xs ++ [B.length + N]) (W.drop N)).map (.kid p :: ·)
      else none

theorem sK_three {l w : ℕ} (ho : 4 < o) (hl : 0 < l) : sK o l w 3 = o + w := by
  unfold sK jump sh; split_ifs <;> omega

theorem sK_val {l w : ℕ} (ho : 4 < o) (hl : 0 < l) (i : ℕ) : sK o l w i ≠ 3 ∧ (sK o l w i ≤ o + w → sK o l w i = o + w ∨ sK o l w i < 3) := by
  unfold sK jump sh; split_ifs <;> omega

theorem bK_sK (o l w i : ℕ) : bK o l w (sK o l w i) = i := by
  rw [bK, sK, unshift_sh, unjump_jump]

theorem fits_mem {s b : ℕ → ℕ} {r : Row × ℕ} (h : fits s b r = true) {i : ℕ} (m : i ∈ r.1) : ∃ y, s y = i := by
  have e : mapRow s (mapRow b r) = r := by simpa [fits] using h
  rw [← e] at m
  obtain ⟨y, _, q⟩ := List.mem_map.mp m
  exact ⟨y, q⟩

/-- No event starts with a row without the label 3 that is no link. -/
theorem line_none (hL : ∃ V, L o = stub o :: V) (ho : 4 < o) {xs : List ℕ} {r : Row × ℕ} {U : Pat} (h3 : 3 ∉ r.1)
    (hl : ∀ i < xs.length, r ≠ nodeRow (o + (xs.take i).sum) (o + xs.sum)) (c : Event → Pat → Option α) :
    readLine R L o xs (r :: U) c = none := by
  obtain ⟨V, e⟩ := hL
  have one : ((List.range xs.length).findSome? fun i =>
      if (r :: U).take 1 = [nodeRow (o + (xs.take i).sum) (o + xs.sum)] then c (.link i) ((r :: U).drop 1) else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro i m
    rw [if_neg]
    intro q
    exact hl i (List.mem_range.mp m) (by simpa using q)
  have two : (Placement.child L o xs).read R (r :: U) (fun p W => c (.kid p) W) = none := by
    unfold Placement.read
    rw [if_neg]
    have f : (Placement.child L o xs).fixed = mapRow (sh o xs.sum) (stub o) :: liftAt o xs.sum V := by
      change liftAt o xs.sum (L o) = _; rw [e]; rfl
    rw [f, List.length_cons, List.take_succ_cons]
    intro q
    rw [List.cons.injEq] at q
    apply h3; rw [q.1]
    have : sh o xs.sum 3 = 3 := by unfold sh; rw [if_pos (by omega)]
    simp [mapRow, stub, this]
  rw [readLine, one, two]; rfl

theorem stream_none (hL : ∃ V, L o = stub o :: V) (ho : 4 < o) {xs : List ℕ} {r : Row × ℕ} {U : Pat} (h3 : 3 ∉ r.1)
    (hl : ∀ i < xs.length, r ≠ nodeRow (o + (xs.take i).sum) (o + xs.sum)) (n : ℕ) :
    readStream R L o n xs (r :: U) = none := by
  cases n with
  | zero => rw [readStream, if_neg (List.cons_ne_nil _ _)]
  | succ n => rw [readStream, if_neg (List.cons_ne_nil _ _)]; exact line_none hL ho h3 hl _

theorem take_sum_le (xs : List ℕ) (i : ℕ) : (xs.take i).sum ≤ xs.sum := by
  conv_rhs => rw [← List.take_append_drop i xs, List.sum_append]
  omega

theorem link_find (o : ℕ) (xs : List ℕ) (r : Row × ℕ) (U : Pat) (X : Option α) (f : ℕ → α → α) :
    ((List.range xs.length).findSome? fun i =>
      if (r :: U).take 1 = [nodeRow (o + (xs.take i).sum) (o + xs.sum)] then X.map (f i) else none) =
    (linkAt o xs r).bind fun i => X.map (f i) := by
  unfold linkAt
  generalize List.range xs.length = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.findSome?_cons, List.find?_cons, ih]
    by_cases h : r = nodeRow (o + (xs.take i).sum) (o + xs.sum)
    · rw [if_pos (by simp [h])]
      have : (r == nodeRow (o + (xs.take i).sum) (o + xs.sum)) = true := by simpa using h
      rw [this]
      cases X with
      | some x => rfl
      | none => cases List.find? _ l <;> rfl
    · rw [if_neg (by simpa using h)]
      have : (r == nodeRow (o + (xs.take i).sum) (o + xs.sum)) = false := by simpa using h
      rw [this]

theorem none_alt (x : Option α) : (none <|> x) = x := rfl

/-- **The reader of words needs no search.** -/
theorem word_eq (g : Base T) (u : Sound T R) (hL : ∃ V, L o = stub o :: V) (ho : 4 < o) :
    ∀ (n : ℕ) (xs : List ℕ) (U : Pat), readStream R L o n xs U = wordD R (L o) o n xs U := by
  have hl : 0 < (L o).length := by obtain ⟨V, e⟩ := hL; rw [e]; simp
  intro n
  induction n with
  | zero => intro xs U; cases U <;> simp [readStream, wordD]
  | succ n ih =>
    intro xs U
    cases U with
    | nil => rw [readStream_nil, wordD]
    | cons r U =>
      rw [readStream, if_neg (List.cons_ne_nil _ _), readLine, wordD]
      have one := link_find o xs r U (readStream R L o n (xs ++ [1]) U) fun i t => Event.link i :: t
      have len : (r :: U).length - U.length = 1 := by simp
      simp only [List.drop_one, List.tail_cons, len]
      simp only [List.take_succ_cons, List.take_zero] at one ⊢
      rw [one]
      cases hlk : linkAt o xs r with
      | some i =>
        simp only [Option.bind_some]
        rw [ih]
        cases hw : wordD R (L o) o n (xs ++ [1]) U with
        | some t => rfl
        | none =>
          simp only [Option.map_none]
          rw [none_alt]
          have hr := List.find?_some hlk
          have hr : r = nodeRow (o + (xs.take i).sum) (o + xs.sum) := by simpa using hr
          unfold Placement.read
          rw [if_neg]
          obtain ⟨V, e⟩ := hL
          have f : (Placement.child L o xs).fixed = mapRow (sh o xs.sum) (stub o) :: liftAt o xs.sum V := by
            change liftAt o xs.sum (L o) = _; rw [e]; rfl
          rw [f, List.length_cons, List.take_succ_cons]
          intro q
          rw [List.cons.injEq] at q
          have q := congrArg (fun r => r.1.head?) (hr.symm.trans q.1)
          have : sh o xs.sum 3 = 3 := by unfold sh; rw [if_pos (by omega)]
          simp [mapRow, stub, this, nodeRow, show o ≠ 0 by omega] at q
      | none =>
        simp only [Option.bind_none]
        rw [none_alt]
        have lf : (Placement.child L o xs).fixed.length = (L o).length := lift_len ..
        have ff : (Placement.child L o xs).fixed = liftAt o xs.sum (L o) := rfl
        rw [read_cut g u (Placement.child L o xs) (sK o (L o).length xs.sum) (bK o (L o).length xs.sum)
          (fun P => rename_comp _ _ _) (fun P => rename_comp _ _ _) ?low (bK_sK ..) _ _ ?dead]
        · rw [lf, ff, sK_three ho hl]
          split
          swap; · rfl
          next fit =>
          congr 1
          funext p
          rw [← ih]
          congr 2
          have lr : (L o).length ≤ (r :: U).length := by
            have := congrArg List.length fit
            rw [List.length_take, lift_len] at this; omega
          have := cut_le (ok := fits (sK o (L o).length xs.sum) (bK o (L o).length xs.sum)) (t := o + xs.sum) (W := (r :: U).drop (L o).length)
          rw [List.length_drop (l := (r :: U).drop (L o).length)]
          rw [List.length_drop] at this ⊢
          congr 2; omega
        case low => intro i hi; unfold bK unjump unshift; split_ifs <;> omega
        case dead =>
          intro m hm hc p
          rw [lf, sK_three ho hl] at hc
          rw [lf]
          set W := (r :: U).drop (L o).length
          have hW : m < W.length := lt_of_lt_of_le hc cut_le
          obtain ⟨c1, c2⟩ := cut_ok hW hc
          have c2 := c2 hm
          rw [List.drop_eq_getElem_cons hW]
          rw [stream_none hL ho]
          · rfl
          · intro h3
            obtain ⟨y, hy⟩ := fits_mem c1 h3
            exact (sK_val ho hl y).1 hy
          · intro i hi q
            have pre : ((xs ++ [(r :: U).length - (W[m] :: W.drop (m + 1)).length]).take i).sum ≤ xs.sum := by
              rw [List.length_append, List.length_singleton] at hi
              rw [List.take_append_of_le_length (by omega)]
              exact take_sum_le xs i
            set a := ((xs ++ [(r :: U).length - (W[m] :: W.drop (m + 1)).length]).take i).sum
            rw [q] at c1 c2
            obtain ⟨y, hy⟩ := fits_mem c1 (i := o + a) (by simp [nodeRow, show o ≠ 0 by omega])
            rw [anch_node (by omega)] at c2
            have := (sK_val ho hl y).2 (by rw [hy]; omega)
            rw [hy] at this
            simp at c2
            omega

/-! ## Moves -/

/-- The clause for moves: only the length of the first part is searched. `B` is the base step at slot 5. -/
def moveD (B : Pat) (R : Reader) (U : Pat) : Option Mixed :=
  (List.range U.length).findSome? fun i =>
    let P := U.take i
    let S := extendBase B (4 + i)
    let k := 4 + i + S.length
    let F := P ++ (S ++ atBlock P (4 + i) k)
    if U.take F.length = F then
      (R P).bind fun p =>
        let W := U.drop F.length
        let s := jump (k - 3) F.length
        let b := unjump F.length
        let N := cut (fits s b) (s 3) W
        let Q := rename b (W.take N)
        (R Q).bind fun q =>
          let o := 4 + F.length + N
          (wordD R (baseStep (extendBase B) P Q o) o (W.length - N) [] (W.drop N)).map (pack p q)
    else none

theorem move_eq (g : Base T) (u : Sound T R) (U : Pat) : readMove T R U = moveD (T 5) R U := by
  unfold readMove moveD
  refine findSome_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  dsimp only
  have lp : (U.take i).length = i := by rw [List.length_take]; omega
  have sp : slot (U.take i) = 4 + i := by rw [slot_eq, lp]
  cases r : R (U.take i) with
  | none => simp only [Option.bind_none, ite_self]
  | some p =>
    obtain ⟨_, ep⟩ := u r
    have h5 : 5 ≤ i := by have := rows_bound T p; rw [ep, lp] at this; exact this
    have eT : T (4 + i) = extendBase (T 5) (4 + i) := stored g.segm (by omega)
    set S := extendBase (T 5) (4 + i) with hS
    have ls : 0 < S.length := by obtain ⟨V, e⟩ := g.segm.head (4 + i) (by omega); rw [← eT, e]; simp
    set F := U.take i ++ (S ++ atBlock (U.take i) (4 + i) (4 + i + S.length)) with hF
    have eF : (Placement.start T (U.take i)).fixed = F := by
      change firstRows T (U.take i) [] = F
      rw [firstRows, baseStep, inscribe, Product.attach, writeAt, placed, sp, eT, hF]
      simp [relabel]
    have lF : F.length = i + (S.length + (4 + i)) := by
      rw [hF, List.length_append, List.length_append, lp]
      simp only [atBlock, extendBy, pairAt, placed, relabel, arityPair, List.length_append, List.length_map, lp, List.length_cons, List.length_nil]
      omega
    have ln : slot (U.take i) + (T (slot (U.take i))).length - 4 + (atBlock (U.take i) (slot (U.take i)) (slot (U.take i) + (T (slot (U.take i))).length)).length = F.length := by
      rw [sp, eT, hF, List.length_append, List.length_append, lp]; omega
    have es : ∀ P, (Placement.start T (U.take i)).send P = rename (jump (4 + i + S.length - 3) F.length) P := by
      intro P
      change relabel (slot (U.take i) + (T (slot (U.take i))).length - 3) (slot (U.take i) + (T (slot (U.take i))).length - 4 + _) P = _
      rw [ln, sp, eT]; rfl
    have eb : ∀ P, (Placement.start T (U.take i)).back P = rename (unjump F.length) P := by
      intro P
      change rename (unjump (slot (U.take i) + (T (slot (U.take i))).length - 4 + _)) P = _
      rw [ln]
    rw [eF]
    split
    swap; · rfl
    simp only [Option.bind_some]
    rw [read_cut g u _ _ _ es eb (fun i hi => by unfold unjump; rw [if_pos hi]) (unjump_jump _ _ _), eF, if_pos (by assumption)]
    · set W := U.drop F.length
      set N := cut (fits (jump (4 + i + S.length - 3) F.length) (unjump F.length)) (jump (4 + i + S.length - 3) F.length 3) W
      cases rq : R (rename (unjump F.length) (W.take N)) with
      | none => rfl
      | some q =>
        obtain ⟨_, eq⟩ := u rq
        have lN : N ≤ W.length := cut_le
        have lq : (rename (unjump F.length) (W.take N)).length = N := by rw [rename, List.length_map, List.length_take]; omega
        simp only [Option.bind_some, finish]
        have so : slot (firstRows T (p.rows T) (q.rows T)) = 4 + F.length + N := by
          rw [slot_eq, start_len, ep, eq, lp, lq, sp, eT, lF]; omega
        have o5 : 4 < 4 + F.length + N := by omega
        rw [so, ep, eq, word_eq g u (step_head g _ _ o5) o5, List.length_drop, (stored g.segm).base _ _ o5]
    · intro n h0 hn p'
      rw [eF] at hn ⊢
      set W := U.drop F.length
      have hW : n < W.length := lt_of_lt_of_le hn cut_le
      obtain ⟨c1, _⟩ := cut_ok hW hn
      rw [List.drop_eq_getElem_cons hW]
      unfold finish
      dsimp only
      have o5 : 4 < slot (firstRows T (p.rows T) (p'.rows T)) := by rw [slot_eq, start_len]; omega
      rw [stream_none (step_head g _ _ o5) o5 (xs := []) _ (fun i hi => absurd hi (by simp))]
      · rfl
      · intro h3
        obtain ⟨y, hy⟩ := fits_mem c1 h3
        exact jump_miss (by omega) (by omega) y hy

/-! ## The parser of tails without fuel -/

variable {S : Reader}

theorem word_congr (B : Pat) (o : ℕ) : ∀ (n : ℕ) (xs : List ℕ) (V : Pat), (∀ Q : Pat, Q.length ≤ V.length → R Q = S Q) → wordD R B o n xs V = wordD S B o n xs V := by
  intro n
  induction n with
  | zero => intro xs V _; cases V <;> rfl
  | succ n ih =>
    intro xs V h
    cases V with
    | nil => rfl
    | cons r V =>
      rw [wordD, wordD]
      cases linkAt o xs r with
      | some i => dsimp only; rw [ih _ _ fun Q hQ => h Q (by rw [List.length_cons]; omega)]
      | none =>
        dsimp only
        split
        swap; · rfl
        rw [h _ (by rw [rename, List.length_map, List.length_take, List.length_drop]; omega)]
        congr 1
        funext p
        rw [ih _ _ fun Q hQ => h Q (by rw [List.length_drop, List.length_drop] at hQ; omega)]

theorem move_congr (B : Pat) (U : Pat) (h : ∀ Q : Pat, Q.length < U.length → R Q = S Q) : moveD B R U = moveD B S U := by
  unfold moveD
  refine findSome_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  dsimp only
  split
  swap; · rfl
  rw [h _ (by rw [List.length_take]; omega)]
  congr 1
  funext p
  set F := U.take i ++ (extendBase B (4 + i) ++ atBlock (U.take i) (4 + i) (4 + i + (extendBase B (4 + i)).length))
  have lF : 0 < F.length := by simp [F, atBlock, extendBy, pairAt]
  rw [h _ (by rw [rename, List.length_map, List.length_take, List.length_drop]; omega)]
  congr 1
  funext q
  rw [word_congr _ _ _ _ _ fun Q hQ => h Q (by rw [List.length_drop, List.length_drop] at hQ; omega)]

theorem next_len (T : ℕ → Pat) : (nextBase T 5).length = (T 5).length + 6 := by rw [nextBase_eq, large_length]

theorem Base.next (g : Base T) : Base (nextBase T) := by rw [nextBase_eq]; exact clean_large g

theorem descend_stable : ∀ (n m : ℕ) {T : ℕ → Pat} (_ : Base T) (P : Pat), P.length ≤ (T 5).length + 18 + n → P.length ≤ (T 5).length + 18 + m →
    descend n T P = descend m T P := by
  intro n
  induction n with
  | zero =>
    intro m T _ P h _
    cases m with
    | zero => rfl
    | succ m => rw [descend, descend, if_neg (c := _ ∧ _) (by omega)]
  | succ n ih =>
    intro m T g P h k
    cases m with
    | zero => rw [descend, descend, if_neg (c := _ ∧ _) (by omega)]
    | succ m =>
      rw [descend, descend, ih m g.next P (by rw [next_len]; omega) (by rw [next_len]; omega), move_eq g (descend_sound n T), move_eq g (descend_sound m T),
        move_congr (S := descend m T) (T 5) P fun Q hQ => ih m g Q (by omega) (by omega)]

/-- **The parser of tails as an equation without fuel**, with the reader of words that does not search. -/
theorem tail_step (g : Base T) (P : Pat) :
    readRows T P = if P = factorRows then some .seed
      else if P.take 5 = factorRows ∧ (T 5).length + 19 ≤ P.length then moveD (T 5) (readRows T) P <|> (readRows (nextBase T) P).map Mixed.raise
      else none := by
  have e := descend_stable (P.length - ((T 5).length + 18)) (P.length - ((T 5).length + 18) + 1) g P (by omega) (by omega)
  rw [readRows, e, descend]
  split
  · rfl
  split
  swap; · rfl
  rw [move_eq g (descend_sound _ T), move_congr (S := readRows T) (T 5) P fun Q hQ => descend_stable _ _ g Q (by omega) (by omega)]
  congr 2
  funext _
  congr 1
  exact descend_stable _ _ g.next P (by rw [next_len]; omega) (by omega)

end LogicUnity.CrossRepo.RoadMixedFast
