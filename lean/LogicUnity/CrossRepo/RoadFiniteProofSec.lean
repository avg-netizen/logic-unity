import LogicUnity.CrossRepo.RoadFiniteProofAudOrder

/-!
# FINITE PROOF, second reading: recursive predicates, and a fold in place of a nested recursion

Four small things that the paper proof (`lanes/main/agents-2026-12-23/finite-proof-second/PROOF.md`) needs in a form that can be read on number codes.

* `ex`, `am`: Boolean tests for the trees that occur in shapes. The relations `ExpSubterm`, `ShapeSubterm` of `GeminiFiniteProofL2` are not visibly recursive: one has a
  premise "for every stage", and its clause for a move says "there is a source with this shape". Here the monotonicity of the values (b*) is proved for the tests alone, with no
  source in the statement.
* `process_fold`: the elimination of a link, a recursion that feeds its own value back as an argument, is a fold over the list of the items of the script.
* `powerWord_length`: the length of the word of a notation is at most (c+1)^s, c the largest coefficient and s the number of terms, hereditarily.
* `unjump_le`, `unshift_le`: the renamings of the parser do not raise a letter.
-/

namespace LogicUnity.CrossRepo.RoadFiniteProof.Sec

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.BOPath.Above.Words
open LogicUnity.CrossRepo.PointerCover
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Script
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.RoadFiniteProof.Aud
open GeminiFiniteProofL2

/-! ### The trees that occur in shapes, as Boolean tests -/

/-- The value of the tree is not empty. -/
def lv : Four → Bool
  | .atom p => p == 1 || p == 2
  | .branch j x y z => if j = 0 then lv x || lv y else if j = 1 then lv x else if j = 2 then true else lv z

def isZ : Four → Bool
  | .atom p => p == 0
  | .branch .. => false

/-- Exponent trees. -/
def ex : Four → Bool
  | .atom p => p == 0 || p == 1
  | .branch j x y z => if j = 0 then ex x && ex y && isZ z else if j = 1 then ex x && ex y && lv x && isZ z else false

/-- `am true`: trees of sources. `am false`: amounts. -/
def am : Bool → Four → Bool
  | t, .atom p => if t then p == 2 else p == 0 || p == 1 || p == 2
  | t, .branch j x y z =>
    if j = 0 then !t && am false x && am false y && isZ z
    else if j = 1 then !t && am false x && ex y && lv x && isZ z
    else if j = 2 then am true x && am true y && am false z
    else isZ x && isZ y && am true z

theorem isZ_iff {x : Four} : isZ x = true ↔ x = .atom 0 := by
  cases x <;> simp [isZ]

theorem lv_iff (x : Four) (n : ℕ) : lv x = true ↔ valN n x ≠ [] := by
  induction x generalizing n with
  | atom p => revert p; intro p; fin_cases p <;> simp [lv, valN]
  | branch j x y z a b c =>
    simp only [lv, valN]
    split
    · rw [Bool.or_eq_true, a n, b n, ne_eq, ne_eq, ne_eq, add_nil]; tauto
    split
    · rw [a n, ne_eq, ne_eq, mulPow_nil]
    split
    · simp
    · exact c (n + 1)

/-- The value of the tree of a source is one term with exponent 0. -/
theorem tree_value (x : Four) (h : am true x = true) (n : ℕ) : valN n x = [(some (headExpr (valN n x)), 0)] := by
  induction x generalizing n with
  | atom p => simp only [am, if_true, beq_iff_eq] at h; subst h; rfl
  | branch j x y z a b c =>
    simp only [am, valN] at h ⊢
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i h0 h1
    simp only [h0, h1, ↓reduceIte]
    split at h
    · rename_i h2; simp only [h2, ↓reduceIte]; rfl
    · rename_i h2; simp only [h2, ↓reduceIte]
      simp only [Bool.and_eq_true] at h
      exact c h.2 (n + 1)

theorem ex_sub {x : Four} (h : ex x = true) : ExpSubterm x := by
  induction x with
  | atom p =>
    simp only [ex, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    exacts [.atom0, .atom1]
  | branch j x y z a b c =>
    simp only [ex] at h
    split at h
    · simp only [Bool.and_eq_true, isZ_iff] at h
      subst_vars; obtain ⟨⟨u, v⟩, rfl⟩ := h
      exact .sum (a u) (b v)
    split at h
    · simp only [Bool.and_eq_true, isZ_iff] at h
      subst_vars; obtain ⟨⟨⟨u, v⟩, w⟩, rfl⟩ := h
      refine .mul (a u) (b v) (lt_of_le_of_ne (nonote_zero_le _) fun k => ?_)
      exact (lv_iff x 0).mp w ((expSubterm_pureBound (a u) 0).2.mpr k.symm)
    · cases h

theorem ex_am {x : Four} (h : ex x = true) : am false x = true := by
  induction x with
  | atom p => fin_cases p <;> simp_all [ex, am]
  | branch j x y z a b c =>
    simp only [ex, am] at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h; simp_all
    split at h
    · simp only [Bool.and_eq_true] at h; simp_all
    · cases h

theorem four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp

section clauses
variable (n : ℕ) (x y z : Four) (t : Bool)
theorem val0 : valN n (.branch 0 x y z) = cnfAdd (valN n x) (valN n y) := rfl
theorem val1 : valN n (.branch 1 x y z) = cnfMulPow (valN n x) (ordFour y) := rfl
theorem val2 : valN n (.branch 2 x y z) = [(some (.move n (headExpr (valN n x)) (headExpr (valN n y)) (valN n z)), 0)] := rfl
theorem val3 : valN n (.branch 3 x y z) = valN (n + 1) z := rfl
theorem am0 : am t (.branch 0 x y z) = true ↔ t = false ∧ am false x = true ∧ am false y = true ∧ z = .atom 0 := by
  change (!t && am false x && am false y && isZ z) = true ↔ _
  simp only [Bool.and_eq_true, isZ_iff, Bool.not_eq_true', and_assoc]
theorem am1 : am t (.branch 1 x y z) = true ↔ t = false ∧ am false x = true ∧ ex y = true ∧ lv x = true ∧ z = .atom 0 := by
  change (!t && am false x && ex y && lv x && isZ z) = true ↔ _
  simp only [Bool.and_eq_true, isZ_iff, Bool.not_eq_true', and_assoc]
theorem am2 : am t (.branch 2 x y z) = true ↔ am true x = true ∧ am true y = true ∧ am false z = true := by
  change (am true x && am true y && am false z) = true ↔ _
  simp only [Bool.and_eq_true, and_assoc]
theorem am3 : am t (.branch 3 x y z) = true ↔ x = .atom 0 ∧ y = .atom 0 ∧ am true z = true := by
  change (isZ x && isZ y && am true z) = true ↔ _
  simp only [Bool.and_eq_true, isZ_iff, and_assoc]
end clauses

/-- The tree of a source is also an amount. -/
theorem am_tree {x : Four} (h : am true x = true) : am false x = true := by
  cases x with
  | atom p => fin_cases p <;> simp_all [am]
  | branch j x y z =>
    rcases four_cases j with rfl | rfl | rfl | rfl
    · rw [am0] at h; cases h.1
    · rw [am1] at h; cases h.1
    · rw [am2] at h ⊢; exact h
    · rw [am3] at h ⊢; exact h

section
variable (L1 : CmpPreorder)
include L1

theorem am_sorted (x : Four) (t : Bool) (h : am t x = true) (n : ℕ) : ChainSorted (valN n x) := by
  induction x generalizing t n with
  | atom p => fin_cases p <;> trivial
  | branch j x y z a b c =>
    rcases four_cases j with rfl | rfl | rfl | rfl
    · rw [am0] at h; exact cnfAdd_sorted L1 (a _ h.2.1 n) (b _ h.2.2.1 n)
    · rw [am1] at h; exact cnfMulPow_sorted (a _ h.2.1 n) _
    · trivial
    · rw [am3] at h; exact c _ h.2.2 (n + 1)

/-- (7) on trees: the value does not go down when the stage goes up. -/
theorem stage_mono (x : Four) (t : Bool) (h : am t x = true) (n : ℕ) : cmpCnf (valN n x) (valN (n + 1) x) ≠ .gt := by
  induction x generalizing t n with
  | atom p => simp only [valN]; rw [L1.cmpCnf_refl]; decide
  | branch j x y z a b c =>
    rcases four_cases j with rfl | rfl | rfl | rfl
    · rw [am0] at h; rw [val0, val0]
      exact cnfAdd_mono L1 (am_sorted L1 y _ h.2.2.1 n) (a _ h.2.1 n) (b _ h.2.2.1 n)
    · rw [am1] at h; rw [val1, val1]
      exact cnfMulPow_mono (a _ h.2.1 n) (le_refl _)
    · rw [am2] at h
      have p := a _ h.1 n; have q := b _ h.2.1 n
      rw [tree_value x h.1 n, tree_value x h.1 (n + 1), CmpPreorder.cmpCnf_singleton_some] at p
      rw [tree_value y h.2.1 n, tree_value y h.2.1 (n + 1), CmpPreorder.cmpCnf_singleton_some] at q
      rw [val2, val2, CmpPreorder.cmpCnf_singleton_some]
      exact L1.cmpExpr_move_mono (Nat.le_succ n) p q (c _ h.2.2 n)
    · rw [am3] at h; exact c _ h.2.2 (n + 1)

/-- **(b\*) with recursive hypotheses**: the value is monotone under the embedding on the trees that pass the tests. No source occurs in the statement. -/
theorem emb_mono {x y : Four} (e : Four.Emb x y) : ∀ (s t : Bool), am s x = true → am t y = true → ∀ n, cmpCnf (valN n x) (valN n y) ≠ .gt := by
  have nil_le : ∀ {x : Four} (n : ℕ) (y : Four), Four.Emb x (.atom 0) → cmpCnf (valN n x) (valN n y) ≠ .gt := by
    intro x n y e
    rw [emb_atom0 e]
    change cmpCnf [] _ ≠ _
    cases valN n y <;> simp
  induction e with
  | atom p => intro _ _ _ _ n; rw [L1.cmpCnf_refl]; decide
  | @match3 j x y z a b c _ e2 _ i1 i2 i3 =>
    intro s t h k n
    rcases four_cases j with rfl | rfl | rfl | rfl
    · rw [am0] at h k; rw [val0, val0]
      exact cnfAdd_mono L1 (am_sorted L1 y _ h.2.2.1 n) (i1 _ _ h.2.1 k.2.1 n) (i2 _ _ h.2.2.1 k.2.2.1 n)
    · rw [am1] at h k; rw [val1, val1]
      exact cnfMulPow_mono (i1 _ _ h.2.1 k.2.1 n) (ordFour_mono (ex_sub h.2.2.1) (ex_sub k.2.2.1) e2)
    · rw [am2] at h k
      have p := i1 _ _ h.1 k.1 n; have q := i2 _ _ h.2.1 k.2.1 n
      rw [tree_value x h.1 n, tree_value a k.1 n, CmpPreorder.cmpCnf_singleton_some] at p
      rw [tree_value y h.2.1 n, tree_value b k.2.1 n, CmpPreorder.cmpCnf_singleton_some] at q
      rw [val2, val2, CmpPreorder.cmpCnf_singleton_some]
      exact L1.cmpExpr_move_mono (le_refl n) p q (i3 _ _ h.2.2 k.2.2 n)
    · rw [am3] at h k; exact i3 _ _ h.2.2 k.2.2 (n + 1)
  | @one j s a b c e i =>
    intro u t h k n
    rcases four_cases j with rfl | rfl | rfl | rfl
    · rw [am0] at k; exact L1.cmpCnf_trans_le (i _ _ h k.2.1 n) (cnfAdd_le_left L1 _ _)
    · rw [am1] at k; exact L1.cmpCnf_trans_le (i _ _ h k.2.1 n) (cnfMulPow_le L1 _ _)
    · rw [am2] at k
      refine L1.cmpCnf_trans_le (i _ _ h k.1 n) ?_
      have v := tree_value a k.1 n
      rw [val2, v, CmpPreorder.cmpCnf_singleton_some, ← v, L1.move_p_lt]; decide
    · rw [am3] at k; exact nil_le _ _ (k.1 ▸ e)
  | @two j s a b c e i =>
    intro u t h k n
    rcases four_cases j with rfl | rfl | rfl | rfl
    · rw [am0] at k; exact L1.cmpCnf_trans_le (i _ _ h k.2.2.1 n) (cnfAdd_le_right L1 (am_sorted L1 b _ k.2.2.1 n))
    · rw [am1] at k
      exact L1.cmpCnf_trans_le (i _ _ h (ex_am k.2.2.1) n) (pureBound_le_cnfMulPow ((lv_iff a n).mp k.2.2.2.1) (expSubterm_pureBound (ex_sub k.2.2.1) n))
    · rw [am2] at k
      refine L1.cmpCnf_trans_le (i _ _ h k.2.1 n) ?_
      have v := tree_value b k.2.1 n
      rw [val2, v, CmpPreorder.cmpCnf_singleton_some, ← v]
      exact L1.move_q_le n _ _ _
    · rw [am3] at k; exact nil_le _ _ (k.2.1 ▸ e)
  | @three j s a b c e i =>
    intro u t h k n
    rcases four_cases j with rfl | rfl | rfl | rfl
    · rw [am0] at k; exact nil_le _ _ (k.2.2.2 ▸ e)
    · rw [am1] at k; exact nil_le _ _ (k.2.2.2.2 ▸ e)
    · rw [am2] at k; exact L1.cmpCnf_trans_le (i _ _ h k.2.2 n) (L1.move_c_le n _ _ _)
    · rw [am3] at k; exact L1.cmpCnf_trans_le (i _ _ h k.2.2 n) (stage_mono L1 c _ k.2.2 n)
end

/-! ### The shape of a source passes the test -/

theorem exp_ex (a : Four) (t : Script) : ex (Four.plug (expand a (fun _ => (1, a)) t)) = true := by
  induction t with
  | nil => rfl
  | say p => rfl
  | seq s t u v =>
    simp only [expand, Four.plug, Fin.castSucc_zero, ex, ↓reduceIte, u, v]; rfl
  | loop s t u v =>
    cases l : s.live with
    | false => simp [expand, l, Four.plug, ex]
    | true =>
      have k := ((plug_expand_exp a s).2.2 0)
      have w : lv (Four.plug (expand a (fun _ => (1, a)) s)) = true := by
        rw [lv_iff _ 0, k]; exact (scriptToCnf_ne_nil_iff 0 Fin.elim0 s).mpr l
      simp only [expand, l, ↓reduceIte, Four.plug]
      change ex (.branch 1 _ _ (.atom 0)) = true
      simp [ex, u, v, w, isZ]

theorem shape_am (p : Mixed) : am true p.shape = true := by
  induction p with
  | seed => rfl
  | raise t h => simp [Mixed.shape, am, isZ, h]
  | move p q d kids w a b c =>
    have key : ∀ s : Script, am false (Four.plug (expand (Diagram.fill (.atom 0) (fun i => (kids i).shape) 0) (symbols d (Diagram.fill (.atom 0) (fun i => (kids i).shape))) s)) = true := by
      intro s
      induction s with
      | nil => rfl
      | say p =>
        simp only [expand, symbols, Diagram.fill]
        by_cases hp : p < d
        · have k := c ⟨p, hp⟩
          simp only [hp, ↓reduceIte, ↓reduceDIte, Four.plug, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          exact am_tree k
        · simp only [hp, ↓reduceIte, Four.plug, show (1 : Fin 3) ≠ 0 by decide]; rfl
      | seq s t u v =>
        simp only [expand, Four.plug, Fin.castSucc_zero, am, ↓reduceIte, u, v]; rfl
      | loop s t u _ =>
        cases l : s.live with
        | false => simp [expand, l, Four.plug, am]
        | true =>
          have k := (plug_expand_symbols d kids (fun i => (shape_correspondence _).1) (fun i => (shape_correspondence _).2) (Diagram.fill (.atom 0) (fun i => (kids i).shape) 0) s).2 0
          have w : lv (Four.plug (expand (Diagram.fill (.atom 0) (fun i => (kids i).shape) 0) (symbols d (Diagram.fill (.atom 0) (fun i => (kids i).shape))) s)) = true := by
            rw [lv_iff _ 0, k]; exact (scriptToCnf_ne_nil_iff d _ s).mpr l
          simp only [expand, l, ↓reduceIte, Four.plug]
          change am false (.branch 1 _ _ (.atom 0)) = true
          simp [am, u, exp_ex, w, isZ]
    have k := key (Script.read d w)
    simp only [Mixed.shape, am, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte, a, b, Bool.and_self, Bool.true_and]
    exact k

/-- The covering of sources is monotone for the comparison, through the tests. -/
theorem cover_mono {p q : Mixed} (h : Mixed.Cover p q) (n : ℕ) : cmpExpr (p.toExpr n) (q.toExpr n) ≠ .gt := by
  have k := emb_mono GeminiFiniteProofWired.cmpPreorder h true true (shape_am p) (shape_am q) n
  rwa [(shape_correspondence p).2 n, (shape_correspondence q).2 n, CmpPreorder.cmpCnf_singleton_some] at k

/-! ### Elimination of a link as a fold -/

/-- The items of a script, from left to right: letters, and loops with a live exponent. A loop with a dead exponent is replaced by its body. -/
def items : Script → List Script
  | .nil => []
  | .say p => [.say p]
  | .seq s t => items s ++ items t
  | .loop s a => if a.live then [.loop s a] else items s

/-- One step; it contains no recursion except `select` and `live`. -/
def step (i : ℕ) (x : Script) : Script → Script
  | .say p => if p = i then .loop x (.say 0) else .seq x (.say p)
  | .loop s a => if (select i true s).live then .loop (.seq x (select i false s)) (.loop (select i true s) a) else .seq x (.loop (select i false s) a)
  | _ => x

theorem process_fold (i : ℕ) (x t : Script) : process i x t = (items t).foldl (step i) x := by
  induction t generalizing x with
  | nil => rfl
  | say p => rfl
  | seq s t u v => rw [process, items, List.foldl_append, u, v]
  | loop s a u _ =>
    simp only [process, items]
    split
    · rfl
    · exact u x

/-! ### The length of the word of a notation -/

/-- Number of terms, hereditarily. -/
def terms : ONote → ℕ
  | .zero => 0
  | .oadd a _ b => terms a + terms b + 1

/-- Largest coefficient, hereditarily. -/
def top : ONote → ℕ
  | .zero => 0
  | .oadd a k b => max k.val (max (top a) (top b))

theorem copies_length (w : RawPointerWords.Word) (n : ℕ) : (Mixed.Normal.copies w n).length = n * w.length := by
  induction n with
  | zero => simp [Mixed.Normal.copies]
  | succ n h => simp only [Mixed.Normal.copies, PointerCover.join, List.length_append, List.length_map, h]; ring

theorem powerWord_length (o : ONote) : (powerWord o).length + 1 ≤ (top o + 1) ^ terms o := by
  induction o with
  | zero => simp [powerWord, terms]
  | oadd a k b u v =>
    have e : (powerWord (.oadd a k b)).length = k.val * ((powerWord a).length + 1) + (powerWord b).length := by
      simp only [powerWord, PointerCover.join, List.length_append, List.length_map, copies_length, List.length_cons, rise_len]
    rw [e, terms, top]
    set c := max k.val (max (top a) (top b)) with hc
    have ka : k.val ≤ c := le_max_left _ _
    have u' : (powerWord a).length + 1 ≤ (c + 1) ^ terms a := u.trans (Nat.pow_le_pow_left (by omega) _)
    have v' : (powerWord b).length + 1 ≤ (c + 1) ^ terms b := v.trans (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ, pow_add]
    generalize (c + 1) ^ terms a = X at u' ⊢
    generalize (c + 1) ^ terms b = Y at v' ⊢
    have hX : 1 ≤ X := by omega
    have hY : 1 ≤ Y := by omega
    calc k.val * ((powerWord a).length + 1) + (powerWord b).length + 1 ≤ c * X + Y := by
          have := Nat.mul_le_mul ka u'; omega
      _ ≤ c * (X * Y) + X * Y := Nat.add_le_add (Nat.mul_le_mul_left c (Nat.le_mul_of_pos_right X hY)) (Nat.le_mul_of_pos_left Y hX)
      _ = X * Y * (c + 1) := by ring

/-! ### The renamings of the parser -/

theorem unjump_le (n i : ℕ) : Parse.unjump n i ≤ i := by unfold Parse.unjump; split_ifs <;> omega
theorem unshift_le (o n i : ℕ) : Parse.unshift o n i ≤ i := by unfold Parse.unshift; split_ifs <;> omega

#print axioms emb_mono
#print axioms shape_am
#print axioms cover_mono
#print axioms process_fold
#print axioms powerWord_length

end LogicUnity.CrossRepo.RoadFiniteProof.Sec
