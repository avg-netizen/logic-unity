import LogicUnity.CrossRepo.RoadCrossRootMainMeasSdsGreedy

/-!
# "The same seed" on points

* `Sm p q`: **the letters p and q have the same seed**, said on points: there is a mark m with p ≤ q^m and q ≤ p^m. `sm_let`: for letters with names this means that the
  names have the same seed, or both none. `sm_seed`: a letter x has a seed iff not `Sm x ω`.
* `rels`: the seven relations of `MainMeasFrl` and, with the number 7, `Sm`. `tss`: the test on names, `rels_tss`: it is right.
* `Alike8`: the letters t and t' have the same facts on S. `tss_sub`, `tss_gx`: then words in these letters have the same facts.
-/

namespace LogicUnity.CrossRepo.MainMeasSds
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt norm val val_norm val_lt)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPcl (bs nlt_lex let_mem as_sub' gx_sub gx_fl)
open LogicUnity.CrossRepo.MainMeasFrl

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- **p and q are letters with the same seed**: each is at most a power of the other by a mark. -/
def Sm (p q : (times r h).Iter I) : Prop := ∃ m y y', PwT r h p m y ∧ PwT r h q m y' ∧ q ≤ y ∧ p ≤ y'

theorem mj_val (j : ℕ) (t : Nm I) : (mj j t).1 = t.1 ∧ val.{0} (mj j t).2 = val t.2 + W j := by
  have := (mj_iff (t := t) (t' := mj j t) (nf_idem _)).mp rfl
  exact ⟨this.1, this.2.symm⟩

/-- **On names it is the same seed.** -/
theorem sm_let (t t' : Nm I) : Sm r h (ptx r h [[t]]) (ptx r h [[t']]) ↔ t.1 = t'.1 := by
  have le {a b : Nm I} : ptx r h [[a]] ≤ ptx r h [[b]] ↔ ¬ (bs b < bs a ∨ (bs b = bs a ∧ val.{0} b.2 < val a.2)) := by
    rw [← not_lt, let_lt, nlt_lex]
  constructor
  · rintro ⟨m, y, y', ⟨x, j, e1, -, rfl⟩, ⟨x', j', e1', -, rfl⟩, l, l'⟩
    have k {a b : Nm I} (e : ptx r h [[a]] = ptx r h [[b]]) : bs a = bs b := by
      rw [ptx_nf r h a, ptx_nf r h b] at e
      have e' : nf a = nf b := (let_eq r h (nf_idem a) (nf_idem b)).mp e
      have : (nf a).1 = (nf b).1 := by rw [e']
      exact this
    have k1 := k e1
    have k2 := k e1'
    have b1 : bs (mj j x) = bs t := (mj_val j x).1.trans k1.symm
    have b2 : bs (mj j' x') = bs t' := (mj_val j' x').1.trans k2.symm
    rw [le, b1] at l
    rw [le, b2] at l'
    have : bs t = bs t' := le_antisymm (not_lt.mp fun c => l' (.inl c)) (not_lt.mp fun c => l (.inl c))
    exact this
  · intro e
    obtain ⟨j, h1, h2⟩ : ∃ j, val.{0} t.2 < W j ∧ val.{0} t'.2 < W j := by
      have ex (l : List ℕ) : ∃ k, ∀ j ∈ l, j < k := ⟨l.sum + 1, fun j hj => Nat.lt_succ_of_le (List.le_sum_of_mem hj)⟩
      obtain ⟨k, hk⟩ := ex (t.2 ++ t'.2)
      exact ⟨k, val_lt fun j hj => hk j (List.mem_append_left _ hj), val_lt fun j hj => hk j (List.mem_append_right _ hj)⟩
    refine ⟨ptx r h [[fn j]], ptx r h [[mj j t]], ptx r h [[mj j t']], ⟨t, j, rfl, rfl, rfl⟩, ⟨t', j, rfl, rfl, rfl⟩, le.mpr ?_, le.mpr ?_⟩
    · rintro (c | ⟨-, c⟩)
      · exact absurd c (by rw [show bs (mj j t) = bs t from (mj_val j t).1, show bs t = bs t' from e]; exact lt_irrefl _)
      · rw [(mj_val j t).2] at c; exact lt_asymm c (h2.trans_le le_add_self)
    · rintro (c | ⟨-, c⟩)
      · exact absurd c (by rw [show bs (mj j t') = bs t' from (mj_val j t').1, show bs t = bs t' from e]; exact lt_irrefl _)
      · rw [(mj_val j t').2] at c; exact lt_asymm c (h1.trans_le le_add_self)

theorem sm_is {p q : (times r h).Iter I} (H : Sm r h p q) : (IndA r h p ∧ IndM r h p) ∧ IndA r h q ∧ IndM r h q := by
  obtain ⟨m, y, y', ⟨x, j, rfl, -, -⟩, ⟨x', j', rfl, -, -⟩, -, -⟩ := H
  exact ⟨⟨indA_one r h _, indM_let r h _⟩, indA_one r h _, indM_let r h _⟩

/-- **A letter has a seed iff it has not the same seed as ω.** -/
theorem sm_seed (t : Nm I) : t.1.isSome ↔ ¬ Sm r h (ptx r h [[t]]) (ptx r h [[fn 0]]) := by
  rw [sm_let]
  obtain ⟨_ | i, l⟩ := t
  · exact iff_of_false (by simp) (fun h => h rfl)
  · exact iff_of_true rfl (Option.some_ne_none i)

/-- **The eight relations.** -/
def rels (k : ℕ) (p q t : (times r h).Iter I) : Prop := if k = 7 then Sm r h p q else relf r h k p q t

/-- The test of "same seed" on names. -/
def ts7 (A B : Tx I) : Prop := ∃ t ∈ A.flatten, ∃ t' ∈ B.flatten, eqx A [[t]] = true ∧ eqx B [[t']] = true ∧ t.1 = t'.1

instance (A B : Tx I) : Decidable (ts7 A B) := by unfold ts7; infer_instance

/-- The test of the eight relations on names. -/
def tss (k : ℕ) (A B C : Tx I) : Prop := if k = 7 then ts7 A B else tsf k A B C

instance (k : ℕ) (A B C : Tx I) : Decidable (tss k A B C) := by unfold tss; infer_instance

theorem rels_tss (k : ℕ) (A B C : Tx I) : rels r h k (ptx r h A) (ptx r h B) (ptx r h C) ↔ tss k A B C := by
  unfold rels tss
  split_ifs
  · constructor
    · intro H
      obtain ⟨a, b⟩ := sm_is r h H
      obtain ⟨t, ht, e⟩ := let_mem r h a
      obtain ⟨t', ht', e'⟩ := let_mem r h b
      rw [e, e', sm_let] at H
      exact ⟨t, ht, t', ht', (eqx_iff r h _ _).mpr e, (eqx_iff r h _ _).mpr e', H⟩
    · rintro ⟨t, -, t', -, e, e', H⟩
      rw [(eqx_iff r h _ _).mp e, (eqx_iff r h _ _).mp e', sm_let]; exact H
  · exact relf_tsf r h k A B C

theorem rels_relf {k : ℕ} (k7 : k ≠ 7) (p q t : (times r h).Iter I) : rels r h k p q t ↔ relf r h k p q t := by unfold rels; rw [if_neg k7]

end

/-! ### Words in letters -/

section
variable {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

/-- **The letters t and t' have the same facts on S**, seeds included. -/
structure Alike8 (t : ℕ → Nm I) (t' : ℕ → Nm J) (S : ℕ → Prop) : Prop extends Alike t t' S where
  sd : ∀ a b, S a → S b → ((t a).1 = (t b).1 ↔ (t' a).1 = (t' b).1)

variable {t : ℕ → Nm I} {t' : ℕ → Nm J} {S : ℕ → Prop}

theorem ts7_iff {K : Type w} [LinearOrder K] {t : ℕ → Nm K} {A B : Wd} : ts7 (sub t A) (sub t B) ↔ ∃ L ∈ A, ∃ a ∈ L, ∃ M ∈ B, ∃ b ∈ M,
    eqx (sub t A) (sub t [[a]]) = true ∧ eqx (sub t B) (sub t [[b]]) = true ∧ (t a).1 = (t b).1 := by
  constructor
  · rintro ⟨x, hx, y, hy, a, b, q⟩
    obtain ⟨L, hL, i, hi, rfl⟩ := mem_sub_fl.mp hx
    obtain ⟨M, hM, j, hj, rfl⟩ := mem_sub_fl.mp hy
    exact ⟨L, hL, i, hi, M, hM, j, hj, a, b, q⟩
  · rintro ⟨L, hL, i, hi, M, hM, j, hj, a, b, q⟩
    exact ⟨_, mem_sub_fl.mpr ⟨L, hL, i, hi, rfl⟩, _, mem_sub_fl.mpr ⟨M, hM, j, hj, rfl⟩, a, b, q⟩

/-- **Words in letters with the same facts have the same facts.** -/
theorem tss_sub (H : Alike8 t t' S) (k : ℕ) {A B C : Wd} (a : Wi S A) (b : Wi S B) (c : Wi S C) :
    tss k (sub t A) (sub t B) (sub t C) ↔ tss k (sub t' A) (sub t' B) (sub t' C) := by
  unfold tss
  split_ifs
  · rw [ts7_iff, ts7_iff]
    refine exists_congr fun L => and_congr_right fun hL => exists_congr fun i => and_congr_right fun hi => ?_
    refine exists_congr fun M => and_congr_right fun hM => exists_congr fun j => and_congr_right fun hj => ?_
    exact and_congr (eqx_sub H.toAlike6 a (one_let (a L hL i hi))) (and_congr (eqx_sub H.toAlike6 b (one_let (b M hM j hj)))
      (H.sd i j (a L hL i hi) (b M hM j hj)))
  · exact tsf_sub H.toAlike k a b c

/-- The same for a map of the terms. -/
theorem tss_gx {G : Nm I → Nm J} {S : Nm I → Prop} (H1 : ∀ a b, S a → S b → (nlt (G a) (G b) = true ↔ nlt a b = true)) (H2 : ∀ a, S a → (nf (G a) = fn 0 ↔ nf a = fn 0))
    (H3 : ∀ a b c, S a → S b → S c → (Pwn (G a) (G b) (G c) ↔ Pwn a b c)) (H4 : ∀ a b, S a → S b → ((G a).1 = (G b).1 ↔ a.1 = b.1)) (k : ℕ) {A B C : Tx I}
    (a : ∀ t ∈ A.flatten, S t) (b : ∀ t ∈ B.flatten, S t) (c : ∀ t ∈ C.flatten, S t) : tss k (gx G A) (gx G B) (gx G C) ↔ tss k A B C := by
  let l := A.flatten ++ (B.flatten ++ C.flatten)
  have hl : ∀ t ∈ l, S t := fun t ht => by
    rcases List.mem_append.mp ht with ht | ht
    · exact a t ht
    · exact (List.mem_append.mp ht).elim (b t) (c t)
  obtain ⟨A', eA, wA⟩ := as_sub' A l (List.subset_append_left _ _)
  obtain ⟨B', eB, wB⟩ := as_sub' B l ((List.subset_append_left _ _).trans (List.subset_append_right _ _))
  obtain ⟨C', eC, wC⟩ := as_sub' C l ((List.subset_append_right _ _).trans (List.subset_append_right _ _))
  have s (i : ℕ) (hi : i < l.length) : S (l.getD i (none, [])) := by
    rw [List.getD_eq_getElem _ _ hi]; exact hl _ (List.getElem_mem hi)
  have al : Alike8 (fun i => G (l.getD i (none, []))) (fun i => l.getD i (none, [])) (fun i => i < l.length) :=
    ⟨⟨⟨fun i j hi hj => H1 _ _ (s i hi) (s j hj), fun i j k hi hj hk => H3 _ _ _ (s i hi) (s j hj) (s k hk)⟩, fun i hi => H2 _ (s i hi)⟩,
      fun i j hi hj => H4 _ _ (s i hi) (s j hj)⟩
  have := tss_sub al k wA wB wC
  rwa [← gx_sub, ← gx_sub, ← gx_sub, eA, eB, eC] at this

/-- **The maps `kp` of letters keep "same seed".** -/
theorem kp_tss {e : I → J} {u : I → List ℕ} (H : StrictMono e) (k : ℕ) (A B C : Tx I) : tss k (gx (kp e u) A) (gx (kp e u) B) (gx (kp e u) C) ↔ tss k A B C := by
  refine tss_gx (S := fun _ => True) (fun a b _ _ => kp_nlt H a b) (fun a _ => kp_mark a 0) (fun a b c _ _ _ => kp_pwn H.injective a b c) (fun a b _ _ => ?_) k
    (fun _ _ => trivial) (fun _ _ => trivial) fun _ _ => trivial
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b
  · exact iff_of_true rfl rfl
  · exact iff_of_false (Option.some_ne_none _).symm (Option.some_ne_none _).symm
  · exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)
  · change some (e i) = some (e j) ↔ some i = some j
    rw [Option.some_inj, Option.some_inj, H.injective.eq_iff]

end

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

/-- **The maps `Move` keep all eight relations, true and false.** -/
theorem move_rels {g : (times r h).Iter I → (times r' h').Iter J} (H : Move r h r' h' g) (k : ℕ) (p q t : (times r h).Iter I) :
    rels r' h' k (g p) (g q) (g t) ↔ rels r h k p q t := by
  obtain ⟨e, u, m, H⟩ := H
  obtain ⟨A, rfl⟩ := ptx_onto r h p
  obtain ⟨B, rfl⟩ := ptx_onto r h q
  obtain ⟨C, rfl⟩ := ptx_onto r h t
  rw [H, H, H, rels_tss, rels_tss]; exact kp_tss m k A B C

end

end LogicUnity.CrossRepo.MainMeasSds
