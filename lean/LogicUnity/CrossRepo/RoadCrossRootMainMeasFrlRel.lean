import LogicUnity.CrossRepo.RoadCrossRootMainMeasFrlGreedy

/-!
# Relations, tests on names, and the exponent of a letter

* `relf k p q t`: the relations: 0 x < y, 1 x + y = z, 2 x·y = z, 3 indecomposable for sums, 4 indecomposable for products, 5 x = ω, 6 x^m = y. So they are those of
  `MainMeasPcl`, with "x = ω" in the place of "x is a closed letter". `tsf`: the test on names, `relf_tsf`: it is right.
* `Alike t t' S`: the letters t and t' have the same order, the same powers and the same ω on S. `tsf_sub`: **then words in these letters have the same facts.**
* `xp t`: the exponent f of the letter ω^(ω^f) with the name t, as an ordinal: ω^ω·(1 + number of the seed) + the value of the list. `xp_lt`, `xp_pw`: order and powers of
  letters are read from f.
-/

namespace LogicUnity.CrossRepo.MainMeasFrl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nf_iff nlt norm norm_dec norm_of_dec val val_norm val_dl val_inj ltL ltL_iff)
open LogicUnity.CrossRepo.MainMeasSum (Tm val_append)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff nlt_iff)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPcl (rel tsx rel_tsx tri ts6 eqx_on tst_on gx_sub as_sub' let_mem gx_fl add_name mul_name ind_name bs)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- **The relations.** -/
def relf (k : ℕ) (p q t : (times r h).Iter I) : Prop := if k = 5 then p = ptx r h [[fn 0]] else rel r h k p q t

/-- The test on names. -/
def tsf (k : ℕ) (A B C : Tx I) : Prop := if k = 5 then eqx A [[fn 0]] = true else tsx k A B C

instance (k : ℕ) (A B C : Tx I) : Decidable (tsf k A B C) := by unfold tsf; infer_instance

theorem relf_tsf (k : ℕ) (A B C : Tx I) : relf r h k (ptx r h A) (ptx r h B) (ptx r h C) ↔ tsf k A B C := by
  unfold relf tsf
  split_ifs
  · exact (eqx_iff r h _ _).symm
  · exact rel_tsx r h k A B C

end

/-! ### Words in letters -/

section
variable {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

/-- m is a mark and y = x^m, for terms. -/
def Pwn (x m y : Nm I) : Prop := ∃ j, nf m = fn j ∧ nf y = mj j (nf x)

/-- The letters t and t' have the same order and the same powers on S. -/
structure Alike6 (t : ℕ → Nm I) (t' : ℕ → Nm J) (S : ℕ → Prop) : Prop where
  lt : ∀ a b, S a → S b → (nlt (t a) (t b) = true ↔ nlt (t' a) (t' b) = true)
  pw : ∀ a b c, S a → S b → S c → (Pwn (t a) (t b) (t c) ↔ Pwn (t' a) (t' b) (t' c))

/-- **The letters t and t' have the same facts on S.** -/
structure Alike (t : ℕ → Nm I) (t' : ℕ → Nm J) (S : ℕ → Prop) : Prop extends Alike6 t t' S where
  om : ∀ a, S a → (nf (t a) = fn 0 ↔ nf (t' a) = fn 0)

/-- The letters of the word are in S. -/
def Wi (S : ℕ → Prop) (A : Wd) : Prop := ∀ L ∈ A, ∀ b ∈ L, S b

variable {t : ℕ → Nm I} {t' : ℕ → Nm J} {S : ℕ → Prop}

theorem tri_sub {K : Type u} (t : ℕ → Nm K) {A B C : Wd} : (fun i => sub t (if i = 0 then A else if i = 1 then B else C)) = tri (sub t A) (sub t B) (sub t C) := by
  funext i; unfold tri; split_ifs <;> rfl

theorem tst_sub (H : Alike6 t t' S) {k : ℕ} {A B C : Wd} (a : Wi S A) (b : Wi S B) (c : Wi S C) :
    tst (tri (sub t A) (sub t B) (sub t C)) (k, 0, 1, 2) ↔ tst (tri (sub t' A) (sub t' B) (sub t' C)) (k, 0, 1, 2) := by
  have key := tst_tr (τ := t) (τ' := t') (S := S) H.lt (w := fun i => if i = 0 then A else if i = 1 then B else C) (c := (k, 0, 1, 2)) (by
    rintro i (rfl | rfl | rfl)
    exacts [a, b, c])
  rw [tri_sub t, tri_sub t'] at key; exact key

theorem eqx_sub (H : Alike6 t t' S) {A B : Wd} (a : Wi S A) (b : Wi S B) : eqx (sub t A) (sub t B) = true ↔ eqx (sub t' A) (sub t' B) = true :=
  tst_sub (k := 1) (A := []) H (fun _ h => absurd h List.not_mem_nil) a b

theorem mem_sub_fl {K : Type w} {t : ℕ → Nm K} {A : Wd} {x : Nm K} : x ∈ (sub t A).flatten ↔ ∃ L ∈ A, ∃ b ∈ L, t b = x := by
  simp only [MainMeasPrd.sub, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, hx⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hx
    exact ⟨L, hL, b, hb, e⟩
  · rintro ⟨L, hL, b, hb, e⟩
    exact ⟨_, ⟨L, hL, rfl⟩, List.mem_map.mpr ⟨b, hb, e⟩⟩

theorem one_let {b : ℕ} (hb : S b) : Wi S [[b]] := fun L hL c hc => by
  rw [List.mem_singleton.mp hL] at hc; rw [List.mem_singleton.mp hc]; exact hb

/-- Powers of words, in terms of their letters. -/
theorem ts6_iff {K : Type w} [LinearOrder K] {t : ℕ → Nm K} {A B C : Wd} : ts6 (sub t A) (sub t B) (sub t C) ↔ ∃ L ∈ A, ∃ a ∈ L, ∃ M ∈ B, ∃ b ∈ M, ∃ N ∈ C, ∃ c ∈ N,
    eqx (sub t A) (sub t [[a]]) = true ∧ eqx (sub t B) (sub t [[b]]) = true ∧ eqx (sub t C) (sub t [[c]]) = true ∧ Pwn (t a) (t b) (t c) := by
  have p {x m y : Nm K} : (nf m = fn (nf m).2.length ∧ nf y = mj (nf m).2.length (nf x)) ↔ Pwn x m y := by
    constructor
    · rintro ⟨a, b⟩; exact ⟨_, a, b⟩
    · rintro ⟨j, a, b⟩
      have : (nf m).2.length = j := by rw [a, fn_len]
      rw [this]; exact ⟨a, b⟩
  unfold ts6
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, a, b, c, q⟩
    obtain ⟨L, hL, i, hi, rfl⟩ := mem_sub_fl.mp hx
    obtain ⟨M, hM, j, hj, rfl⟩ := mem_sub_fl.mp hy
    obtain ⟨N, hN, k, hk, rfl⟩ := mem_sub_fl.mp hz
    exact ⟨L, hL, i, hi, M, hM, j, hj, N, hN, k, hk, a, b, c, p.mp q⟩
  · rintro ⟨L, hL, i, hi, M, hM, j, hj, N, hN, k, hk, a, b, c, q⟩
    exact ⟨_, mem_sub_fl.mpr ⟨L, hL, i, hi, rfl⟩, _, mem_sub_fl.mpr ⟨M, hM, j, hj, rfl⟩, _, mem_sub_fl.mpr ⟨N, hN, k, hk, rfl⟩, a, b, c, p.mpr q⟩

theorem om_iff {K : Type w} [LinearOrder K] {t : ℕ → Nm K} {A : Wd} : eqx (sub t A) [[fn 0]] = true ↔ ∃ L ∈ A, ∃ a ∈ L, eqx (sub t A) (sub t [[a]]) = true ∧ nf (t a) = fn 0 := by
  have r := isRegular_aleph_one.{0}
  have h := aleph0_lt_aleph_one.{0}
  constructor
  · intro e
    have e := (eqx_iff r h _ _).mp e
    obtain ⟨x, hx, ex⟩ := let_mem r h (A := sub t A) (by rw [e]; exact ⟨indA_one r h _, indM_let r h _⟩)
    obtain ⟨L, hL, a, ha, rfl⟩ := mem_sub_fl.mp hx
    refine ⟨L, hL, a, ha, (eqx_iff r h _ _).mpr ex, (let_eq r h (nf_idem _) (fn_nf 0)).mp ?_⟩
    rw [← ptx_nf, ← ex, e]
  · rintro ⟨L, hL, a, ha, ex, e⟩
    rw [eqx_iff r h] at ex ⊢
    rw [ex]
    change ptx r h [[t a]] = _
    rw [ptx_nf, e]

/-- **All relations but "x = ω" depend only on order and powers of the letters.** -/
theorem tsx_sub (H : Alike6 t t' S) {k : ℕ} (k5 : k ≠ 5) {A B C : Wd} (a : Wi S A) (b : Wi S B) (c : Wi S C) :
    tsx k (sub t A) (sub t B) (sub t C) ↔ tsx k (sub t' A) (sub t' B) (sub t' C) := by
  unfold tsx
  split_ifs
  · exact tst_sub H a b c
  · rw [ts6_iff, ts6_iff]
    refine exists_congr fun L => and_congr_right fun hL => exists_congr fun i => and_congr_right fun hi => ?_
    refine exists_congr fun M => and_congr_right fun hM => exists_congr fun j => and_congr_right fun hj => ?_
    refine exists_congr fun N => and_congr_right fun hN => exists_congr fun l => and_congr_right fun hl => ?_
    exact and_congr (eqx_sub H a (one_let (a L hL i hi))) (and_congr (eqx_sub H b (one_let (b M hM j hj))) (and_congr (eqx_sub H c (one_let (c N hN l hl)))
      (H.pw i j l (a L hL i hi) (b M hM j hj) (c N hN l hl))))

/-- **Words in letters with the same facts have the same facts.** -/
theorem tsf_sub (H : Alike t t' S) (k : ℕ) {A B C : Wd} (a : Wi S A) (b : Wi S B) (c : Wi S C) :
    tsf k (sub t A) (sub t B) (sub t C) ↔ tsf k (sub t' A) (sub t' B) (sub t' C) := by
  unfold tsf
  split_ifs with k5
  · rw [om_iff, om_iff]
    refine exists_congr fun L => and_congr_right fun hL => exists_congr fun i => and_congr_right fun hi => ?_
    exact and_congr (eqx_sub H.toAlike6 a (one_let (a L hL i hi))) (H.om i (a L hL i hi))
  · exact tsx_sub H.toAlike6 k5 a b c

/-- The same for a map of the terms. -/
theorem tsf_gx {G : Nm I → Nm J} {S : Nm I → Prop} (H1 : ∀ a b, S a → S b → (nlt (G a) (G b) = true ↔ nlt a b = true)) (H2 : ∀ a, S a → (nf (G a) = fn 0 ↔ nf a = fn 0))
    (H3 : ∀ a b c, S a → S b → S c → (Pwn (G a) (G b) (G c) ↔ Pwn a b c)) (k : ℕ) {A B C : Tx I} (a : ∀ t ∈ A.flatten, S t) (b : ∀ t ∈ B.flatten, S t)
    (c : ∀ t ∈ C.flatten, S t) : tsf k (gx G A) (gx G B) (gx G C) ↔ tsf k A B C := by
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
  have al : Alike (fun i => G (l.getD i (none, []))) (fun i => l.getD i (none, [])) (fun i => i < l.length) :=
    ⟨⟨fun i j hi hj => H1 _ _ (s i hi) (s j hj), fun i j k hi hj hk => H3 _ _ _ (s i hi) (s j hj) (s k hk)⟩, fun i hi => H2 _ (s i hi)⟩
  have := tsf_sub al k wA wB wC
  rwa [← gx_sub, ← gx_sub, ← gx_sub, eA, eB, eC] at this

end

/-! ### The exponent of a letter -/

theorem val_lt_univ {l l' : List ℕ} : val.{u} l < val l' ↔ val.{v} l < val l' := by
  rw [← val_norm.{u} l, ← val_norm.{u} l', ← val_norm.{v} l, ← val_norm.{v} l', ← ltL_iff (norm_dec l) (norm_dec l'), ← ltL_iff (norm_dec l) (norm_dec l')]

theorem val_eq_iff {l l' : List ℕ} : val.{u} l = val l' ↔ norm l = norm l' :=
  ⟨fun e => val_inj (norm_dec l) (norm_dec l') (by rw [val_norm, val_norm]; exact e), fun e => by rw [← val_norm l, e, val_norm]⟩

theorem val_snoc (l : List ℕ) (j : ℕ) : val.{u} (l ++ [j]) = val l + W j := by rw [val_append, val, val, add_zero]

theorem val_fn (j : ℕ) : val.{u} (List.replicate j 0) = j := by
  induction j with
  | zero => simp [val]
  | succ j ih => rw [List.replicate_succ', val_snoc, ih, W_z, Nat.cast_add, Nat.cast_one]

section
variable {I : Type v} [LinearOrder I] [WellFoundedLT I]

/-- Where the letters with this seed begin. -/
noncomputable def base (o : WithBot I) : Ordinal.{v} := match (o : Option I) with
  | none => 0
  | some i => ω ^ (ω : Ordinal.{v}) * (1 + typein (α := I) (· < ·) i)

/-- **The exponent of a letter.** -/
noncomputable def xp (t : Nm I) : Ordinal.{v} := base (bs t) + val.{v} t.2

theorem xp_none (l : List ℕ) : xp ((none, l) : Nm I) = val l := zero_add _

theorem base_lt {o o' : WithBot I} (l : base o < base o') (a b : List ℕ) : base o + val.{v} a < base o' + val b := by
  have step {c d : Ordinal.{v}} (l : c < d) (x : Ordinal.{v}) (hx : x < ω ^ (ω : Ordinal.{v})) : ω ^ (ω : Ordinal.{v}) * c + x < ω ^ (ω : Ordinal.{v}) * d := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_right (Order.succ_le_of_lt l) _)
    rw [mul_succ]; exact add_lt_add_right hx _
  refine lt_of_lt_of_le ?_ le_self_add
  have key {d : Ordinal.{v}} (o : WithBot I) : ∃ c, base o = ω ^ (ω : Ordinal.{v}) * c := by
    induction o using WithBot.recBotCoe with
    | bot => exact ⟨0, (mul_zero _).symm⟩
    | coe i => exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := key (d := 0) o
  obtain ⟨d, hd⟩ := key (d := 0) o'
  rw [hc, hd] at l ⊢
  exact step (lt_of_mul_lt_mul_left' l) _ (val_dl a)

theorem base_mono {o o' : WithBot I} : base o < base o' ↔ o < o' := by
  have pos (i : I) : base (⊥ : WithBot I) < base (i : WithBot I) := by
    change 0 < ω ^ (ω : Ordinal.{v}) * _
    exact mul_pos (opow_pos _ omega0_pos) (lt_of_lt_of_le one_pos le_self_add)
  induction o using WithBot.recBotCoe with
  | bot => induction o' using WithBot.recBotCoe with
    | bot => exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    | coe j => exact iff_of_true (pos j) (WithBot.bot_lt_coe j)
  | coe i => induction o' using WithBot.recBotCoe with
    | bot => exact iff_of_false (lt_asymm (pos i)) (WithBot.not_lt_bot _)
    | coe j =>
      refine Iff.trans ?_ (WithBot.coe_lt_coe (a := i) (b := j)).symm
      change ω ^ (ω : Ordinal.{v}) * _ < ω ^ (ω : Ordinal.{v}) * _ ↔ _
      rw [mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos), add_lt_add_iff_left, typein_lt_typein]

/-- **The order of letters.** -/
theorem xp_lt (t t' : Nm I) : xp t < xp t' ↔ nlt t t' = true := by
  rw [MainMeasPcl.nlt_lex]
  unfold xp
  rcases lt_trichotomy (bs t) (bs t') with c | c | c
  · exact iff_of_true (base_lt (base_mono.mpr c) _ _) (.inl c)
  · rw [c, add_lt_add_iff_left, val_lt_univ.{v, 0}]
    exact ⟨fun l => .inr ⟨rfl, l⟩, fun l => l.elim (fun l => absurd l (lt_irrefl _)) And.right⟩
  · refine iff_of_false (lt_asymm (base_lt (base_mono.mpr c) _ _)) ?_
    rintro (d | ⟨d, -⟩)
    exacts [lt_asymm c d, c.ne' d]

theorem xp_nf (t : Nm I) : xp (nf t) = xp t := by
  change base (bs t) + val (norm t.2) = _; rw [val_norm]; rfl

theorem xp_eq (t t' : Nm I) : xp t = xp t' ↔ nf t = nf t' := by
  refine ⟨fun e => ?_, fun e => by rw [← xp_nf t, e, xp_nf]⟩
  rcases nlt_tri (nf_idem t) (nf_idem t') with c | c | c
  · rw [← xp_lt, xp_nf, xp_nf] at c; exact absurd e c.ne
  · exact c
  · rw [← xp_lt, xp_nf, xp_nf] at c; exact absurd e c.ne'

theorem xp_fn (j : ℕ) : xp (fn j : Nm I) = j := by rw [fn, xp_none, val_fn]

theorem xp_mark (t : Nm I) (j : ℕ) : xp t = j ↔ nf t = fn j := by rw [← xp_fn (I := I) j, xp_eq, fn_nf]

theorem xp_mj (j : ℕ) (t : Nm I) : xp (mj j t) = xp t + W j := by
  rw [mj, xp_nf]
  change base (bs t) + val (t.2 ++ [j]) = _
  rw [val_snoc, ← add_assoc]; rfl

/-- **Powers of letters.** -/
theorem xp_pw (x m y : Nm I) : Pwn x m y ↔ ∃ j : ℕ, xp m = j ∧ xp y = xp x + W j := by
  refine exists_congr fun j => ?_
  rw [xp_mark]
  refine and_congr_right fun _ => ?_
  rw [← xp_nf x, ← xp_mj, xp_eq, show nf (mj j (nf x)) = mj j (nf x) from nf_idem _]

end

end LogicUnity.CrossRepo.MainMeasFrl
