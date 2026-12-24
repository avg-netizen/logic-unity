import LogicUnity.CrossRepo.RoadCrossRootMainMeasFrlMaps

/-!
# Without a sign for ω there are no least copies

The relations are those of `MainMeasPcl` without "closed letter": order, sum, product, two kinds of indecomposable points, powers by marks.

* `no_least`: for any two seeds the closed set {0, 1, ω, κ_i, κ_j} has **no least copy**, in any world: the exponents (0, 2, 4) and (1, 2, 3) give copies, and a copy
  below both would have the exponents (0, 2, 3); but 3 = 2 + 1 is a power.
* `not_closed_copy`: the copies of a closed set are not all closed: {0, 1, ω, κ^ω} is a copy of {0, 1, ω, κ}.
* `move_not_shift`: κ ↦ κ^ω carries copies to copies, and is not a renaming of the seeds.
-/

namespace LogicUnity.CrossRepo.MainMeasFrl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nf_iff nlt norm norm_dec norm_of_dec val val_norm)
open LogicUnity.CrossRepo.MainMeasSum (Tm val_append nrm)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPcl hiding Iso Is

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Sets of letters -/

/-- The words of 0, 1 and the letters from the place 2 on. -/
def w5 (a : ℕ) : Wd := if a = 0 then [] else if a = 1 then [[]] else [[a]]

theorem w5_let {a : ℕ} (l : 2 ≤ a) : w5 a = [[a]] := by rw [w5, if_neg (by omega), if_neg (by omega)]

/-- The places of the letters. -/
def S5 (n a : ℕ) : Prop := 2 ≤ a ∧ a < n

theorem w5_wi {n a : ℕ} (l : a < n) : Wi (S5 n) (w5 a) := by
  unfold w5
  split_ifs with h0 h1
  · exact fun L hL => absurd hL List.not_mem_nil
  · exact fun L hL b hb => by rw [List.mem_singleton.mp hL] at hb; exact absurd hb List.not_mem_nil
  · exact one_let ⟨by omega, l⟩

section
variable {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

/-- The letters are normal and in increasing order. -/
structure Up (t : ℕ → Nm I) (n : ℕ) : Prop where
  nf : ∀ a, S5 n a → nf (t a) = t a
  lt : ∀ a b, S5 n a → S5 n b → a < b → nlt (t a) (t b) = true

theorem Up.iff {t : ℕ → Nm I} {n : ℕ} (H : Up t n) (a b : ℕ) (ha : S5 n a) (hb : S5 n b) : nlt (t a) (t b) = true ↔ a < b := by
  refine ⟨fun l => ?_, H.lt a b ha hb⟩
  by_contra c
  rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | rfl
  · have := H.lt b a hb ha c
    rw [nlt_lex] at l this
    rcases l with l | ⟨e, l⟩ <;> rcases this with k | ⟨e', k⟩
    exacts [lt_asymm l k, l.ne' e', k.ne' e, lt_asymm l k]
  · rw [nlt_irrefl] at l; exact Bool.false_ne_true l

/-- There are no powers among the letters. -/
def NoP (t : ℕ → Nm I) (n : ℕ) : Prop := ∀ a b c, S5 n a → S5 n b → S5 n c → ¬ Pwn (t a) (t b) (t c)

theorem Up.alike {t : ℕ → Nm I} {t' : ℕ → Nm J} {n : ℕ} (H : Up t n) (H' : Up t' n) (p : NoP t n) (p' : NoP t' n) : Alike6 t t' (S5 n) :=
  ⟨fun a b ha hb => (H.iff a b ha hb).trans (H'.iff a b ha hb).symm, fun a b c ha hb hc => iff_of_false (p a b c ha hb hc) (p' a b c ha hb hc)⟩

/-- A letter without exponents is no power. -/
theorem pwn_nil {x m y : Nm I} (e : y.2 = []) : ¬ Pwn x m y := by
  rw [pwn_iff]
  rintro ⟨j, -, -, k⟩
  rw [e, ← val_eq_iff.{0}, val_snoc] at k
  exact absurd k.symm (lt_of_lt_of_le (W_pos j) le_add_self).ne'

/-- A letter is no power of itself. -/
theorem pwn_irr {x m y : Nm I} (e : y.2 = x.2) : ¬ Pwn x m y := by
  rw [pwn_iff]
  rintro ⟨j, -, -, k⟩
  rw [e, ← val_eq_iff.{0}, val_snoc] at k
  exact absurd k (lt_add_of_pos_right _ (W_pos j)).ne

/-- Powers among marks. -/
theorem pwn_fn {a b c : ℕ} : Pwn (fn (I := I) a) (fn b) (fn c) ↔ b = 0 ∧ c = a + 1 := by
  constructor
  · rintro ⟨j, e1, e2⟩
    rw [fn_nf] at e1 e2
    rw [fn_nf] at e2
    obtain ⟨rfl, e⟩ := mj_fin e2
    exact ⟨fn_inj e1, e⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, fn_nf 0, by rw [fn_nf, fn_nf, mj_zero]⟩

theorem fn_nlt {a b : ℕ} (l : a < b) : nlt (fn (I := I) a) (fn b) = true := by
  rw [nlt_lex]; exact .inr ⟨rfl, by rw [fn_val, fn_val]; exact_mod_cast l⟩

theorem up_fn {f : ℕ → ℕ} {n : ℕ} (H : ∀ a b, S5 n a → S5 n b → a < b → f a < f b) : Up (fun a => fn (I := I) (f a)) n :=
  ⟨fun _ _ => fn_nf _, fun a b ha hb l => fn_nlt (H a b ha hb l)⟩

end

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

/-- The points 0, 1 and the letters t 2, …, t (n-1). -/
noncomputable def tw (n : ℕ) (t : ℕ → Nm I) (a : Fin n) : (times r h).Iter I := ptx r h (sub t (w5 a))

theorem tw_let {n : ℕ} {t : ℕ → Nm I} {a : Fin n} (l : 2 ≤ a.1) : tw r h n t a = ptx r h [[t a]] := by rw [tw, w5_let l]; rfl

theorem tw_same {n : ℕ} {t : ℕ → Nm I} {t' : ℕ → Nm J} (H : Alike6 t t' (S5 n)) : Same6 r h r' h' (tw r h n t) (tw r' h' n t') := fun k _ k5 a b c => by
  unfold tw
  rw [rel_tsx, rel_tsx]; exact tsx_sub H k5 (w5_wi a.2) (w5_wi b.2) (w5_wi c.2)

/-- A point of the set is 0, 1 or one of the letters. -/
theorem tw_cases {n : ℕ} {t : ℕ → Nm I} (H : Up t n) {N : Tx I} (nN : Nf N) (e : ptx r h N ∈ range (tw r h n t)) : N = [] ∨ N = [[]] ∨ ∃ a, S5 n a ∧ N = [[t a]] := by
  obtain ⟨a, e⟩ := e
  rcases Nat.lt_or_ge a.1 2 with l | l
  · unfold tw w5 at e
    split_ifs at e with h0 h1
    · exact .inl (nf_inj r h nN Nf.nil e.symm)
    · exact .inr (.inl (nf_inj r h nN (Nf.one rfl) e.symm))
    · omega
  · rw [tw_let r h l] at e
    have nt := H.nf a ⟨l, a.2⟩
    exact .inr (.inr ⟨a, ⟨l, a.2⟩, nf_inj r h nN (Nf.one (MainMeasClos.nrm_one nt)) e.symm⟩)

theorem tw_zero {n : ℕ} (t : ℕ → Nm I) (l : 0 < n) : ptx r h [] ∈ range (tw r h n t) := ⟨⟨0, l⟩, rfl⟩
theorem tw_one {n : ℕ} (t : ℕ → Nm I) (l : 1 < n) : ptx r h [[]] ∈ range (tw r h n t) := ⟨⟨1, l⟩, rfl⟩

theorem tw_sum {n : ℕ} {t : ℕ → Nm I} (H : Up t n) (l : 1 < n) : ∀ p ∈ range (tw r h n t), ∀ a b, LastA r h p a b → a ∈ range (tw r h n t) ∧ b ∈ range (tw r h n t) := by
  intro p hp a b k
  obtain ⟨P, K, nN, rfl, rfl, rfl⟩ := lastA_inv r h k
  have e : P = [] := by
    rcases tw_cases r h H nN hp with e | e | ⟨_, _, e⟩
    · simp at e
    · exact (List.append_inj' (s₂ := []) e rfl).1
    · exact (List.append_inj' (s₂ := []) e rfl).1
  subst e
  exact ⟨tw_zero r h t (by omega), hp⟩

theorem tw_prd {n : ℕ} {t : ℕ → Nm I} (H : Up t n) (l : 1 < n) : ∀ p ∈ range (tw r h n t), ∀ q s, LastM r h p q s → q ∈ range (tw r h n t) ∧ s ∈ range (tw r h n t) := by
  intro p hp q s k
  obtain ⟨Q, x, nN, rfl, rfl, rfl⟩ := lastM_inv r h k
  have e : Q = [] := by
    rcases tw_cases r h H (Nf.one nN) hp with e | e | ⟨a, -, e⟩
    · simp at e
    · simp at e
    · exact (List.append_inj' (s₂ := []) (List.head_eq_of_cons_eq e) rfl).1
  subst e
  exact ⟨tw_one r h t l, hp⟩

/-- Letters without exponents form a closed set in the sense of `MainMeasPcl`. -/
theorem tw_cl {n : ℕ} {t : ℕ → Nm I} (H : Up t n) (l : 1 < n) (z : ∀ a, S5 n a → (t a).2 = []) : Cl r h (range (tw r h n t)) := by
  refine ⟨tw_zero r h t (by omega), tw_one r h t l, tw_sum r h H l, tw_prd r h H l, fun p hp x m k => ?_⟩
  obtain ⟨o, l0, j, n1, rfl, -, -⟩ := lastP_inv r h k
  rcases tw_cases r h H (Nf.one (MainMeasClos.nrm_one n1)) hp with e | e | ⟨a, ha, e⟩
  · simp at e
  · simp at e
  · have e : (o, l0 ++ [j]) = t a := by simpa using e
    have := z a ha
    rw [← e] at this; simp at this

/-- If ω is one of the letters, the set is closed in the sense of `Cf`. -/
theorem tw_cf {n : ℕ} {t : ℕ → Nm I} (H : Up t n) (l : 2 < n) (o : t 2 = fn 0) : Cf r h (range (tw r h n t)) :=
  ⟨tw_zero r h t (by omega), tw_one r h t (by omega), ⟨⟨2, l⟩, by rw [tw_let r h le_rfl, o]⟩, tw_sum r h H (by omega), tw_prd r h H (by omega)⟩

theorem tw_mono {n : ℕ} {t : ℕ → Nm I} (H : Up t n) : StrictMono (tw r h n t) := by
  intro a b l
  have l : a.1 < b.1 := l
  have z1 : ptx r h [] < ptx r h ([[]] : Tx I) := by
    obtain ⟨F, s, g, a, b, -⟩ := three r h ([] : Tx I) [[]] []
    rw [lt_fine r h g a b, evx_one]; exact opow_pos _ omega0_pos
  have z2 (x : Nm I) : ptx r h [[]] < ptx r h [[x]] := by
    refine lt_of_le_of_ne (ptx_mono_one r h [] [x]) fun e => ?_
    rw [ptx_nf r h x] at e
    have := nf_inj r h (Nf.one rfl) (Nf.one (MainMeasClos.nrm_one (nf_idem x))) e
    simp at this
  rcases Nat.lt_or_ge a.1 2 with la | la
  · rcases Nat.lt_or_ge b.1 2 with lb | lb
    · have e0 : a.1 = 0 := by omega
      have e1 : b.1 = 1 := by omega
      rw [tw, tw, e0, e1]; exact z1
    · rw [tw_let r h lb]
      rcases Nat.eq_zero_or_pos a.1 with e0 | e0
      · rw [tw, e0]; exact z1.trans (z2 _)
      · rw [tw, show a.1 = 1 by omega]; exact z2 _
  · rw [tw_let r h la, tw_let r h (by omega), let_lt]
    exact H.lt a b ⟨la, a.2⟩ ⟨by omega, b.2⟩ l

/-! ### No least copy -/

/-- ω and two seeds. -/
def t3 (i j : I) (a : ℕ) : Nm I := if a = 2 then fn 0 else if a = 3 then (some i, []) else (some j, [])

theorem t3_nil (i j : I) (a : ℕ) : (t3 i j a).2 = [] := by unfold t3; split_ifs <;> rfl

theorem t3_up {i j : I} (l : i < j) : Up (t3 i j) 5 := by
  refine ⟨fun a _ => by unfold t3; split_ifs <;> rfl, fun a b ha hb k => ?_⟩
  obtain ⟨a2, a5⟩ := ha
  obtain ⟨b2, b5⟩ := hb
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4) := by omega
  · rfl
  · rfl
  · rw [MainMeasExp.nlt_iff]; exact .inl l

/-- **Without a sign for ω there are no least copies**: {0, 1, ω, κ_i, κ_j} is closed and has no least copy, among all tuples with the same order, sums, products and
powers. -/
theorem no_least {i j : I} (l : i < j) : ∃ x : Fin 5 → (times r h).Iter I, StrictMono x ∧ Cl r h (range x) ∧ ptx r h [[fn 0]] ∈ range x ∧
    ¬ ∃ z : Fin 5 → (times r h).Iter I, Same6 r h r h x z ∧ ∀ y : Fin 5 → (times r h).Iter I, Same6 r h r h x y → z ≤ y := by
  have U := t3_up l
  have P : NoP (t3 i j) 5 := fun _ _ _ _ _ _ => pwn_nil (t3_nil i j _)
  refine ⟨tw r h 5 (t3 i j), tw_mono r h U, tw_cl r h U (by norm_num) fun a _ => t3_nil i j a, ⟨2, tw_let r h (a := 2) le_rfl⟩, ?_⟩
  rintro ⟨z, hz, le⟩
  -- the two copies
  have c1 := le _ (tw_same r h r h (U.alike (up_fn (I := I) (f := fun a => 2 * (a - 2)) (n := 5) fun a b ha hb l => by unfold S5 at ha hb; omega) P
    fun a b c _ _ _ => by rw [pwn_fn]; omega))
  have c2 := le _ (tw_same r h r h (U.alike (up_fn (I := I) (f := fun a => a - 1) (n := 5) fun a b ha hb l => by unfold S5 at ha hb; omega) P
    fun a b c _ hb _ => by rw [pwn_fn]; unfold S5 at hb; omega))
  -- the letters of z
  have ex (a : Fin 5) (la : 2 ≤ a.1) : ∃ t, nf t = t ∧ z a = ptx r h [[t]] := by
    have e := tw_let r h (t := t3 i j) la
    refine (letter_iff r h _).mp ⟨(hz 3 (by norm_num) (by norm_num) a a a).mp ?_, (hz 4 (by norm_num) (by norm_num) a a a).mp ?_⟩
    · change IndA r h _; rw [e]; exact indA_one r h _
    · change IndM r h _; rw [e]; exact indM_let r h _
  have lt {a b : Fin 5} (k : a < b) : z a < z b := (hz 0 (by norm_num) (by norm_num) a b b).mp (tw_mono r h U k)
  obtain ⟨x2, n2, e2⟩ := ex 2 le_rfl
  obtain ⟨x3, n3, e3⟩ := ex 3 (by decide)
  obtain ⟨x4, n4, e4⟩ := ex 4 (by decide)
  have below {a : Fin 5} {t : Nm I} (nt : nf t = t) (e : z a = ptx r h [[t]]) {m : ℕ} (k : z a ≤ ptx r h [[fn m]]) : ∃ s < m + 1, t = fn s := by
    refine below_fn nt ((let_lt r h _ _).mp ?_)
    rw [← e]; exact k.trans_lt ((let_lt r h _ _).mpr (fn_nlt (Nat.lt_succ_self m)))
  have fl {a b : Fin 5} (k : a < b) {s s' : ℕ} (e : z a = ptx r h [[fn s]]) (e' : z b = ptx r h [[fn s']]) : s < s' := by
    have := lt k
    rw [e, e', let_lt, nlt_lex] at this
    rcases this with c | ⟨-, c⟩
    · exact absurd c (lt_irrefl _)
    · rw [fn_val, fn_val] at c; exact_mod_cast c
  obtain ⟨s2, l2, rfl⟩ := below n2 e2 (m := 0) (by have := c1 2; rwa [tw_let r h le_rfl] at this)
  obtain ⟨s3, l3, rfl⟩ := below n3 e3 (m := 2) (by have := c1 3; rwa [tw_let r h (by decide)] at this)
  obtain ⟨s4, l4, rfl⟩ := below n4 e4 (m := 3) (by have := c2 4; rwa [tw_let r h (by decide)] at this)
  obtain rfl : s2 = 0 := by omega
  have k1 := fl (a := 2) (b := 3) (by decide) e2 e3
  have k2 := fl (a := 3) (b := 4) (by decide) e3 e4
  -- no powers
  have np (a b : Fin 5) (la : 2 ≤ a.1) (lb : 2 ≤ b.1) : ¬ PwT r h (z a) (z 2) (z b) := fun q => by
    have q := (hz 6 (by norm_num) (by norm_num) a 2 b).mpr q
    change PwT r h _ _ _ at q
    rw [tw_let r h la, tw_let r h (a := 2) le_rfl, tw_let r h lb] at q
    have q := (let_pw r h (U.nf _ ⟨la, a.2⟩) (U.nf 2 ⟨le_rfl, by norm_num⟩) (U.nf _ ⟨lb, b.2⟩)).mp q
    refine P a 2 b ⟨la, a.2⟩ ⟨le_rfl, by norm_num⟩ ⟨lb, b.2⟩ ?_
    rw [Pwn, U.nf _ ⟨la, a.2⟩, U.nf 2 ⟨le_rfl, by norm_num⟩, U.nf _ ⟨lb, b.2⟩]; exact q
  have pw (s : ℕ) : PwT r h (ptx r h [[fn (I := I) s]]) (ptx r h [[fn 0]]) (ptx r h [[fn (s+1)]]) := ⟨fn s, 0, rfl, rfl, by rw [mj_zero]⟩
  by_cases c : s3 = 1
  · subst c
    refine np 2 3 le_rfl (by decide) ?_
    rw [e2, e3]; exact pw 0
  · obtain rfl : s3 = 2 := by omega
    obtain rfl : s4 = 3 := by omega
    refine np 3 4 (by decide) (by decide) ?_
    rw [e2, e3, e4]; exact pw 2

/-! ### Copies that are not closed -/

/-- ω and one letter. -/
def t2 (t : Nm I) (a : ℕ) : Nm I := if a = 2 then fn 0 else t

theorem t2_up {i : I} {l : List ℕ} (n : nf ((some i, l) : Nm I) = (some i, l)) : Up (t2 (some i, l)) 4 := by
  refine ⟨fun a _ => by unfold t2; split_ifs; exacts [rfl, n], fun a b ha hb k => ?_⟩
  unfold S5 at ha hb
  obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 3 := by omega
  rfl

/-- **The copies of a closed set need not be closed**: with order, sums, products and powers, {0, 1, ω, κ} has the copy {0, 1, ω, κ^ω}. -/
theorem not_closed_copy (i : I) : ∃ x y : Fin 4 → (times r h).Iter I, Cl r h (range x) ∧ Same6 r h r h x y ∧ ¬ Cl r h (range y) := by
  have U := t2_up (i := i) (l := []) rfl
  have U' := t2_up (i := i) (l := [0]) rfl
  have z (a : ℕ) : (t2 (some i, []) a).2 = [] := by unfold t2; split_ifs <;> rfl
  refine ⟨tw r h 4 (t2 (some i, [])), tw r h 4 (t2 (some i, [0])), tw_cl r h U (by norm_num) fun a _ => z a, tw_same r h r h (U.alike U' (fun _ _ _ _ _ _ => pwn_nil (z _)) ?_), fun C => ?_⟩
  · intro a b c ha _ hc
    unfold S5 at ha hc
    by_cases c2 : c = 2
    · subst c2; exact pwn_nil rfl
    · obtain rfl : c = 3 := by omega
      by_cases a2 : a = 2
      · subst a2
        rw [pwn_iff]
        rintro ⟨j, -, e, -⟩
        exact Option.some_ne_none _ (show some i = none from e)
      · obtain rfl : a = 3 := by omega
        exact pwn_irr rfl
  · have := (C.pow _ ⟨⟨3, by norm_num⟩, rfl⟩ _ _ (by rw [tw_let r h (by norm_num)]; exact lastP_mk r h (o := some i) (l := []) (j := 0) rfl)).1
    rcases tw_cases r h U' (Nf.one rfl) this with e | e | ⟨a, ha, e⟩
    · simp at e
    · simp at e
    · unfold S5 at ha
      obtain rfl | rfl : a = 2 ∨ a = 3 := by omega
      · simp [t2, fn] at e
      · simp [t2] at e

/-- **κ ↦ κ^ω is such a map, and is no renaming of the seeds.** -/
theorem move_not_shift (i : I) : ∃ g : (times r h).Iter I → (times r h).Iter I, Move r h r h g ∧ ¬ ∃ σ : I → I, StrictMono σ ∧ ∀ N, g (ptx r h N) = ptx r h (rnx σ N) := by
  obtain ⟨g, hg⟩ := move_exists r h r h (strictMono_id (α := I)) fun _ => [0]
  refine ⟨g, ⟨id, _, strictMono_id, hg⟩, ?_⟩
  rintro ⟨σ, -, e⟩
  have k : ptx r h [[((some i, [0]) : Nm I)]] = ptx r h [[(some (σ i), [])]] := (hg [[(some i, [])]]).symm.trans (e _)
  have := congrArg Prod.snd ((let_eq r h rfl rfl).mp k)
  simp at this

end

end LogicUnity.CrossRepo.MainMeasFrl
