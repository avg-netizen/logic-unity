import LogicUnity.CrossRepo.RoadCrossRootMainMeasFrlDef

/-!
# Patterns with free letters, their copies and their least copies

* `typF v`: all facts of the seven relations between the points with the names v, each once, with signs. `CopF`: copies.
* `wd D a`: the point at the place a as a word in the letters of D, read from the facts by recursion. `gl D a`: the exponent of the letter at a in the least copy,
  chosen from left to right as in `MainMeasFrlGreedy`. `nmF D a`: the name of the place a; it contains no seed. `CPf D`: **the patterns**: D is the list of all facts of
  its own names, and every place is 0, 1, a letter, or a sum or a product of earlier places; there are places for 0, 1, ω.
* `cop_charF`: **the copies of a pattern are the choices of letters with the facts of D on letters** (`LF`).
* `facts_of_copy`: if a full list of facts of this form has a copy, the names `nmF` have these facts, and their points are below the copy.
-/

namespace LogicUnity.CrossRepo.MainMeasFrl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nf_iff nlt norm norm_dec norm_of_dec val val_norm ltL ltL_iff)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff codes mem_codes)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasPcl (rel tsx rel_tsx px px_eq Tru Fu gx_fl ind_name mul_name)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Lists of facts -/

/-- **All facts of the names v.** -/
def typF {I : Type v} [LinearOrder I] (v : List (Tx I)) : Dat :=
  (v.length, (codes 2 v.length).map fun c => (c, decide (tsf c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2))))

theorem mem_typF {I : Type v} [LinearOrder I] {v : List (Tx I)} {f : Cd × Bool} :
    f ∈ (typF v).2 ↔ (f.1.1 < 7 ∧ In v.length f.1) ∧ (f.2 = true ↔ tsf f.1.1 (E v f.1.2.1) (E v f.1.2.2.1) (E v f.1.2.2.2)) := by
  obtain ⟨c, s⟩ := f
  simp only [typF, List.mem_map, mem_codes, Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc, rfl, rfl⟩
    exact ⟨hc, decide_eq_true_iff⟩
  · rintro ⟨hc, e⟩
    refine ⟨c, hc, rfl, ?_⟩
    cases s
    · exact decide_eq_false fun t => Bool.false_ne_true (e.mpr t)
    · exact decide_eq_true (e.mp rfl)

theorem typF_eq {I : Type v} {I' : Type w} [LinearOrder I] [LinearOrder I'] {v : List (Tx I)} {v' : List (Tx I')} (l : v.length = v'.length)
    (H : ∀ c : Cd, c.1 < 7 → In v.length c → (tsf c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2) ↔ tsf c.1 (E v' c.2.1) (E v' c.2.2.1) (E v' c.2.2.2))) :
    typF v = typF v' := by
  unfold typF
  rw [← l]
  refine Prod.ext rfl (List.map_congr_left fun c hc => Prod.ext rfl ?_)
  obtain ⟨k, hc⟩ := mem_codes.mp hc
  exact decide_eq_decide.mpr (H c k hc)

/-- All facts of D have codes of relations and places of D. -/
def Wf (D : Dat) : Prop := ∀ f ∈ D.2, f.1.1 < 7 ∧ In D.1 f.1

theorem typF_full {I : Type v} [LinearOrder I] (v : List (Tx I)) : Fu (typF v) := fun c k hc => by
  by_cases t : tsf c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2)
  · exact ⟨true, mem_typF.mpr ⟨⟨k, hc⟩, iff_of_true rfl t⟩⟩
  · exact ⟨false, mem_typF.mpr ⟨⟨k, hc⟩, iff_of_false Bool.false_ne_true t⟩⟩

theorem typF_wf {I : Type v} [LinearOrder I] (v : List (Tx I)) : Wf (typF v) := fun _ hf => (mem_typF.mp hf).1

theorem tru_typF {I : Type v} [LinearOrder I] {v : List (Tx I)} {c : Cd} (k : c.1 < 7) (hc : In v.length c) :
    Tru (typF v) c ↔ tsf c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2) := by
  rw [Tru, mem_typF]; simp only [true_iff]; exact and_iff_right ⟨k, hc⟩

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

/-- **The tuple is a copy of D.** -/
def CopF (D : Dat) (x : Fin D.1 → (times r h).Iter J) : Prop :=
  ∀ f ∈ D.2, ∀ hc : In D.1 f.1, relf r h f.1.1 (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩) ↔ f.2 = true

theorem copF_tru {D : Dat} (F : Fu D) {x : Fin D.1 → (times r h).Iter J} (H : CopF r h D x) (c : Cd) (k : c.1 < 7) (hc : In D.1 c) :
    Tru D c ↔ relf r h c.1 (px r h x c.2.1) (px r h x c.2.2.1) (px r h x c.2.2.2) := by
  rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2]
  constructor
  · intro t; exact (H _ t hc).mpr rfl
  · intro t
    obtain ⟨s, hs⟩ := F c k hc
    have e : s = true := (H _ hs hc).mp t
    subst e; exact hs

/-- A tuple with the facts of the names v is a copy. -/
theorem copF_typF {I : Type w} [LinearOrder I] (v : List (Tx I)) (x : Fin v.length → (times r h).Iter J) : CopF r h (typF v) x ↔ ∀ c : Cd, c.1 < 7 → In v.length c →
    (relf r h c.1 (px r h x c.2.1) (px r h x c.2.2.1) (px r h x c.2.2.2) ↔ tsf c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2)) := by
  constructor
  · intro H c k hc
    exact (copF_tru r h (typF_full v) H c k hc).symm.trans (tru_typF k hc)
  · intro H f hf hc
    obtain ⟨⟨k, -⟩, e⟩ := mem_typF.mp hf
    have := H f.1 k hc
    rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2] at this
    exact this.trans e.symm

end

/-! ### The form of the patterns, and reading the words -/

/-- The place is a letter. -/
def Lt (D : Dat) (a : ℕ) : Prop := Tru D (3, a, a, a) ∧ Tru D (4, a, a, a)

instance (D : Dat) (a : ℕ) : Decidable (Lt D a) := by unfold Lt; infer_instance

/-- The places of the letters. -/
def Lp (D : Dat) (a : ℕ) : Prop := a < D.1 ∧ Lt D a

/-- **The form**: the places are in increasing order, there are 0, 1, ω, and every place is 0, 1, a letter, or a sum or product of earlier places. -/
def ShF (D : Dat) : Prop := (∀ a < D.1, ∀ b < a, Tru D (0, b, a, b)) ∧ (∃ a < D.1, Tru D (1, a, a, a)) ∧
  (∃ a < D.1, Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) ∧ (∃ a < D.1, Tru D (5, a, a, a)) ∧
  ∀ a < D.1, Tru D (1, a, a, a) ∨ (Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) ∨ Lt D a ∨ (∃ b < a, ∃ c < a, Tru D (1, b, c, a) ∧ Tru D (3, c, c, c)) ∨
    ∃ b < a, ∃ c < a, Tru D (2, b, c, a) ∧ Tru D (3, b, b, b) ∧ Tru D (3, c, c, c) ∧ Tru D (4, c, c, c)

instance (D : Dat) : Decidable (ShF D) := by unfold ShF; infer_instance

/-- The word from one fact. -/
def wrF (D : Dat) (v : List Wd) (a : ℕ) (f : Cd × Bool) : List Wd :=
  if f.2 = true ∧ f.1.2.2.2 = a ∧ f.1.2.1 < a ∧ f.1.2.2.1 < a then
    (if f.1.1 = 1 then [v.getD f.1.2.1 [] ++ v.getD f.1.2.2.1 []]
      else if f.1.1 = 2 ∧ Tru D (3, f.1.2.1, f.1.2.1, f.1.2.1) ∧ Tru D (3, f.1.2.2.1, f.1.2.2.1, f.1.2.2.1) then
        [[(v.getD f.1.2.1 []).flatten ++ (v.getD f.1.2.2.1 []).flatten]] else []) else []

/-- The word of a place, from the words of the earlier places. -/
def wd1 (D : Dat) (v : List Wd) (a : ℕ) : Wd :=
  if Tru D (1, a, a, a) then [] else if Tru D (2, a, a, a) ∧ Tru D (3, a, a, a) then [[]] else if Lt D a then [[a]] else (D.2.flatMap (wrF D v a)).head?.getD []

/-- A list by recursion on the earlier entries. -/
def recL {A : Type} (F : List A → ℕ → A) : ℕ → List A
  | 0 => []
  | k+1 => recL F k ++ [F (recL F k) k]

theorem recL_len {A : Type} (F : List A → ℕ → A) : ∀ k, (recL F k).length = k
  | 0 => rfl
  | k+1 => by rw [recL, List.length_append, recL_len F k]; rfl

theorem recL_get {A : Type} (F : List A → ℕ → A) (d : A) {a : ℕ} : ∀ {k : ℕ}, a < k → (recL F k).getD a d = F (recL F a) a
  | 0, l => absurd l (Nat.not_lt_zero _)
  | k+1, l => by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp l) with l | rfl
    · rw [recL, List.getD_append _ _ _ _ (by rw [recL_len]; exact l)]; exact recL_get F d l
    · rw [recL, List.getD_append_right _ _ _ _ (by rw [recL_len]), recL_len, Nat.sub_self]; rfl

/-- **The word of a place.** -/
def wd (D : Dat) (a : ℕ) : Wd := (recL (wd1 D) D.1).getD a []

theorem wd_eq (D : Dat) {a : ℕ} (ha : a < D.1) : wd D a = wd1 D (recL (wd1 D) a) a := recL_get _ _ ha

theorem wd_low (D : Dat) {a b : ℕ} (ha : a < D.1) (hb : b < a) : (recL (wd1 D) a).getD b [] = wd D b := by
  rw [wd, recL_get _ _ hb, recL_get _ _ (hb.trans ha)]

/-- **How the word of a place is built.** -/
theorem wd_cases {D : Dat} (S : ShF D) {a : ℕ} (ha : a < D.1) : (Tru D (1, a, a, a) ∧ wd D a = []) ∨ ((Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) ∧ wd D a = [[]]) ∨
    (Lt D a ∧ wd D a = [[a]]) ∨ (∃ b < a, ∃ c < a, Tru D (1, b, c, a) ∧ wd D a = wd D b ++ wd D c) ∨
    ∃ b < a, ∃ c < a, Tru D (2, b, c, a) ∧ Tru D (3, b, b, b) ∧ Tru D (3, c, c, c) ∧ wd D a = [(wd D b).flatten ++ (wd D c).flatten] := by
  rw [wd_eq D ha]
  by_cases c1 : Tru D (1, a, a, a)
  · exact .inl ⟨c1, if_pos c1⟩
  by_cases c2 : Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)
  · exact .inr (.inl ⟨c2, by rw [wd1, if_neg c1, if_pos c2]⟩)
  by_cases c3 : Lt D a
  · exact .inr (.inr (.inl ⟨c3, by rw [wd1, if_neg c1, if_neg c2, if_pos c3]⟩))
  refine .inr (.inr (.inr ?_))
  have e : wd1 D (recL (wd1 D) a) a = (D.2.flatMap (wrF D (recL (wd1 D) a) a)).head?.getD [] := by rw [wd1, if_neg c1, if_neg c2, if_neg c3]
  -- there is a fact that gives a word
  have ne : D.2.flatMap (wrF D (recL (wd1 D) a) a) ≠ [] := by
    intro em
    rw [List.flatMap_eq_nil_iff] at em
    rcases S.2.2.2.2 a ha with t | t | t | ⟨b, hb, c, hc, t, t'⟩ | ⟨b, hb, c, hc, t, k1, k2, -⟩
    · exact c1 t
    · exact c2 t
    · exact c3 t
    · have := em _ t; rw [wrF, if_pos ⟨rfl, rfl, hb, hc⟩, if_pos rfl] at this; exact absurd this (by simp)
    · have := em _ t; rw [wrF, if_pos ⟨rfl, rfl, hb, hc⟩, if_neg (by norm_num), if_pos ⟨rfl, k1, k2⟩] at this; exact absurd this (by simp)
  obtain ⟨N, l, el⟩ := List.exists_cons_of_ne_nil ne
  rw [e, el]
  change _ ∨ _
  have mem : N ∈ D.2.flatMap (wrF D (recL (wd1 D) a) a) := by rw [el]; exact List.mem_cons_self
  obtain ⟨⟨⟨k, b, c, a'⟩, s⟩, hf, hN⟩ := List.mem_flatMap.mp mem
  unfold wrF at hN
  split_ifs at hN with d1 d2 d3
  · obtain ⟨rfl, rfl, hb, hc⟩ := d1
    simp only at d2 hb hc; subst d2
    refine .inl ⟨b, hb, c, hc, hf, ?_⟩
    rw [← wd_low D ha hb, ← wd_low D ha hc]; exact List.mem_singleton.mp hN
  · obtain ⟨rfl, rfl, hb, hc⟩ := d1
    obtain ⟨d3, k1, k2⟩ := d3
    simp only at d3 hb hc k1 k2; subst d3
    refine .inr ⟨b, hb, c, hc, hf, k1, k2, ?_⟩
    rw [← wd_low D ha hb, ← wd_low D ha hc]; exact List.mem_singleton.mp hN
  · exact absurd hN List.not_mem_nil
  · exact absurd hN List.not_mem_nil

/-! ### Copies as choices of letters -/

/-- **The terms t have the facts of D on letters.** -/
structure LF {J : Type v} [LinearOrder J] (D : Dat) (t : ℕ → Nm J) : Prop where
  nf : ∀ a, Lp D a → nf (t a) = t a
  lt : ∀ a b, Lp D a → Lp D b → a < b → nlt (t a) (t b) = true
  om : ∀ a, Lp D a → (t a = fn 0 ↔ Tru D (5, a, a, a))
  pw : ∀ x m y, Lp D x → Lp D m → Lp D y → (Pwn (t x) (t m) (t y) ↔ Tru D (6, x, m, y))

theorem LF.alike {J : Type v} {J' : Type w} [LinearOrder J] [LinearOrder J'] {D : Dat} {t : ℕ → Nm J} {t' : ℕ → Nm J'} (H : LF D t) (H' : LF D t') : Alike t t' (Lp D) := by
  have go {J : Type _} [LinearOrder J] {t : ℕ → Nm J} (H : LF D t) (a b : ℕ) (ha : Lp D a) (hb : Lp D b) : nlt (t a) (t b) = true ↔ a < b := by
    refine ⟨fun l => ?_, H.lt a b ha hb⟩
    by_contra c
    rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | rfl
    · have := H.lt b a hb ha c
      rw [MainMeasPcl.nlt_lex] at l this
      rcases l with l | ⟨e, l⟩ <;> rcases this with k | ⟨e', k⟩
      exacts [lt_asymm l k, l.ne' e', k.ne' e, lt_asymm l k]
    · rw [nlt_irrefl] at l; exact Bool.false_ne_true l
  have go' (a b : ℕ) (ha : Lp D a) (hb : Lp D b) : nlt (t' a) (t' b) = true ↔ a < b := by
    refine ⟨fun l => ?_, H'.lt a b ha hb⟩
    by_contra c
    rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | rfl
    · have := H'.lt b a hb ha c
      rw [MainMeasPcl.nlt_lex] at l this
      rcases l with l | ⟨e, l⟩ <;> rcases this with k | ⟨e', k⟩
      exacts [lt_asymm l k, l.ne' e', k.ne' e, lt_asymm l k]
    · rw [nlt_irrefl] at l; exact Bool.false_ne_true l
  refine ⟨⟨fun a b ha hb => (go H a b ha hb).trans (go' a b ha hb).symm, fun a b c ha hb hc => (H.pw a b c ha hb hc).trans (H'.pw a b c ha hb hc).symm⟩, fun a ha => ?_⟩
  rw [H.nf a ha, H'.nf a ha]; exact (H.om a ha).trans (H'.om a ha).symm

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

/-- Facts on letters, from the points. -/
theorem lf_of {D : Dat} {y : ℕ → (times r h).Iter J} (T : ∀ c : Cd, c.1 < 7 → In D.1 c → (Tru D c ↔ relf r h c.1 (y c.2.1) (y c.2.2.1) (y c.2.2.2)))
    (S : ShF D) {t : ℕ → Nm J} (H : ∀ a, Lp D a → nf (t a) = t a ∧ y a = ptx r h [[t a]]) : LF D t := by
  refine ⟨fun a ha => (H a ha).1, fun a b ha hb l => ?_, fun a ha => ?_, fun x m y' hx hm hy => ?_⟩
  · have := (T (0, a, b, a) (by norm_num) ⟨ha.1, hb.1, ha.1⟩).mp (S.1 b hb.1 a l)
    have : y a < y b := this
    rwa [(H a ha).2, (H b hb).2, let_lt] at this
  · rw [T (5, a, a, a) (by norm_num) ⟨ha.1, ha.1, ha.1⟩]
    change _ ↔ y a = ptx r h [[fn 0]]
    rw [(H a ha).2, let_eq r h (H a ha).1 (fn_nf 0)]
  · rw [T (6, x, m, y') (by norm_num) ⟨hx.1, hm.1, hy.1⟩]
    change _ ↔ PwT r h (y x) (y m) (y y')
    rw [(H x hx).2, (H m hm).2, (H y' hy).2, let_pw r h (H x hx).1 (H m hm).1 (H y' hy).1, Pwn, (H x hx).1, (H m hm).1, (H y' hy).1]
    exact Iff.rfl

/-- **Reading a copy**: every point is its word in the letters of the copy. -/
theorem readF {D : Dat} (F : Fu D) (S : ShF D) {z : Fin D.1 → (times r h).Iter J} (H : CopF r h D z) :
    ∃ t : ℕ → Nm J, LF D t ∧ ∀ a < D.1, px r h z a = ptx r h (sub t (wd D a)) ∧ Wi (Lp D) (wd D a) := by
  classical
  have T (c : Cd) (k : c.1 < 7) (hc : In D.1 c) := copF_tru r h F H c k hc
  have inc {a b : ℕ} (ha : a < D.1) (l : b < a) : px r h z b < px r h z a := (T (0, b, a, b) (by norm_num) ⟨l.trans ha, ha, l.trans ha⟩).mp (S.1 a ha b l)
  have t3 {a : ℕ} (ha : a < D.1) (t : Tru D (3, a, a, a)) : IndA r h (px r h z a) := (T (3, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t
  have t4 {a : ℕ} (ha : a < D.1) (t : Tru D (4, a, a, a)) : IndM r h (px r h z a) := (T (4, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t
  have ex (a : ℕ) : ∃ t : Nm J, Lp D a → nf t = t ∧ px r h z a = ptx r h [[t]] := by
    by_cases ha : Lp D a
    · obtain ⟨t, n, e⟩ := (letter_iff r h _).mp ⟨t3 ha.1 ha.2.1, t4 ha.1 ha.2.2⟩
      exact ⟨t, fun _ => ⟨n, e⟩⟩
    · exact ⟨fn 0, fun h => absurd h ha⟩
  choose t ht using ex
  refine ⟨t, lf_of r h T S ht, ?_⟩
  have key : ∀ a, a < D.1 → px r h z a = ptx r h (sub t (wd D a)) ∧ (IndA r h (px r h z a) → ∃ L, wd D a = [L]) ∧ Wi (Lp D) (wd D a) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
    intro ha
    rcases wd_cases S ha with ⟨q, e⟩ | ⟨q, e⟩ | ⟨q, e⟩ | ⟨b, hb, c, hc, q, e⟩ | ⟨b, hb, c, hc, q, tb, tc, e⟩
    · have z0 : px r h z a = ptx r h [] := add_self r h ((T (1, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp q)
      rw [e]
      exact ⟨z0, fun i => absurd (z0 ▸ i.1) (lt_irrefl _), fun L hL => absurd hL List.not_mem_nil⟩
    · obtain ⟨L, nL, eL⟩ := ind_name r h (t3 ha q.2)
      have q : Mul r h (px r h z a) (px r h z a) (px r h z a) := (T (2, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp q.1
      have z1 : px r h z a = ptx r h [[]] := by
        rw [eL] at q ⊢
        have q := (MainMeasPcl.nf_inj r h (MainMeasPcl.Nf.one nL) (MainMeasPcl.nx_nf [L ++ L]) (((mul_name r h _ _ _).mp q).trans (MainMeasPcl.ptx_nx r h _).symm))
        obtain ⟨F', s, g', c1, c2, -⟩ := three r h [L] [L ++ L] []
        have q := (eq_fine r h g' c1 c2).mp (by rw [q, MainMeasPcl.ptx_nx])
        rw [evx_one, evx_one, opow_right_inj one_lt_omega0, MainMeasSum.ev_append] at q
        have q0 : MainMeasSum.ev s L = 0 := by
          have : MainMeasSum.ev s L + 0 = MainMeasSum.ev s L + MainMeasSum.ev s L := by rw [add_zero]; exact q
          exact (add_left_cancel this).symm
        cases L with
        | nil => rfl
        | cons t L => exact absurd q0 (by
            rw [MainMeasSum.ev]
            refine (lt_of_lt_of_le ?_ le_self_add).ne'
            rw [term_ex fun i hi => (g'.1 i (over_fl c1 _ List.mem_cons_self t List.mem_cons_self i hi)).1]
            exact opow_pos _ omega0_pos)
      rw [e]
      exact ⟨z1, fun _ => ⟨_, rfl⟩, fun L hL b hb => by rw [List.mem_singleton.mp hL] at hb; exact absurd hb List.not_mem_nil⟩
    · rw [e]
      exact ⟨(ht a ⟨ha, q⟩).2, fun _ => ⟨_, rfl⟩, one_let ⟨ha, q⟩⟩
    · have hb' := hb.trans ha
      have hc' := hc.trans ha
      obtain ⟨b1, -, b3⟩ := ih b hb hb'
      obtain ⟨c1, -, c3⟩ := ih c hc hc'
      have q : Add r h (px r h z b) (px r h z c) (px r h z a) := (T (1, b, c, a) (by norm_num) ⟨hb', hc', ha⟩).mp q
      refine ⟨?_, fun i => absurd (i.2 _ (inc ha hb) _ (inc ha hc) _ q) (lt_irrefl _), ?_⟩
      · rw [e, show sub t (wd D b ++ wd D c) = sub t (wd D b) ++ sub t (wd D c) from List.map_append]; rw [b1, c1] at q; exact add_eq r h q
      · rw [e]; intro L hL
        exact (List.mem_append.mp hL).elim (b3 L) (c3 L)
    · have hb' := hb.trans ha
      have hc' := hc.trans ha
      obtain ⟨b1, b2, b3⟩ := ih b hb hb'
      obtain ⟨c1, c2, c3⟩ := ih c hc hc'
      obtain ⟨B, eB⟩ := b2 (t3 hb' tb)
      obtain ⟨C, eC⟩ := c2 (t3 hc' tc)
      have q : Mul r h (px r h z b) (px r h z c) (px r h z a) := (T (2, b, c, a) (by norm_num) ⟨hb', hc', ha⟩).mp q
      rw [eB, eC] at e
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at e
      refine ⟨?_, fun _ => ⟨_, e⟩, ?_⟩
      · rw [e]; rw [b1, c1, eB, eC] at q
        exact (mul_eq r h (A := B.map t) (B := C.map t) q).trans (by simp [MainMeasPrd.sub])
      · rw [e]; intro L hL x hx
        rw [List.mem_singleton.mp hL] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact b3 B (by rw [eB]; simp) x hx
        · exact c3 C (by rw [eC]; simp) x hx
  exact fun a ha => ⟨(key a ha).1, (key a ha).2.2⟩

end

/-! ### The names of the least copy -/

/-- The largest value of a list of normal lists. -/
def mx (l : List (List ℕ)) : List ℕ := l.foldr (fun a b => if ltL a b = true then b else a) []

theorem mx_spec : ∀ {l : List (List ℕ)}, l ≠ [] → (∀ a ∈ l, norm a = a) → mx l ∈ l ∧ ∀ a ∈ l, val.{u} a ≤ val (mx l)
  | [], h, _ => absurd rfl h
  | [a], _, _ => ⟨by simp [mx, MainMeasCalc.ltL_nil_right], fun b hb => by rw [List.mem_singleton.mp hb]; simp [mx, MainMeasCalc.ltL_nil_right]⟩
  | a :: b :: l, _, n => by
    obtain ⟨m, le⟩ := mx_spec (l := b :: l) (by simp) fun x hx => n x (List.mem_cons_of_mem _ hx)
    have e : mx (a :: b :: l) = if ltL a (mx (b :: l)) = true then mx (b :: l) else a := rfl
    have d1 := (n a List.mem_cons_self) ▸ norm_dec a
    have d2 := (n _ (List.mem_cons_of_mem _ m)) ▸ norm_dec (mx (b :: l))
    have q := ltL_iff.{u} d1 d2
    rw [e]
    split_ifs with c
    · exact ⟨List.mem_cons_of_mem _ m, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ (q.mp c).le) (le x)⟩
    · have c := not_lt.mp (mt q.mpr c)
      exact ⟨List.mem_cons_self, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ le_rfl) fun hx => (le x hx).trans c⟩

/-- The value from a fact x^m = a. -/
def frc (v : List (List ℕ)) (a : ℕ) (f : Cd × Bool) : List (List ℕ) :=
  if f.2 = true ∧ f.1.1 = 6 ∧ f.1.2.2.2 = a ∧ f.1.2.1 < a ∧ f.1.2.2.1 < a then [norm (v.getD f.1.2.1 [] ++ [(v.getD f.1.2.2.1 []).length])] else []

/-- The lower bounds from the earlier letters. -/
def lo1 (D : Dat) (v : List (List ℕ)) (b : ℕ) : List (List ℕ) := if Lt D b then [norm (v.getD b [] ++ [0])] else []

/-- The lower bound from a fact a^m = y, if z^m = y is false. -/
def lo2 (D : Dat) (v : List (List ℕ)) (a : ℕ) (f : Cd × Bool) (z : ℕ) : List (List ℕ) :=
  if (f.2 = true ∧ f.1.1 = 6 ∧ f.1.2.1 = a ∧ f.1.2.2.1 < a) ∧ Lt D z ∧ ¬ Tru D (6, z, f.1.2.2.1, f.1.2.2.2) then
    [norm (v.getD z [] ++ [(v.getD f.1.2.2.1 []).length])] else []

/-- The exponent of the letter a, from the exponents of the earlier letters. -/
def gl1 (D : Dat) (v : List (List ℕ)) (a : ℕ) : List ℕ :=
  if Tru D (5, a, a, a) then [] else (D.2.flatMap (frc v a)).head?.getD
    (norm (mx ((List.range a).flatMap (lo1 D v) ++ D.2.flatMap fun f => (List.range a).flatMap (lo2 D v a f)) ++ [0]))

/-- **The exponents of the letters of the least copy.** -/
def gl (D : Dat) (a : ℕ) : List ℕ := (recL (gl1 D) D.1).getD a []

theorem gl_eq (D : Dat) {a : ℕ} (ha : a < D.1) : gl D a = gl1 D (recL (gl1 D) a) a := recL_get _ _ ha

theorem gl_low (D : Dat) {a b : ℕ} (ha : a < D.1) (hb : b < a) : (recL (gl1 D) a).getD b [] = gl D b := by
  rw [gl, recL_get _ _ hb, recL_get _ _ (hb.trans ha)]

/-- The letters of the least copy. They contain no seed. -/
def tau (J : Type v) (D : Dat) (a : ℕ) : Nm J := (none, gl D a)

/-- **The name of a place in the least copy.** -/
def nmF (J : Type v) (D : Dat) (a : ℕ) : Tx J := sub (tau J D) (wd D a)

theorem gl_norm (D : Dat) {a : ℕ} (ha : a < D.1) : norm (gl D a) = gl D a := by
  have nn (l : List ℕ) : norm (norm l) = norm l := norm_of_dec (norm_dec l)
  rw [gl_eq D ha, gl1]
  split_ifs
  · rfl
  · cases e : (D.2.flatMap (frc (recL (gl1 D) a) a)).head? with
    | none => exact nn _
    | some N =>
      obtain ⟨f, -, hN⟩ := List.mem_flatMap.mp (List.mem_of_mem_head? (by rw [e]; rfl))
      unfold frc at hN
      split_ifs at hN with c
      · rw [Option.getD_some, List.mem_singleton.mp hN]; exact nn _
      · exact absurd hN List.not_mem_nil

/-- **These exponents are chosen from left to right.** -/
theorem gl_greedy {D : Dat} {o : ℕ} (ho : Lp D o) (t5 : Tru D (5, o, o, o)) (uo : ∀ a, Lp D a → Tru D (5, a, a, a) → a = o) (fo : ∀ a, Lp D a → a ≠ o → o < a)
    (P6 : ∀ x m y, Tru D (6, x, m, y) → Lp D x ∧ Lp D m ∧ Lp D y) :
    Greedy (Lp D) (fun x m y => Tru D (6, x, m, y)) o (fun a => val.{u} (gl D a)) fun m => (gl D m).length := by
  have nn (l : List ℕ) : norm (norm l) = norm l := norm_of_dec (norm_dec l)
  refine ⟨?_, fun m hm j e => ?_, fun a ha ao => ?_⟩
  · rw [gl_eq D ho.1, gl1, if_pos t5]; rfl
  · have e := val_eq_iff.mp (e.trans (val_fn.{u} j).symm)
    change (gl D m).length = j
    rw [← gl_norm D hm.1, e, norm_of_dec (List.pairwise_replicate.mpr (.inr le_rfl)), List.length_replicate]
  have n5 : ¬ Tru D (5, a, a, a) := fun t => ao (uo a ha t)
  have e0 := gl_eq D ha.1
  rw [gl1, if_neg n5] at e0
  cases e : (D.2.flatMap (frc (recL (gl1 D) a) a)).head? with
  | some N =>
    rw [e, Option.getD_some] at e0
    obtain ⟨⟨⟨k, x, m, y⟩, s⟩, hf, hN⟩ := List.mem_flatMap.mp (List.mem_of_mem_head? (by rw [e]; rfl))
    unfold frc at hN
    split_ifs at hN with c
    swap
    · exact absurd hN List.not_mem_nil
    simp only at c
    obtain ⟨rfl, rfl, rfl, lx, lm⟩ := c
    obtain ⟨hx, hm, -⟩ := P6 _ _ _ hf
    refine .inl ⟨x, m, hx, hm, lx, lm, hf, ?_⟩
    rw [e0, List.mem_singleton.mp hN, val_norm, val_snoc, gl_low D ha.1 lx, gl_low D ha.1 lm]
  | none =>
    rw [e, Option.getD_none] at e0
    have no : D.2.flatMap (frc (recL (gl1 D) a) a) = [] := List.head?_eq_none_iff.mp e
    generalize hc : (List.range a).flatMap (lo1 D (recL (gl1 D) a)) ++ D.2.flatMap (fun f => (List.range a).flatMap (lo2 D (recL (gl1 D) a) a f)) = cand at e0
    -- the candidates
    have c1 (b : ℕ) (hb : Lp D b) (l : b < a) : MainMeasCalc.norm (gl D b ++ [0]) ∈ cand := by
      rw [← hc]
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, List.mem_range.mpr l, ?_⟩)
      rw [lo1, if_pos hb.2, gl_low D ha.1 l]; exact List.mem_singleton_self _
    have c2 (z m y : ℕ) (hz : Lp D z) (lz : z < a) (lm : m < a) (q : Tru D (6, a, m, y)) (nq : ¬ Tru D (6, z, m, y)) : MainMeasCalc.norm (gl D z ++ [(gl D m).length]) ∈ cand := by
      rw [← hc]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, q, List.mem_flatMap.mpr ⟨z, List.mem_range.mpr lz, ?_⟩⟩)
      rw [lo2, if_pos ⟨⟨rfl, rfl, rfl, lm⟩, hz.2, nq⟩, gl_low D ha.1 lz, gl_low D ha.1 lm]; exact List.mem_singleton_self _
    have c3 (N : List ℕ) (hN : N ∈ cand) : (∃ b, Lp D b ∧ b < a ∧ N = MainMeasCalc.norm (gl D b ++ [0])) ∨
        ∃ z m y, Lp D z ∧ Lp D m ∧ Lp D y ∧ z < a ∧ m < a ∧ Tru D (6, a, m, y) ∧ ¬ Tru D (6, z, m, y) ∧ N = MainMeasCalc.norm (gl D z ++ [(gl D m).length]) := by
      rw [← hc] at hN
      rcases List.mem_append.mp hN with hN | hN
      · obtain ⟨b, hb, hN⟩ := List.mem_flatMap.mp hN
        have hb := List.mem_range.mp hb
        unfold lo1 at hN
        split_ifs at hN with c
        · exact .inl ⟨b, ⟨hb.trans ha.1, c⟩, hb, by rw [List.mem_singleton.mp hN, gl_low D ha.1 hb]⟩
        · exact absurd hN List.not_mem_nil
      · obtain ⟨⟨⟨k, x, m, y⟩, s⟩, hf, hN⟩ := List.mem_flatMap.mp hN
        obtain ⟨z, hz, hN⟩ := List.mem_flatMap.mp hN
        have hz := List.mem_range.mp hz
        unfold lo2 at hN
        split_ifs at hN with c
        · simp only at c
          obtain ⟨⟨rfl, rfl, rfl, lm⟩, lz, nq⟩ := c
          obtain ⟨-, hm, hy⟩ := P6 _ _ _ hf
          exact .inr ⟨z, m, y, ⟨hz.trans ha.1, lz⟩, hm, hy, hz, lm, hf, nq, by rw [List.mem_singleton.mp hN, gl_low D ha.1 hz, gl_low D ha.1 lm]⟩
        · exact absurd hN List.not_mem_nil
    have ne : cand ≠ [] := List.ne_nil_of_mem (c1 o ho (fo a ha ao))
    obtain ⟨m1, m2⟩ := mx_spec.{u} ne fun N hN => by
      rcases c3 N hN with ⟨b, -, -, rfl⟩ | ⟨z, m, y, -, -, -, -, -, -, -, rfl⟩ <;> exact nn _
    refine .inr ⟨fun x m hx hm lx lm q => ?_, val (mx cand), ?_, fun b hb l => ?_, fun z m y hz hm hy lz lm q nq => ?_, ?_⟩
    · have : MainMeasCalc.norm ((recL (gl1 D) a).getD x [] ++ [((recL (gl1 D) a).getD m []).length]) ∈ D.2.flatMap (frc (recL (gl1 D) a) a) := by
        refine List.mem_flatMap.mpr ⟨_, q, ?_⟩
        rw [frc, if_pos ⟨rfl, rfl, rfl, lx, lm⟩]; exact List.mem_singleton_self _
      rw [no] at this; exact absurd this List.not_mem_nil
    · rw [e0, val_norm, val_snoc, W_z]
    · have := m2 _ (c1 b hb l)
      rwa [val_norm, val_snoc, W_z] at this
    · have := m2 _ (c2 z m y hz lz lm q nq)
      rwa [val_norm, val_snoc] at this
    · rcases c3 _ m1 with ⟨b, hb, l, e⟩ | ⟨z, m, y, hz, hm, hy, lz, lm, q, nq, e⟩
      · exact .inl ⟨b, hb, l, by rw [e, val_norm, val_snoc, W_z]⟩
      · exact .inr ⟨z, m, y, hz, hm, hy, lz, lm, q, nq, by rw [e, val_norm, val_snoc]⟩

/-! ### The names of the least copy have the facts of D -/

section
variable {J : Type v} [LinearOrder J] {D : Dat}

/-- **If letters in a well-ordered world have the facts of D, so have the letters of the least copy, and they are not larger.** -/
theorem lf_tau [WellFoundedLT J] (S : ShF D) (P5 : ∀ a, Tru D (5, a, a, a) → Lt D a) (P6 : ∀ x m y, Tru D (6, x, m, y) → Lp D x ∧ Lp D m ∧ Lp D y)
    {t : ℕ → Nm J} (H : LF D t) : LF D (tau J D) ∧ ∀ a, Lp D a → nlt (t a) (tau J D a) = false := by
  obtain ⟨o, lo, t5⟩ := S.2.2.2.1
  have ho : Lp D o := ⟨lo, P5 o t5⟩
  have F : Real (Lp D) (fun x m y => Tru D (6, x, m, y)) o fun a => xp (t a) := by
    refine ⟨?_, fun a b ha hb l => (xp_lt _ _).mpr (H.lt a b ha hb l), fun x m y hx hm hy => ?_⟩
    · rw [(H.om o ho).mpr t5, xp_fn, Nat.cast_zero]
    · exact (H.pw x m y hx hm hy).symm.trans (xp_pw _ _ _)
  have uo (a : ℕ) (ha : Lp D a) (q : Tru D (5, a, a, a)) : a = o := by
    have e := ((H.om a ha).mpr q).trans ((H.om o ho).mpr t5).symm
    rcases lt_trichotomy a o with c | c | c
    · exact absurd (congrArg xp e) (F.mono a o ha ho c).ne
    · exact c
    · exact absurd (congrArg xp e).symm (F.mono o a ho ha c).ne
  have fo (a : ℕ) (ha : Lp D a) (ne : a ≠ o) : o < a := by
    refine lt_of_le_of_ne (not_lt.mp fun c => ?_) ne.symm
    have := F.mono a o ha ho c
    rw [F.zero] at this; exact not_lt_zero this
  obtain ⟨R, le⟩ := greedy F ho (gl_greedy ho t5 uo fo P6)
  have xt (a : ℕ) : xp (tau J D a) = val.{v} (gl D a) := xp_none _
  refine ⟨⟨fun a ha => Prod.ext rfl (gl_norm D ha.1), fun a b ha hb l => (xp_lt _ _).mp ?_, fun a ha => ?_, fun x m y hx hm hy => ?_⟩, fun a ha => ?_⟩
  · rw [xt, xt]; exact R.mono a b ha hb l
  · constructor
    · intro e
      have : val.{v} (gl D a) = 0 := by rw [← xt, e, xp_fn, Nat.cast_zero]
      by_contra c
      have ne : a ≠ o := fun e => c (e ▸ t5)
      have := R.mono o a ho ha (fo a ha ne)
      simp only [R.zero] at this
      exact this.ne' (by assumption)
    · intro q
      obtain rfl := uo a ha q
      have : nf (tau J D a) = fn 0 := (xp_mark _ 0).mp (by rw [xt, Nat.cast_zero]; exact R.zero)
      rw [← this]; exact Prod.ext rfl (gl_norm D ha.1).symm
  · refine (xp_pw _ _ _).trans ?_
    rw [xt, xt, xt]; exact (R.pw x m y hx hm hy).symm
  · rw [← Bool.not_eq_true, ← xp_lt, not_lt, xt]; exact le a ha

/-- Tests do not depend on the world, if there are no seeds. -/
theorem tau_alike (J : Type v) (J' : Type w) [LinearOrder J] [LinearOrder J'] (D : Dat) (S : ℕ → Prop) : Alike (tau J D) (tau J' D) S := by
  refine ⟨⟨fun a b _ _ => Iff.rfl, fun a b c _ _ _ => ?_⟩, fun a _ => ?_⟩
  swap
  · exact Prod.ext_iff.trans (Iff.trans (and_iff_right rfl) (Iff.symm (Prod.ext_iff.trans (and_iff_right rfl))))
  · refine exists_congr fun j => and_congr ?_ ?_
    · exact Prod.ext_iff.trans (Iff.trans (and_iff_right rfl) (Iff.symm (Prod.ext_iff.trans (and_iff_right rfl))))
    · exact Prod.ext_iff.trans (Iff.trans (and_iff_right rfl) (Iff.symm (Prod.ext_iff.trans (and_iff_right rfl))))

end

/-- **The patterns**: D is the list of the facts of its own names, and has the right form. -/
def CPf (D : Dat) : Prop := D = typF ((List.range D.1).map (nmF ℕ D)) ∧ ShF D

instance (D : Dat) : Decidable (CPf D) := by unfold CPf; infer_instance

theorem E_nm {I : Type v} (f : ℕ → Tx I) {n a : ℕ} (ha : a < n) : E ((List.range n).map f) a = f a := by
  rw [E, List.getD_eq_getElem _ _ (by simpa using ha)]; simp

theorem CPf.full {D : Dat} (P : CPf D) : Fu D := by rw [P.1]; exact typF_full _
theorem CPf.wf {D : Dat} (P : CPf D) : Wf D := by rw [P.1]; exact typF_wf _

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

/-- **The facts of a copy are the facts of the names, and the names are not above the copy.** -/
theorem facts_of_copy [WellFoundedLT J] {D : Dat} (F : Fu D) (W : Wf D) (S : ShF D) {z : Fin D.1 → (times r h).Iter J} (H : CopF r h D z) :
    (∀ c : Cd, c.1 < 7 → In D.1 c → (Tru D c ↔ tsf c.1 (nmF ℕ D c.2.1) (nmF ℕ D c.2.2.1) (nmF ℕ D c.2.2.2))) ∧ LF D (tau J D) ∧
      ∀ a < D.1, ptx r h (nmF J D a) ≤ px r h z a := by
  have T (c : Cd) (k : c.1 < 7) (hc : In D.1 c) := copF_tru r h F H c k hc
  obtain ⟨t, L, K⟩ := readF r h F S H
  have li {p : (times r h).Iter J} {a : ℕ} (ha : a < D.1) (e : px r h z a = p) (i : IndA r h p ∧ IndM r h p) : Lp D a :=
    ⟨ha, (T (3, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr (by rw [← e] at i; exact i.1), (T (4, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr (by rw [← e] at i; exact i.2)⟩
  have P5 (a : ℕ) (q : Tru D (5, a, a, a)) : Lt D a := by
    have hc := (W _ q).2
    have e : px r h z a = ptx r h [[fn 0]] := (T (5, a, a, a) (by norm_num) hc).mp q
    exact (li hc.1 e ⟨indA_one r h _, indM_let r h _⟩).2
  have P6 (x m y : ℕ) (q : Tru D (6, x, m, y)) : Lp D x ∧ Lp D m ∧ Lp D y := by
    have hc := (W _ q).2
    obtain ⟨t, j, e1, e2, e3⟩ : PwT r h (px r h z x) (px r h z m) (px r h z y) := (T (6, x, m, y) (by norm_num) hc).mp q
    exact ⟨li hc.1 e1 ⟨indA_one r h _, indM_let r h _⟩, li hc.2.1 e2 ⟨indA_one r h _, indM_let r h _⟩, li hc.2.2 e3 ⟨indA_one r h _, indM_let r h _⟩⟩
  obtain ⟨L', le⟩ := lf_tau S P5 P6 L
  refine ⟨fun c k hc => ?_, L', fun a ha => ?_⟩
  · rw [T c k hc, (K _ hc.1).1, (K _ hc.2.1).1, (K _ hc.2.2).1, relf_tsf, tsf_sub (L.alike L') c.1 (K _ hc.1).2 (K _ hc.2.1).2 (K _ hc.2.2).2]
    exact tsf_sub (tau_alike J ℕ D _) c.1 (K _ hc.1).2 (K _ hc.2.1).2 (K _ hc.2.2).2
  · rw [(K a ha).1]
    exact MainMeasPrd.sub_le r h fun M hM b hb => le b ((K a ha).2 M hM b hb)

/-- **In every world the names of a pattern are a copy.** -/
theorem names_copy {D : Dat} (P : CPf D) : CopF r h D fun a : Fin D.1 => ptx r h (nmF J D a) := by
  intro f hf hc
  rw [relf_tsf]
  have := hf
  rw [P.1] at this
  obtain ⟨⟨k, -⟩, e⟩ := mem_typF.mp this
  rw [E_nm _ hc.1, E_nm _ hc.2.1, E_nm _ hc.2.2] at e
  rw [e]
  exact tsf_sub (S := fun _ => True) (tau_alike J ℕ D _) f.1.1 (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)

/-- **They are the least copy.** -/
theorem names_least [WellFoundedLT J] {D : Dat} (P : CPf D) {z : Fin D.1 → (times r h).Iter J} (H : CopF r h D z) :
    (fun a : Fin D.1 => ptx r h (nmF J D a)) ≤ z := fun a => by
  have := (facts_of_copy r h P.full P.wf P.2 H).2.2 a a.2
  rwa [px_eq r h z a.2] at this

/-- **The copies of a pattern are the choices of letters with its facts on letters.** -/
theorem cop_charF {D : Dat} (P : CPf D) (z : Fin D.1 → (times r h).Iter J) :
    CopF r h D z ↔ ∃ t : ℕ → Nm J, LF D t ∧ z = fun a : Fin D.1 => ptx r h (sub t (wd D a)) := by
  constructor
  · intro H
    obtain ⟨t, L, K⟩ := readF r h P.full P.2 H
    exact ⟨t, L, funext fun a => (px_eq r h z a.2).symm.trans (K a a.2).1⟩
  · rintro ⟨t, L, rfl⟩
    obtain ⟨-, L', -⟩ := facts_of_copy r h P.full P.wf P.2 (names_copy r h (J := ℕ) P)
    obtain ⟨_, -, K⟩ := readF r h P.full P.2 (names_copy r h (J := ℕ) P)
    intro f hf hc
    rw [relf_tsf, tsf_sub (L.alike L') f.1.1 (K _ hc.1).2 (K _ hc.2.1).2 (K _ hc.2.2).2, ← relf_tsf r h]
    exact names_copy r h (J := ℕ) P f hf hc

end

end LogicUnity.CrossRepo.MainMeasFrl
