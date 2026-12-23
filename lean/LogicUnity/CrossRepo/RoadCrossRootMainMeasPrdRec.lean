import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdProg

/-!
# Which maps carry copies to copies

* `ren_lt`, `copy_ren`: renaming the seeds by an increasing map keeps the order of the points and carries copies to copies.
* `dv`: a pattern for a finite list of names in which every name is a letter, 0, 1, or a sum or product of names with smaller numbers.
* `rigid`: **a map that carries the copies of all patterns to copies is a renaming of the seeds** by an increasing map.
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasSum (Tm)
open LogicUnity.CrossRepo.MainMeasExp (mj codes mem_codes nlt_iff)
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nf_idem nf_iff nlt ren nlt_ren)
open LogicUnity.CrossRepo.MainMeasFin

set_option autoImplicit false

universe u v w

/-! ### Renaming -/

/-- Renaming the seeds. -/
def rnx {I : Type v} {J : Type w} (σ : I → J) (N : Tx I) : Tx J := N.map (List.map (ren σ))

theorem rnx_sub {I : Type v} {J : Type w} (σ : I → J) (t : ℕ → Nm I) (W : Wd) : rnx σ (sub t W) = sub (fun a => ren σ (t a)) W := by
  simp [rnx, sub, Function.comp_def]

section
variable {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

omit [LinearOrder I] in
/-- Every name is a word. -/
theorem as_sub (N : Tx I) (l : List (Nm I)) (H : N.flatten ⊆ l) : ∃ W : Wd, sub (fun k => l.getD k (none, [])) W = N := by
  classical
  refine ⟨N.map (List.map fun t => l.idxOf t), ?_⟩
  rw [sub, List.map_map]
  refine (List.map_congr_left fun L hL => ?_).trans (List.map_id _)
  rw [Function.comp_apply, List.map_map]
  refine (List.map_congr_left fun t ht => ?_).trans (List.map_id _)
  have m : t ∈ l := H (List.mem_flatten.mpr ⟨L, hL, ht⟩)
  have k := List.idxOf_lt_length_of_mem m
  simp [List.getD, List.getElem?_eq_getElem k]

theorem ren_cmpx {σ : I → J} (hσ : StrictMono σ) (N N' : Tx I) : cmpx (rnx σ N) (rnx σ N') = true ↔ cmpx N N' = true := by
  obtain ⟨W, e⟩ := as_sub N (N.flatten ++ N'.flatten) (List.subset_append_left _ _)
  obtain ⟨W', e'⟩ := as_sub N' (N.flatten ++ N'.flatten) (List.subset_append_right _ _)
  generalize (fun k => (N.flatten ++ N'.flatten).getD k (none, [])) = τ at e e'
  have := tst_tr (τ := fun a => ren σ (τ a)) (τ' := τ) (S := fun _ => True) (fun a b _ _ => by rw [nlt_ren hσ]) (w := fun a => if a = 0 then W else W')
    (c := (0, 0, 1, 0)) fun _ _ _ _ _ _ => trivial
  rw [← e, ← e', rnx_sub, rnx_sub]
  exact this

variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ')

/-- **Renaming keeps the order.** -/
theorem ren_lt {σ : I → J} (hσ : StrictMono σ) (N N' : Tx I) : ptx r' h' (rnx σ N) < ptx r' h' (rnx σ N') ↔ ptx r h N < ptx r h N' := by
  rw [← cmpx_iff, ← cmpx_iff, ren_cmpx hσ]

theorem ren_eq {σ : I → J} (hσ : StrictMono σ) (N N' : Tx I) : ptx r' h' (rnx σ N) = ptx r' h' (rnx σ N') ↔ ptx r h N = ptx r h N' := by
  simp only [le_antisymm_iff, ← not_lt, ren_lt r h r' h' hσ]

omit [LinearOrder I] [LinearOrder J] in
theorem ren_inj {σ : I → J} (hσ : Function.Injective σ) {t t' : Nm I} (e : ren σ t = ren σ t') : t = t' :=
  Prod.ext (Option.map_injective hσ (congrArg Prod.fst e)) (show (ren σ t).2 = (ren σ t').2 from congrArg (fun x => x.2) e)

omit [LinearOrder I] [LinearOrder J] in
theorem ren_fn (σ : I → J) (j : ℕ) : ren σ (fn j) = fn j := rfl

omit [LinearOrder I] [LinearOrder J] in
theorem ren_mj (σ : I → J) (j : ℕ) (t : Nm I) : ren σ (mj j t) = mj j (ren σ t) := rfl

theorem em_ren {σ : I → J} (hσ : StrictMono σ) (t m t' : Nm I) : Em (ren σ t) (ren σ m) (ren σ t') ↔ Em t m t' := by
  refine exists_congr fun j => and_congr ⟨fun e => ren_inj hσ.injective e, fun e => by rw [e, ren_fn]⟩ ?_
  rw [← ren_mj]
  exact ⟨fun e => ren_inj hσ.injective e, fun e => by rw [e]⟩

theorem lt_ren {D : Dat} {t : ℕ → Nm I} (H : LT D t) {σ : I → J} (hσ : StrictMono σ) : LT D fun a => ren σ (t a) := by
  refine ⟨fun a => ?_, fun f hf => ⟨fun k a b => ?_, fun k => (H.2 f hf).2.1 k, fun k => ?_⟩⟩
  · exact congrArg (ren σ) (H.1 a)
  · rw [nlt_ren hσ]; exact (H.2 f hf).1 k a b
  · rw [em_ren hσ]; exact (H.2 f hf).2.2 k

/-- **Renaming carries copies to copies.** -/
theorem copy_ren {D : Dat} (G : Good D) {σ : I → J} (hσ : StrictMono σ) {g : (times r h).Iter I → (times r' h').Iter J}
    (e : ∀ N, g (ptx r h N) = ptx r' h' (rnx σ N)) {x : Fin D.1 → (times r h).Iter I} (H : CopT r h D x) : CopT r' h' D (g ∘ x) := by
  obtain ⟨S, t, L, rfl⟩ := (cop_iff r h G x).mp H
  exact (cop_iff r' h' G _).mpr ⟨S, _, lt_ren L hσ, funext fun a => (e _).trans (by rw [rnx_sub]; rfl)⟩

/-! ### Lists of names -/

/-- The entry with the number a. -/
def E (v : List (Tx I)) (a : ℕ) : Tx I := v.getD a []

/-- The entry is a letter. -/
def Le (v : List (Tx I)) (a : ℕ) : Prop := ∃ t, E v a = [[t]]

/-- The entry N with the number a is a letter, 0, 1, or a sum or a product of entries with smaller numbers. -/
def Bl (v : List (Tx I)) (a : ℕ) (N : Tx I) : Prop := (∃ t, N = [[t]]) ∨ N = [] ∨ N = [[]] ∨
  (∃ b < a, ∃ c < a, ∃ B C, v[b]? = some B ∧ v[c]? = some C ∧ N = B ++ C ∧ N.length ≠ 1) ∨
  ∃ b < a, ∃ c < a, ∃ B C, v[b]? = some [B] ∧ v[c]? = some [C] ∧ N = [B ++ C]

def Cls (v : List (Tx I)) : Prop := ∀ a N, v[a]? = some N → Bl v a N

omit [LinearOrder I] in
theorem Cls.app {v w : List (Tx I)} (hv : Cls v) (hw : Cls w) : Cls (v ++ w) := by
  intro a N e
  have l {b : ℕ} {B : Tx I} (e : v[b]? = some B) : (v ++ w)[b]? = some B := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e
  have m {b : ℕ} {B : Tx I} (e : w[b]? = some B) : (v ++ w)[v.length + b]? = some B := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact e
  by_cases k : a < v.length
  · rw [List.getElem?_append_left k] at e
    rcases hv a N e with c | c | c | ⟨b, hb, d, hd, B, C, e1, e2, e3⟩ | ⟨b, hb, d, hd, B, C, e1, e2, e3⟩
    exacts [.inl c, .inr (.inl c), .inr (.inr (.inl c)), .inr (.inr (.inr (.inl ⟨b, hb, d, hd, B, C, l e1, l e2, e3⟩))),
      .inr (.inr (.inr (.inr ⟨b, hb, d, hd, B, C, l e1, l e2, e3⟩)))]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp k)
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at e
    rcases hw a N e with c | c | c | ⟨b, hb, d, hd, B, C, e1, e2, e3⟩ | ⟨b, hb, d, hd, B, C, e1, e2, e3⟩
    exacts [.inl c, .inr (.inl c), .inr (.inr (.inl c)),
      .inr (.inr (.inr (.inl ⟨_, Nat.add_lt_add_left hb _, _, Nat.add_lt_add_left hd _, B, C, m e1, m e2, e3⟩))),
      .inr (.inr (.inr (.inr ⟨_, Nat.add_lt_add_left hb _, _, Nat.add_lt_add_left hd _, B, C, m e1, m e2, e3⟩)))]

omit [LinearOrder I] in
/-- Add one entry. -/
theorem Cls.snoc {v : List (Tx I)} (hv : Cls v) {N : Tx I} (H : Bl v v.length N) : Cls (v ++ [N]) := by
  intro a K e
  have l {b : ℕ} {B : Tx I} (e : v[b]? = some B) : (v ++ [N])[b]? = some B := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e
  have go {a : ℕ} {K : Tx I} (H : Bl v a K) : Bl (v ++ [N]) a K := by
    rcases H with c | c | c | ⟨b, hb, d, hd, B, C, e1, e2, e3⟩ | ⟨b, hb, d, hd, B, C, e1, e2, e3⟩
    exacts [.inl c, .inr (.inl c), .inr (.inr (.inl c)), .inr (.inr (.inr (.inl ⟨b, hb, d, hd, B, C, l e1, l e2, e3⟩))),
      .inr (.inr (.inr (.inr ⟨b, hb, d, hd, B, C, l e1, l e2, e3⟩)))]
  by_cases k : a < v.length
  · rw [List.getElem?_append_left k] at e; exact go (hv a K e)
  · have la := (List.getElem?_eq_some_iff.mp e).1
    rw [List.length_append, List.length_singleton] at la
    obtain rfl : a = v.length := by omega
    rw [List.getElem?_append_right le_rfl, Nat.sub_self] at e
    rw [← Option.some.inj e]; exact go H

omit [LinearOrder I] in
theorem cls_letter (t : Nm I) : Cls [([[t]] : Tx I)] := (show Cls ([] : List (Tx I)) from fun a N e => absurd e (by simp)).snoc (.inl ⟨t, rfl⟩)

omit [LinearOrder I] in
theorem get_of_mem {v : List (Tx I)} {N : Tx I} (hN : N ∈ v) : ∃ a < v.length, v[a]? = some N := by
  obtain ⟨a, ha, e⟩ := List.getElem_of_mem hN
  exact ⟨a, ha, by rw [List.getElem?_eq_getElem ha, e]⟩

omit [LinearOrder I] in
/-- **Every name lies in such a list**, and the list has no other terms. -/
theorem cls_ex (N : Tx I) : ∃ v, Cls v ∧ N ∈ v ∧ ∀ K ∈ v, K.flatten ⊆ N.flatten := by
  have nil : Cls ([] : List (Tx I)) := fun a N e => absurd e (by simp)
  have one (L : Tm I) : ∃ v, Cls v ∧ ([L] : Tx I) ∈ v ∧ ∀ K ∈ v, K.flatten ⊆ L := by
    induction L with
    | nil => exact ⟨[] ++ [[[]]], nil.snoc (.inr (.inr (.inl rfl))), by simp, by simp⟩
    | cons t L ih =>
      obtain ⟨v, c, m, s⟩ := ih
      have c1 := (cls_letter t).app c
      obtain ⟨b, hb, e1⟩ := get_of_mem (v := [[[t]]] ++ v) (N := [[t]]) (by simp)
      obtain ⟨d, hd, e2⟩ := get_of_mem (v := [[[t]]] ++ v) (N := [L]) (by simp [m])
      refine ⟨_, c1.snoc (N := [[t] ++ L]) (.inr (.inr (.inr (.inr ⟨b, hb, d, hd, _, _, e1, e2, rfl⟩)))), by simp, fun K hK => ?_⟩
      rcases List.mem_append.mp hK with hK | hK
      · rcases List.mem_append.mp hK with hK | hK
        · rw [List.mem_singleton.mp hK]; simp
        · exact (s K hK).trans (List.subset_cons_self _ _)
      · rw [List.mem_singleton.mp hK]; simp
  induction N with
  | nil => exact ⟨[] ++ [[]], nil.snoc (.inr (.inl rfl)), by simp, by simp⟩
  | cons L N ih =>
    obtain ⟨v, c, m, s⟩ := ih
    obtain ⟨w, c', m', s'⟩ := one L
    have s2 : ∀ K ∈ w ++ v, K.flatten ⊆ (L :: N).flatten := fun K hK => by
      rw [List.flatten_cons]
      rcases List.mem_append.mp hK with hK | hK
      exacts [(s' K hK).trans (List.subset_append_left _ _), (s K hK).trans (List.subset_append_right _ _)]
    cases N with
    | nil => exact ⟨w, c', m', fun K hK => s2 K (List.mem_append_left _ hK)⟩
    | cons K N =>
      obtain ⟨b, hb, e1⟩ := get_of_mem (v := w ++ v) (N := [L]) (by simp [m'])
      obtain ⟨d, hd, e2⟩ := get_of_mem (v := w ++ v) (N := K :: N) (by simp [m])
      refine ⟨_, (c'.app c).snoc (N := [L] ++ K :: N) (.inr (.inr (.inr (.inl ⟨b, hb, d, hd, _, _, e1, e2, rfl, by simp⟩)))), by simp, fun M hM => ?_⟩
      rcases List.mem_append.mp hM with hM | hM
      · exact s2 M hM
      · rw [List.mem_singleton.mp hM]; exact fun _ h => h

/-- ω, ω^ω and ω^(ω^ω). -/
def base : List (Tx I) := [[[fn 0]], [[mj 0 (fn 0)]], [[mj 1 (fn 0)]]]

omit [LinearOrder I] in
/-- A list that starts with these three and contains given names. -/
theorem cls_all (l : List (Tx I)) : ∃ v, Cls (base ++ v) ∧ (∀ N ∈ l, N ∈ base ++ v) ∧ ∀ K ∈ v, ∀ t ∈ K.flatten, ∃ N ∈ l, t ∈ N.flatten := by
  induction l with
  | nil =>
    refine ⟨[], ?_, fun N hN => absurd hN List.not_mem_nil, fun K hK => absurd hK List.not_mem_nil⟩
    exact ((cls_letter _).app ((cls_letter _).app (cls_letter _)))
  | cons N l ih =>
    obtain ⟨v, c, m, s⟩ := ih
    obtain ⟨w, c', m', s'⟩ := cls_ex N
    refine ⟨v ++ w, by rw [← List.append_assoc]; exact c.app c', fun K hK => ?_, fun K hK t ht => ?_⟩
    · rw [← List.append_assoc]
      rcases List.mem_cons.mp hK with rfl | hK
      exacts [List.mem_append_right _ m', List.mem_append_left _ (m K hK)]
    · rcases List.mem_append.mp hK with hK | hK
      · obtain ⟨M, hM, h⟩ := s K hK t ht
        exact ⟨M, List.mem_cons_of_mem _ hM, h⟩
      · exact ⟨N, List.mem_cons_self, s' K hK ht⟩

/-! ### The pattern of such a list -/

/-- The facts of the pattern. Only facts on the order and on "closed" can be negative. -/
inductive Fv (v : List (Tx I)) : Cd × Bool → Prop
  | ord {a b : ℕ} {s : Bool} : a < v.length → b < v.length → Le v a → Le v b → (s = true ↔ ptx r h (E v a) < ptx r h (E v b)) → Fv v ((0, a, b, a), s)
  | sum {a b c : ℕ} : a < v.length → b < v.length → c < v.length → E v c = E v a ++ E v b → (E v c).length ≠ 1 → Fv v ((1, a, b, c), true)
  | prd {a b c : ℕ} {A B : Tm I} : a < v.length → b < v.length → c < v.length → E v a = [A] → E v b = [B] → E v c = [A ++ B] → Fv v ((2, a, b, c), true)
  | ina {a : ℕ} : a < v.length → (E v a).length = 1 → Fv v ((3, a, a, a), true)
  | inm {a : ℕ} : a < v.length → Le v a → Fv v ((4, a, a, a), true)
  | clo {a : ℕ} {s : Bool} : a < v.length → Le v a → (s = true ↔ ClT r h (ptx r h (E v a))) → Fv v ((5, a, a, a), s)
  | pow {a b c j : ℕ} {t : Nm I} : a < v.length → b < v.length → c < v.length → E v a = [[t]] → E v b = [[fn j]] → E v c = [[mj j t]] →
      Fv v ((6, a, b, c), true)

open Classical in
/-- **The pattern.** -/
noncomputable def dv (v : List (Tx I)) : Dat :=
  (v.length, ((codes 2 v.length).flatMap fun c => [(c, true), (c, false)]).filter fun f => decide (Fv r h v f))

theorem mem_dv {v : List (Tx I)} {f : Cd × Bool} : f ∈ (dv r h v).2 ↔ Fv r h v f := by
  classical
  simp only [dv, List.mem_filter, decide_eq_true_eq, List.mem_flatMap, mem_codes]
  refine ⟨fun H => H.2, fun H => ⟨⟨f.1, ?_, ?_⟩, H⟩⟩
  · cases H with
    | ord a b => exact ⟨by norm_num, a, b, a⟩
    | sum a b c => exact ⟨by norm_num, a, b, c⟩
    | prd a b c => exact ⟨by norm_num, a, b, c⟩
    | ina a => exact ⟨by norm_num, a, a, a⟩
    | inm a => exact ⟨by norm_num, a, a, a⟩
    | clo a => exact ⟨by norm_num, a, a, a⟩
    | pow a b c => exact ⟨by norm_num, a, b, c⟩
  · obtain ⟨c, _ | _⟩ := f <;> simp

theorem dv_lr {v : List (Tx I)} {a : ℕ} : Lr (dv r h v) a ↔ a < v.length ∧ Le v a := by
  constructor
  · rintro ⟨-, k⟩
    cases (mem_dv r h).mp k with
    | inm a b => exact ⟨a, b⟩
  · rintro ⟨ha, t, e⟩
    exact ⟨(mem_dv r h).mpr (.ina ha (by rw [e]; rfl)), (mem_dv r h).mpr (.inm ha ⟨t, e⟩)⟩

theorem dv_one {v : List (Tx I)} : ∀ (s : ℕ) {a : ℕ} {W : Wd}, (E v a).length = 1 → W ∈ (wrd (dv r h v) s).getD a [] → W.length = 1
  | 0, _, _, _, hW => absurd hW (by simp [wrd])
  | s+1, a, W, l, hW => by
    rcases wrd_cases hW with ⟨-, rfl⟩ | ⟨m, -⟩ | ⟨-, -, rfl⟩ | ⟨b, c, A, B, m, -⟩ | ⟨b, c, A, B, -, -, -, rfl⟩
    · rfl
    · cases (mem_dv r h).mp m with
      | sum _ _ _ _ n => exact absurd l n
    · rfl
    · cases (mem_dv r h).mp m with
      | sum _ _ _ _ n => exact absurd l n
    · rfl

omit [LinearOrder I] in
theorem E_get {v : List (Tx I)} {a : ℕ} {N : Tx I} (e : v[a]? = some N) : a < v.length ∧ E v a = N :=
  ⟨(List.getElem?_eq_some_iff.mp e).1, by simp [E, List.getD, e]⟩

/-- Every entry gets a word. -/
theorem dv_word {v : List (Tx I)} (C : Cls v) : ∀ (s a : ℕ), a < s → a < v.length → (wrd (dv r h v) s).getD a [] ≠ []
  | 0, _, l, _ => absurd l (Nat.not_lt_zero _)
  | s+1, a, l, ha => by
    have ih := dv_word C s
    have m {f : Cd × Bool} (H : Fv r h v f) : f ∈ (dv r h v).2 := (mem_dv r h).mpr H
    have ea : E v a = v[a] := by simp [E, List.getD, ha]
    rw [wrd_get s (show a < (dv r h v).1 from ha)]
    suffices H : ∃ W, W ∈ w0 (dv r h v) a ++ (dv r h v).2.flatMap (w1 (wrd (dv r h v) s) a) by
      obtain ⟨W, hW⟩ := H
      cases e : w0 (dv r h v) a ++ (dv r h v).2.flatMap (w1 (wrd (dv r h v) s) a) with
      | nil => rw [e] at hW; exact absurd hW List.not_mem_nil
      | cons K l => simp
    have B := C a _ (List.getElem?_eq_getElem ha)
    rw [← ea] at B
    rcases B with ⟨t, e⟩ | e | e | ⟨b, hb, c, hc, B, B', e1, e2, e3, e4⟩ | ⟨b, hb, c, hc, B, B', e1, e2, e3⟩
    · refine ⟨[[a]], List.mem_append_left _ (List.mem_append_left _ ?_)⟩
      rw [if_pos ((dv_lr r h).mpr ⟨ha, t, e⟩)]; exact List.mem_singleton_self _
    · refine ⟨[], List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ ?_))⟩
      rw [if_pos (m (.sum ha ha ha (by rw [e]; rfl) (by rw [e]; simp)))]; exact List.mem_singleton_self _
    · refine ⟨[[]], List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ ?_))⟩
      rw [if_pos ⟨m (.prd ha ha ha e e (by rw [e]; rfl)), m (.ina ha (by rw [e]; rfl))⟩]; exact List.mem_singleton_self _
    · obtain ⟨lb, eb⟩ := E_get e1
      obtain ⟨lc, ec⟩ := E_get e2
      obtain ⟨W, hW⟩ := List.exists_mem_of_ne_nil _ (ih b (by omega) lb)
      obtain ⟨W', hW'⟩ := List.exists_mem_of_ne_nil _ (ih c (by omega) lc)
      refine ⟨W ++ W', List.mem_append_right _ (List.mem_flatMap.mpr ⟨((1, b, c, a), true), m (.sum lb lc ha (by rw [e3, eb, ec]) e4), ?_⟩)⟩
      rw [w1, if_pos ⟨rfl, rfl⟩, if_pos rfl]
      exact List.mem_flatMap.mpr ⟨W, hW, List.mem_map_of_mem hW'⟩
    · obtain ⟨lb, eb⟩ := E_get e1
      obtain ⟨lc, ec⟩ := E_get e2
      obtain ⟨W, hW⟩ := List.exists_mem_of_ne_nil _ (ih b (by omega) lb)
      obtain ⟨W', hW'⟩ := List.exists_mem_of_ne_nil _ (ih c (by omega) lc)
      refine ⟨[W.flatten ++ W'.flatten], List.mem_append_right _ (List.mem_flatMap.mpr ⟨((2, b, c, a), true), m (.prd lb lc ha eb ec e3), ?_⟩)⟩
      rw [w1, if_pos ⟨rfl, rfl⟩, if_neg (by norm_num), if_pos rfl]
      refine List.mem_flatMap.mpr ⟨W, hW, List.mem_flatMap.mpr ⟨W', hW', ?_⟩⟩
      rw [if_pos ⟨dv_one r h s (by rw [eb]; rfl) hW, dv_one r h s (by rw [ec]; rfl) hW'⟩]; exact List.mem_singleton_self _

theorem dv_good {v : List (Tx I)} (C : Cls (base ++ v)) : Good (dv r h (base ++ v)) := by
  have m {f : Cd × Bool} (H : Fv r h (base ++ v) f) : f ∈ (dv r h (base ++ v)).2 := (mem_dv r h).mpr H
  have l0 : 0 < (base ++ v).length := by simp [base]
  have l1 : 1 < (base ++ v).length := by simp [base]
  have l2 : 2 < (base ++ v).length := by simp [base]
  refine ⟨fun a ha => dv_word r h C _ a ha ha, fun a ha b hb la lb _ => ?_, fun f hf => ?_⟩
  · classical
    exact ⟨((0, a, b, a), decide (ptx r h (E (base ++ v) a) < ptx r h (E (base ++ v) b))),
      m (.ord ha hb ((dv_lr r h).mp la).2 ((dv_lr r h).mp lb).2 decide_eq_true_iff), rfl, rfl, rfl⟩
  · have no {k : ℕ} {P : Prop} {i : ℕ} (n : k ≠ i) : k = i → P := fun e => absurd e n
    have hf' := (mem_dv r h).mp hf
    cases hf' with
    | ord a b => exact ⟨by norm_num, ⟨a, b, a⟩, no (by norm_num), no (by norm_num)⟩
    | sum a b c => exact ⟨by norm_num, ⟨a, b, c⟩, no (by norm_num), no (by norm_num)⟩
    | prd a b c => exact ⟨by norm_num, ⟨a, b, c⟩, no (by norm_num), no (by norm_num)⟩
    | ina a => exact ⟨by norm_num, ⟨a, a, a⟩, no (by norm_num), no (by norm_num)⟩
    | inm a => exact ⟨by norm_num, ⟨a, a, a⟩, no (by norm_num), no (by norm_num)⟩
    | clo a l => exact ⟨by norm_num, ⟨a, a, a⟩, fun _ => (dv_lr r h).mpr ⟨a, l⟩, no (by norm_num)⟩
    | pow a b c e1 e2 e3 =>
      refine ⟨by norm_num, ⟨a, b, c⟩, no (by norm_num), fun _ => ⟨⟨(dv_lr r h).mpr ⟨a, _, e1⟩, (dv_lr r h).mpr ⟨b, _, e2⟩, (dv_lr r h).mpr ⟨c, _, e3⟩⟩,
        ⟨_, hf, rfl, rfl, rfl⟩, m (.pow (t := fn 0) (j := 0) l0 l0 l1 rfl rfl rfl), m (.pow (t := fn 0) (j := 1) l0 l1 l2 rfl ?_ rfl)⟩⟩
      change ([[mj 0 (fn 0)]] : Tx I) = _
      rw [mj_zero]

/-- The names give a copy. -/
theorem dv_copy (v : List (Tx I)) : CopT r h (dv r h v) fun a => ptx r h (E v a) := by
  intro f hf hc
  have hf' := (mem_dv r h).mp hf
  cases hf' with
  | ord _ _ _ _ s => exact s.symm
  | sum _ _ _ e =>
    refine iff_of_true ?_ rfl
    change Add r h (ptx r h _) (ptx r h _) (ptx r h _)
    rw [addx_iff, addx, e]
  | prd _ _ _ e1 e2 e3 =>
    refine iff_of_true ?_ rfl
    change Mul r h (ptx r h _) (ptx r h _) (ptx r h _)
    rw [e1, e2, e3, mulx_iff, mul_one_word]
  | ina _ l =>
    refine iff_of_true ?_ rfl
    obtain ⟨L, e⟩ := List.length_eq_one_iff.mp l
    change IndA r h (ptx r h _)
    rw [e]; exact indA_one r h L
  | inm _ l =>
    refine iff_of_true ?_ rfl
    obtain ⟨t, e⟩ := l
    change IndM r h (ptx r h _)
    rw [e]; exact indM_let r h t
  | clo _ _ s => exact s.symm
  | pow _ _ _ e1 e2 e3 =>
    refine iff_of_true ?_ rfl
    change PwT r h (ptx r h _) (ptx r h _) (ptx r h _)
    rw [e1, e2, e3]; exact ⟨_, _, rfl, rfl, rfl⟩

/-! ### Rigidity -/

theorem ptx_nf (t : Nm I) : ptx r h [[t]] = ptx r h [[nf t]] := by
  refine ptx_eq r h fun F s g a b => ?_
  rw [evx_one, evx_one, ev_let h g (over_fl a _ List.mem_cons_self _ List.mem_cons_self), ev_let h g (over_fl b _ List.mem_cons_self _ List.mem_cons_self),
    MainMeasSum.ex_nf]

/-- **A map that carries the copies of all patterns to copies is a renaming of the seeds.** -/
theorem rigid {g : (times r h).Iter I → (times r' h').Iter J} (H : ∀ D, Good D → ∀ x, CopT r h D x → CopT r' h' D (g ∘ x)) :
    ∃ σ : I → J, StrictMono σ ∧ ∀ N, g (ptx r h N) = ptx r' h' (rnx σ N) := by
  -- a list of names, its pattern, and the letters of the two copies
  have key (l : List (Tx I)) : ∃ v : List (Tx I), (∀ N ∈ l, ∃ a < v.length, E v a = N) ∧ ∃ t t', LT (dv r h v) t ∧ LT (dv r h v) t' ∧ Good (dv r h v) ∧
      (E v 0 = [[fn 0]] ∧ t' 0 = fn 0) ∧ ∀ a < v.length, ptx r h (E v a) = ptx r h (sub t (wo (dv r h v) a)) ∧
        g (ptx r h (E v a)) = ptx r' h' (sub t' (wo (dv r h v) a)) := by
    obtain ⟨v, C, m, -⟩ := cls_all l
    have G := dv_good r h C
    have K := dv_copy r h (base ++ v)
    obtain ⟨-, t, L, e⟩ := (cop_iff r h G _).mp K
    obtain ⟨-, t', L', e'⟩ := (cop_iff r' h' G _).mp (H _ G _ K)
    have l0 : 0 < (base ++ v).length := by simp [base]
    have l1 : 1 < (base ++ v).length := by simp [base]
    have l2 : 2 < (base ++ v).length := by simp [base]
    refine ⟨base ++ v, fun N hN => ?_, t, t', L, L', G, ⟨rfl, L'.first ((mem_dv r h).mpr (.pow (t := fn 0) (j := 0) l0 l0 l1 rfl rfl rfl))
      ((mem_dv r h).mpr (.pow (t := fn 0) (j := 1) l0 l1 l2 rfl ?_ rfl))⟩, fun a ha => ⟨congrFun e ⟨a, ha⟩, congrFun e' ⟨a, ha⟩⟩⟩
    · obtain ⟨a, ha, e⟩ := get_of_mem (m N hN)
      exact ⟨a, ha, (E_get e).2⟩
    · change ([[mj 0 (fn 0)]] : Tx I) = _
      rw [mj_zero]
  -- letters go to letters
  have ex (τ : Nm I) : ∃ ρ : Nm J, nf ρ = ρ ∧ g (ptx r h [[τ]]) = ptx r' h' [[ρ]] := by
    obtain ⟨v, m, t, t', -, L', -, -, e⟩ := key [[[τ]]]
    obtain ⟨a, ha, ea⟩ := m _ List.mem_cons_self
    refine ⟨t' a, L'.1 a, ?_⟩
    have := (e a ha).2
    rwa [ea, wo_letter (D := dv r h v) ha ((dv_lr r h).mpr ⟨ha, τ, ea⟩)] at this
  choose G nG eG using ex
  have at' {v : List (Tx I)} {t : ℕ → Nm I} {t' : ℕ → Nm J} (L : LT (dv r h v) t) (L' : LT (dv r h v) t')
      (e : ∀ a < v.length, ptx r h (E v a) = ptx r h (sub t (wo (dv r h v) a)) ∧ g (ptx r h (E v a)) = ptx r' h' (sub t' (wo (dv r h v) a)))
      {a : ℕ} (ha : a < v.length) {τ : Nm I} (ea : E v a = [[τ]]) : t a = nf τ ∧ t' a = G τ := by
    have := e a ha
    rw [ea, wo_letter (D := dv r h v) ha ((dv_lr r h).mpr ⟨ha, τ, ea⟩)] at this
    exact ⟨((let_eq r h (nf_idem _) (L.1 _)).mp ((ptx_nf r h τ).symm.trans this.1)).symm, ((let_eq r' h' (nG _) (L'.1 _)).mp ((eG τ).symm.trans this.2)).symm⟩
  have G0 : G (fn 0) = fn 0 := by
    obtain ⟨v, m, t, t', L, L', -, ⟨e0, e0'⟩, e⟩ := key [[[fn 0]]]
    obtain ⟨a, ha, -⟩ := m _ List.mem_cons_self
    rw [← (at' L L' e (by omega) e0).2, e0']
  have Glt {τ τ' : Nm I} (l : nlt τ τ' = true) : nlt (G τ) (G τ') = true := by
    obtain ⟨v, m, t, t', L, L', -, -, e⟩ := key [[[τ]], [[τ']]]
    obtain ⟨a, ha, ea⟩ := m [[τ]] (by simp)
    obtain ⟨b, hb, eb⟩ := m [[τ']] (by simp)
    have f : ((0, a, b, a), true) ∈ (dv r h v).2 := (mem_dv r h).mpr (.ord ha hb ⟨_, ea⟩ ⟨_, eb⟩ (iff_of_true rfl (by rw [ea, eb, let_lt]; exact l)))
    have := ((L'.2 _ f).1 rfl ((dv_lr r h).mpr ⟨ha, _, ea⟩) ((dv_lr r h).mpr ⟨hb, _, eb⟩)).mpr rfl
    rw [← (at' L L' e ha ea).2, ← (at' L L' e hb eb).2]; exact this
  have Gcl (i : I) : (G (some i, [])).2 = [] := by
    obtain ⟨v, m, t, t', L, L', -, -, e⟩ := key [[[(some i, [])]]]
    obtain ⟨a, ha, ea⟩ := m _ List.mem_cons_self
    have f : ((5, a, a, a), true) ∈ (dv r h v).2 := (mem_dv r h).mpr (.clo ha ⟨_, ea⟩ (iff_of_true rfl (by rw [ea, let_cl r h rfl])))
    rw [← (at' L L' e ha ea).2]; exact ((L'.2 _ f).2.1 rfl).mpr rfl
  have Gmj {τ : Nm I} {j : ℕ} (ej : G (fn j) = fn j) : G (mj j τ) = mj j (G τ) := by
    obtain ⟨v, m, t, t', L, L', -, -, e⟩ := key [[[τ]], [[fn j]], [[mj j τ]]]
    obtain ⟨a, ha, ea⟩ := m [[τ]] (by simp)
    obtain ⟨b, hb, eb⟩ := m [[fn j]] (by simp)
    obtain ⟨c, hc, ec⟩ := m [[mj j τ]] (by simp)
    have f : ((6, a, b, c), true) ∈ (dv r h v).2 := (mem_dv r h).mpr (.pow ha hb hc ea eb ec)
    obtain ⟨i, e1, e2⟩ := ((L'.2 _ f).2.2 rfl).mpr rfl
    simp only at e1 e2
    rw [(at' L L' e hb eb).2, ej] at e1
    rw [(at' L L' e hc ec).2, (at' L L' e ha ea).2, ← fn_inj e1] at e2
    exact e2
  have Gfn (j : ℕ) : G (fn j) = fn j := by
    induction j with
    | zero => exact G0
    | succ j ih => rw [← mj_zero, Gmj G0, ih, mj_zero]
  -- seeds go to seeds
  have sd (i : I) : ∃ j : J, G (some i, []) = (some j, []) := by
    have l : nlt (fn 0) (G (some i, [])) = true := by rw [← G0]; exact Glt rfl
    have c := Gcl i
    generalize G (some i, []) = ρ at *
    obtain ⟨_ | j, l'⟩ := ρ
    · simp only at c; subst c
      rw [show ((none, []) : Nm J) = fn 0 from rfl, nlt_irrefl] at l; exact absurd l Bool.false_ne_true
    · exact ⟨j, Prod.ext rfl c⟩
  choose σ hσ using sd
  have mono : StrictMono σ := fun i i' l => by
    have := Glt (τ := (some i, [])) (τ' := (some i', [])) ((nlt_iff _ _).mpr (.inl l))
    rw [hσ, hσ, nlt_iff] at this
    exact this.resolve_right fun c => lt_irrefl _ c.2
  -- all letters
  have all (o : Option I) (l : List ℕ) : nf (o, l) = (o, l) → G (o, l) = ren σ (o, l) := by
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      cases o with
      | none => exact G0
      | some i => exact hσ i
    | append_singleton l k ih =>
      intro n
      have n' : nf (o, l) = (o, l) := (nf_iff _).mpr (List.pairwise_append.mp ((nf_iff _).mp n)).1
      have e : mj k (o, l) = (o, l ++ [k]) := n
      rw [← e, Gmj (Gfn k), ih n', ren_mj]
  have Gn (τ : Nm I) : G τ = ren σ (nf τ) := by
    refine Eq.trans ?_ (all τ.1 (nf τ).2 (nf_idem τ))
    exact (let_eq r' h' (nG _) (nG _)).mp ((eG _).symm.trans ((congrArg g (ptx_nf r h τ)).trans (eG _)))
  refine ⟨σ, mono, fun N => ?_⟩
  obtain ⟨v, m, t, t', L, L', Gd, -, e⟩ := key [N]
  obtain ⟨a, ha, ea⟩ := m _ List.mem_cons_self
  have e := e
  obtain ⟨e1, e2⟩ := e a ha
  rw [ea] at e1 e2
  rw [e2, (ren_eq r h r' h' mono _ _).mpr e1, rnx_sub]
  refine congrArg (ptx r' h') (List.map_congr_left fun K hK => List.map_congr_left fun b hb => ?_)
  obtain ⟨lb, τ, eb⟩ := (dv_lr r h).mp (wo_lr Gd ha K hK b hb)
  rw [(at' L L' e lb eb).2, (at' L L' e lb eb).1, Gn]

end

end LogicUnity.CrossRepo.MainMeasPrd
