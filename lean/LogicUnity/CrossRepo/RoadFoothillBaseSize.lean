import LogicUnity.CrossRepo.RoadFootRankAll
import LogicUnity.CrossRepo.RoadFoothillBaseOne

/-!
# The closed terms of one collapse contain F nested twice

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`C true` are the closed terms `0` and `ϑ (Ω·e + s)` with the order `CLt` (`RoadFoothillBaseOne`). `F` is the system with one
constructor of two arguments that compares the smaller one first, `Nested First.D (Fin 2) E₀ E₁` its collapse nested twice over two
points (lane D). `size`: there is a map from `E₀` to `C true`, strictly increasing for `CLt`. An element `ϑ(q)` of `E₀` goes to
`ϑ (Ω·e + s)`, where `e` is read off the ordinal that lane B's `RoadFootRankAll.Val` gives to `q`, and `s` is the greatest point in `q`.

`rank_label`, `rank_M`: so for every rule `y + lab x` with codes for larger and larger labels (`label_rule`), and for the rule M,
each `α ≤₁ ∞` is at least the rank of the word 0 3 in lane B's copying system (`RoadFootRankAll.start_eq`).
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Label

open Ordinal LogicUnity.FoothillSystems
open RoadFootRankAll (eps eps_fix eps_lt eps_le rk_type Val val_ex val_lt val_K K)
open RoadFootRankLow (rk rk_lt)

/-! ### Ordinals with atoms, read as terms -/

variable {X : Type} [LinearOrder X] [WellFoundedLT X] {Λ : Ordinal.{0}}

/-- `Tr Λ m S o t`: `t` is the normal form of `o`, where `ω ^ eps e` is read as `ω^(m e)`, for `e` in `S`, and `ω ^ (Λ + b)` as
`ω^(Ω·ω^(Ω·b))`. -/
inductive Tr (Λ : Ordinal.{0}) (m : X → C true) (S : Set X) : Ordinal.{0} → C false → Prop
  | zero : Tr Λ m S 0 .nil
  | atom {e l t} : e ∈ S → l < ω ^ (eps (rk e) + 1) → Tr Λ m S l t → Tr Λ m S (ω ^ eps (rk e) + l) (.cons .nil (m e) t)
  | big {b l t t'} : l < ω ^ (Λ + b + 1) → Tr Λ m S b t' → Tr Λ m S l t →
      Tr Λ m S (ω ^ (Λ + b) + l) (.cons (.cons t' .zero .nil) .zero t)

/-- Exponents and their readings. -/
inductive Ex (Λ : Ordinal.{0}) (m : X → C true) (S : Set X) : Ordinal.{0} → C false → C true → Prop
  | atom {e} : e ∈ S → Ex Λ m S (eps (rk e)) .nil (m e)
  | big {b t'} : Tr Λ m S b t' → Ex Λ m S (Λ + b) (.cons t' .zero .nil) .zero

variable {m : X → C true} {S S' : Set X}

theorem Tr.mk {γ c d l t} (h : Ex Λ m S γ c d) (hl : l < ω ^ (γ + 1)) (ht : Tr Λ m S l t) : Tr Λ m S (ω ^ γ + l) (.cons c d t) := by
  cases h with
  | atom he => exact .atom he hl ht
  | big hb => exact .big hl hb ht

theorem Tr.inv {o t} (h : Tr Λ m S o t) : (o = 0 ∧ t = .nil) ∨ ∃ γ c d l r, o = ω ^ γ + l ∧ t = .cons c d r ∧ Ex Λ m S γ c d ∧
    l < ω ^ (γ + 1) ∧ Tr Λ m S l r := by
  cases h with
  | zero => exact .inl ⟨rfl, rfl⟩
  | atom he hl ht => exact .inr ⟨_, _, _, _, _, rfl, rfl, .atom he, hl, ht⟩
  | big hl hb ht => exact .inr ⟨_, _, _, _, _, rfl, rfl, .big hb, hl, ht⟩

theorem pow_lt {γ δ : Ordinal.{0}} : ω ^ γ < ω ^ δ ↔ γ < δ := opow_lt_opow_iff_right one_lt_omega0

theorem pow_below {γ l δ : Ordinal.{0}} (hl : l < ω ^ (γ + 1)) (h : γ < δ) : ω ^ γ + l < ω ^ δ :=
  isPrincipal_add_omega0_opow δ (pow_lt.2 h) (hl.trans_le (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt h)))

theorem Tr.snoc {γ c d} (h : Ex Λ m S γ c d) {o t} (ho : Tr Λ m S o t) : ∃ t', Tr Λ m S (o + ω ^ γ) t' := by
  have one : ∃ t', Tr Λ m S (ω ^ γ) t' := ⟨_, by
    have := Tr.mk h (opow_pos _ omega0_pos) .zero; rwa [add_zero] at this⟩
  have st : ∀ {γ' c' d' l}, Ex Λ m S γ' c' d' → l < ω ^ (γ' + 1) → (∃ t', Tr Λ m S (l + ω ^ γ) t') →
      ∃ t', Tr Λ m S (ω ^ γ' + l + ω ^ γ) t' := fun {γ' c' d' l} h' hl ih => by
    rcases le_or_gt γ γ' with q | q
    · obtain ⟨t', ht'⟩ := ih
      rw [add_assoc]
      exact ⟨_, .mk h' (isPrincipal_add_omega0_opow _ hl (pow_lt.2 (Order.lt_add_one_iff.2 q))) ht'⟩
    · rw [add_omega0_opow (pow_below hl q)]; exact one
  induction ho with
  | zero => rwa [zero_add]
  | atom he hl _ ih => exact st (.atom he) hl ih
  | big hl hb _ _ ih => exact st (.big hb) hl ih

theorem ex_tr (m : X → C true) {o} (h : K Λ {y | ∃ e ∈ S, y = eps (rk e)} o) : ∃ t, Tr Λ m S o t := by
  induction h with
  | zero => exact ⟨_, .zero⟩
  | atom _ h ih => obtain ⟨t, ht⟩ := ih; obtain ⟨e, he, rfl⟩ := h; exact ht.snoc (.atom he)
  | big _ _ ih ih' => obtain ⟨t, ht⟩ := ih; obtain ⟨t', ht'⟩ := ih'; exact ht.snoc (.big ht')

theorem Tr.congr {m' : X → C true} (hm : ∀ e ∈ S, m e = m' e) {o t} (h : Tr Λ m S o t) : Tr Λ m' S o t := by
  induction h with
  | zero => exact .zero
  | atom he hl _ ih => rw [hm _ he]; exact .atom he hl ih
  | big hl _ _ ih ih' => exact .big hl ih ih'

theorem Tr.pr {o t} (h : Tr Λ m S o t) : ∀ c, Pr c t → (∃ e ∈ S, c = m e) ∨ c = .zero := by
  induction h with
  | zero => exact fun _ h => h.elim
  | atom he _ _ ih =>
    rintro c (h | rfl | h)
    · exact h.elim
    · exact .inl ⟨_, he, rfl⟩
    · exact ih c h
  | big _ _ _ ih ih' =>
    rintro c ((h | rfl | h) | rfl | h)
    · exact ih c h
    · exact .inr rfl
    · exact h.elim
    · exact .inr rfl
    · exact ih' c h

theorem Tr.hd {o t} (h : Tr Λ m S o t) : ∀ c d, CHd c d t → ∃ γ, ω ^ γ ≤ o ∧ Ex Λ m S γ c d := by
  have st : ∀ {γ c d l r}, Ex Λ m S γ c d → l < ω ^ (γ + 1) → (∀ c d, CHd c d r → ∃ γ, ω ^ γ ≤ l ∧ Ex Λ m S γ c d) →
      ∀ c' d', CHd c' d' (.cons c d r) → ∃ γ', ω ^ γ' ≤ ω ^ γ + l ∧ Ex Λ m S γ' c' d' := by
    rintro γ c d l r h hl ih c' d' (⟨rfl, rfl⟩ | k)
    · exact ⟨γ, le_self_add, h⟩
    · obtain ⟨γ', h1, h2⟩ := ih c' d' k
      exact ⟨γ', h1.trans le_add_self, h2⟩
  induction h with
  | zero => exact fun _ _ h => h.elim
  | atom he hl _ ih => exact st (.atom he) hl ih
  | big hl hb _ _ ih => exact st (.big hb) hl ih

def sz : ∀ {b}, C b → ℕ
  | _, .nil => 0
  | _, .zero => 0
  | _, .cons e s l => sz e + sz s + sz l + 1
  | _, .th e s => sz e + sz s + 1

theorem sz_hd {c d} : ∀ {b} {t : C b}, CHd c d t → sz c < sz t
  | _, .cons e s l, h => by
    rcases h with ⟨rfl, -⟩ | h
    · simp only [sz]; omega
    · have := sz_hd h; simp only [sz]; omega
  | _, .nil, h => h.elim
  | _, .zero, h => h.elim
  | _, .th _ _, h => h.elim

/-- **Smaller ordinals have smaller terms.** -/
theorem tr_lt (hΛ : ∀ e : X, eps (rk e) < Λ) (hm : ∀ e ∈ S, ∀ e' ∈ S', e < e' → CLt (m e) (m e')) : ∀ n : ℕ, ∀ {o t o' t'}, sz t + sz t' ≤ n →
    Tr Λ m S o t → Tr Λ m S' o' t' → (o < o' → CLt t t') ∧ (o = o' → t = t') := by
  intro n
  induction n with
  | zero =>
    intro o t o' t' hn h h'
    rcases h.inv with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, -, rfl, -⟩
    · rcases h'.inv with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, -, rfl, -⟩
      · exact ⟨fun l => absurd l (lt_irrefl _), fun _ => rfl⟩
      · simp [sz] at hn
    · simp [sz] at hn
  | succ n ih =>
    intro o t o' t' hn h h'
    have pos : ∀ γ l : Ordinal.{0}, 0 < ω ^ γ + l := fun γ l => (opow_pos _ omega0_pos).trans_le le_self_add
    -- exponents
    have ex : ∀ {γ c d γ' c' d'}, sz c + sz c' ≤ n + 1 → Ex Λ m S γ c d → Ex Λ m S' γ' c' d' →
        (γ < γ' → CLt c c' ∨ c = c' ∧ CLt d d') ∧ (γ = γ' → c = c' ∧ d = d') := by
      intro γ c d γ' c' d' hs h1 h2
      cases h1 with
      | atom he =>
        cases h2 with
        | atom he' =>
          exact ⟨fun l => .inr ⟨rfl, hm _ he _ he' (rk_lt.1 (eps_lt.1 l))⟩, fun e => ⟨rfl, by
            rename_i x y
            rcases lt_trichotomy (rk x) (rk y) with q | q | q
            · exact absurd e (eps_lt.2 q).ne
            · congr 1
              exact le_antisymm (not_lt.1 fun l => (rk_lt.2 l).ne q.symm) (not_lt.1 fun l => (rk_lt.2 l).ne q)
            · exact absurd e (eps_lt.2 q).ne'⟩⟩
        | big hb => exact ⟨fun _ => .inl (.nil_cons _ _ _), fun e => absurd e ((hΛ _).trans_le le_self_add).ne⟩
      | big hb =>
        cases h2 with
        | atom he' =>
          exact ⟨fun l => absurd l ((hΛ _).trans_le le_self_add).asymm, fun e => absurd e ((hΛ _).trans_le le_self_add).ne'⟩
        | big hb' =>
          simp only [sz] at hs
          have := ih (by omega) hb hb'
          refine ⟨fun l => .inl (.head _ (fun _ _ => true) ?_ (fun _ _ _ h => by simp at h) fun _ _ _ h => by simp at h),
            fun e => ⟨by rw [this.2 (add_left_cancel e)], rfl⟩⟩
          rintro c d (⟨rfl, rfl⟩ | k) -
          · exact this.1 (lt_of_add_lt_add_left l)
          · exact k.elim
    rcases h.inv with ⟨rfl, rfl⟩ | ⟨γ, c, d, l, r, rfl, rfl, h1, h2, h3⟩
    · rcases h'.inv with ⟨rfl, rfl⟩ | ⟨γ', c', d', l', r', rfl, rfl, -⟩
      · exact ⟨fun l => absurd l (lt_irrefl _), fun _ => rfl⟩
      · exact ⟨fun _ => .nil_cons _ _ _, fun e => absurd e (pos _ _).ne⟩
    · rcases h'.inv with ⟨rfl, rfl⟩ | ⟨γ', c', d', l', r', rfl, rfl, h1', h2', h3'⟩
      · exact ⟨fun l => absurd l (pos _ _).asymm, fun e => absurd e (pos _ _).ne'⟩
      · have hs : sz c + sz c' ≤ n + 1 ∧ sz r + sz r' ≤ n := by simp only [sz] at hn; omega
        rcases lt_trichotomy γ γ' with q | rfl | q
        · have lt := (pow_below h2 q).trans_le (le_self_add (b := l'))
          refine ⟨fun _ => ?_, fun e => absurd e lt.ne⟩
          classical
          have key : ∀ a b, CHd a b (.cons c d r) → CLt a c' ∨ a = c' ∧ CLt b d' := fun a b k => by
            obtain ⟨δ, k1, k2⟩ := h.hd a b k
            have k3 := sz_hd k
            refine (ex (by simp only [sz] at hn k3 ⊢; omega) k2 h1').1 ?_
            exact pow_lt.1 (k1.trans_lt (pow_below h2 q))
          exact .head _ (fun a _ => decide (CLt a c')) (fun a b _ e => of_decide_eq_true e)
            (fun a b k e => ((key a b k).resolve_left (of_decide_eq_false e)).1)
            (fun a b k e => ((key a b k).resolve_left (of_decide_eq_false e)).2)
        · obtain ⟨rfl, rfl⟩ := (ex hs.1 h1 h1').2 rfl
          have := ih hs.2 h3 h3'
          exact ⟨fun l => .tail _ _ (this.1 (lt_of_add_lt_add_left l)), fun e => by rw [this.2 (add_left_cancel e)]⟩
        · have lt := (pow_below h2' q).trans_le (le_self_add (b := l))
          exact ⟨fun l => absurd l lt.asymm, fun e => absurd e lt.ne'⟩

/-! ### The map -/

variable {E₀ E₁ : Type} [LinearOrder E₀] [LinearOrder E₁] [WellFoundedLT E₀] (N : Nested First.D (Fin 2) E₀ E₁)

/-- What the map does at `ϑ(q)`. -/
def At (g : E₀ → C true) (q : E₁) (c : C true) : Prop := ∃ o t s, c = .th t s ∧ Val N.C (eps (typeLT E₀)) q o ∧
  Tr (eps (typeLT E₀)) g {e | N.C.Par e q} o t ∧ ((∃ e₀, N.C.Par e₀ q ∧ (∀ e, N.C.Par e q → e ≤ e₀) ∧ s = g e₀) ∨ (∀ e, ¬ N.C.Par e q) ∧ s = .zero)

theorem At.congr {g g' : E₀ → C true} {q c} (h : At N g q c) (hg : ∀ e, N.C.Par e q → g e = g' e) : At N g' q c := by
  obtain ⟨o, t, s, h1, h2, h3, h4⟩ := h
  refine ⟨o, t, s, h1, h2, h3.congr hg, h4.imp_left ?_⟩
  rintro ⟨e₀, k1, k2, k3⟩
  exact ⟨e₀, k1, k2, k3.trans (hg _ k1)⟩

theorem ex_at (g : E₀ → C true) (q : E₁) : ∃ c, At N g q c := by
  obtain ⟨o, ho⟩ := val_ex (C := N.C) (Λ := eps (typeLT E₀)) q
  obtain ⟨t, ht⟩ := ex_tr (S := {e | N.C.Par e q}) g (val_K (eps_fix _) (S := {y | ∃ e ∈ {e | N.C.Par e q}, y = eps (rk e)})
    (by rintro _ ⟨e, _, rfl⟩; exact eps_fix _) ho fun e he => ⟨e, he, rfl⟩)
  by_cases h : {e | N.C.Par e q}.Nonempty
  · obtain ⟨e₀, h1, h2⟩ := Set.exists_max_image _ id (N.C.par_fin q) h
    exact ⟨_, o, t, _, rfl, ho, ht, .inl ⟨e₀, h1, h2, rfl⟩⟩
  · exact ⟨_, o, t, _, rfl, ho, ht, .inr ⟨fun e he => h ⟨e, he⟩, rfl⟩⟩

omit [WellFoundedLT E₀] in
theorem th_inj {q q' : E₁} (h : N.th q = N.th q') : q = q' := by
  rcases lt_trichotomy q q' with l | e | l
  · exact absurd (N.th_lt _ _ l fun e he => h ▸ N.arg q e he) (h ▸ lt_irrefl _)
  · exact e
  · exact absurd (N.th_lt _ _ l fun e he => h ▸ N.arg q' e he) (h ▸ lt_irrefl _)

omit [WellFoundedLT E₀] in
theorem cases_e (e : E₀) : e = N.pt 0 ∨ e = N.pt 1 ∨ ∃ q, e = N.th q := by
  refine N.gen {e | e = N.pt 0 ∨ e = N.pt 1 ∨ ∃ q, e = N.th q} (fun x => ?_) (fun q _ => .inr (.inr ⟨q, rfl⟩)) e
  fin_cases x
  exacts [.inl rfl, .inr (.inl rfl)]

include N in
theorem ex_map : ∃ g : E₀ → C true, g (N.pt 0) = .zero ∧ g (N.pt 1) = .th .nil .zero ∧ ∀ q, At N g q (g (N.th q)) := by
  classical
  let ext : (e : E₀) → ((e' : E₀) → e' < e → C true) → E₀ → C true := fun e ih e' => if h : e' < e then ih e' h else .zero
  let st : (e : E₀) → ((e' : E₀) → e' < e → C true) → C true := fun e ih =>
    if h : ∃ q, e = N.th q then (ex_at N (ext e ih) h.choose).choose else if e = N.pt 0 then .zero else .th .nil .zero
  let g : E₀ → C true := (wellFounded_lt (α := E₀)).fix st
  have hg : ∀ e, g e = st e fun e' _ => g e' := fun e => (wellFounded_lt (α := E₀)).fix_eq st e
  have np : ∀ i, ¬ ∃ q, N.pt i = N.th q := fun i ⟨q, h⟩ => (N.pt_th i q).ne h
  refine ⟨g, ?_, ?_, fun q => ?_⟩
  · rw [hg]; simp only [st, dif_neg (np 0), if_true]
  · rw [hg]; simp only [st, dif_neg (np 1), if_neg (N.pt_lt (show (0 : Fin 2) < 1 by decide)).ne']
  · have h : ∃ q', N.th q = N.th q' := ⟨q, rfl⟩
    rw [hg]; simp only [st, dif_pos h]
    have k := (ex_at N (ext (N.th q) fun e' _ => g e') h.choose).choose_spec
    have e : q = h.choose := th_inj N h.choose_spec
    rw [← e] at k ⊢
    exact k.congr N fun e' he' => by simp only [ext, dif_pos (N.arg q e' he')]

include N in
/-- **F nested twice, over two points, embeds in the closed terms of one collapse.** -/
theorem size : ∃ g : E₀ → C true, ∀ a b, a < b → CLt (g a) (g b) := by
  obtain ⟨g, g0, g1, gt⟩ := ex_map N
  have hΛ : ∀ e : E₀, eps (rk e) < eps (typeLT E₀) := fun e => eps_lt.2 (rk_type e)
  refine ⟨g, fun a b => ?_⟩
  induction b using WellFoundedLT.induction generalizing a with
  | ind b ihb =>
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro l
  have p01 : N.pt 0 < N.pt 1 := N.pt_lt (by decide)
  rcases cases_e N b with rfl | rfl | ⟨q', rfl⟩
  · rcases cases_e N a with rfl | rfl | ⟨q, rfl⟩
    · exact absurd l (lt_irrefl _)
    · exact absurd l p01.asymm
    · exact absurd l (N.pt_th _ _).asymm
  · rcases cases_e N a with rfl | rfl | ⟨q, rfl⟩
    · rw [g0, g1]; exact .zero_th _ _
    · exact absurd l (lt_irrefl _)
    · exact absurd l (N.pt_th _ _).asymm
  · obtain ⟨o', t', s', e', v', tr', hs'⟩ := gt q'
    have o0 : t' ≠ .nil := fun e => by
      subst e
      have : o' = 0 := by
        rcases tr'.inv with ⟨h, -⟩ | ⟨_, _, _, _, _, -, h, -⟩
        · exact h
        · cases h
      subst this
      generalize hz : (0 : Ordinal.{0}) = z at v'
      cases v' with
      | pt e => exact absurd hz ((zero_lt_one).trans (RoadFootRankAll.eps_one _)).ne
      | @c x z a b _ _ _ => exact absurd hz ((zero_le (a := b)).trans_lt (First.F_big _ _)).ne
    rcases cases_e N a with rfl | rfl | ⟨q, rfl⟩
    · rw [g0, e']; exact .zero_th _ _
    · rw [g1, e']
      refine .fst ?_ (fun _ h => h.elim) (.zero_th _ _)
      cases t' with
      | nil => exact absurd rfl o0
      | cons e s l => exact .nil_cons _ _ _
    · by_cases h : ∃ e, N.C.Par e q' ∧ N.th q ≤ e
      · obtain ⟨e, h1, h2⟩ := h
        rcases hs' with ⟨e₀, k1, k2, rfl⟩ | ⟨k, -⟩
        · rw [e']
          rcases (h2.trans (k2 e h1)).lt_or_eq with q1 | q1
          · exact .par_lt (.inr rfl) (ihb e₀ (N.arg q' e₀ k1) _ q1)
          · rw [q1]; exact .par_eq (.inr rfl)
        · exact absurd h1 (k e)
      · push Not at h
        have qq : q < q' := by
          rcases lt_trichotomy q q' with l' | rfl | l'
          · exact l'
          · exact absurd l (lt_irrefl _)
          · exact absurd (N.th_lt _ _ l' h) l.asymm
        obtain ⟨o, t, s, e, v, tr, hs⟩ := gt q
        have small : ∀ e, N.C.Par e q → CLt (g e) (g (N.th q')) := fun e he => iha e (N.arg q e he) ((N.arg q e he).trans l)
        have oo : o < o' := val_lt hΛ _ _ _ _ v v' qq
        rw [e, e'] at *
        refine .fst ((tr_lt hΛ (fun e he e' he' l' => ihb e' (N.arg q' e' he') e l') _ le_rfl tr tr').1 oo) (fun c hc => ?_) ?_
        · rcases tr.pr c hc with ⟨e, he, rfl⟩ | rfl
          · exact small e he
          · exact .zero_th _ _
        · rcases hs with ⟨e₀, k1, -, rfl⟩ | ⟨-, rfl⟩
          · exact small e₀ k1
          · exact .zero_th _ _

/-! ### The rank of a word -/

open RoadFootTwoAll (start)
open RoadFootReachEnds (ends)

/-- Whatever has values for the closed terms, strictly increasing and below `α`, has at least the rank of the word 0 3 below `α`. -/
theorem rank_of {α : Ordinal.{0}} (v : C true → Ordinal.{0}) (h1 : ∀ t, v t < α) (h2 : ∀ s t, CLt s t → v s < v t) : (ends (start 1)).rank ≤ α := by
  obtain ⟨E, _, _, ⟨Q⟩⟩ := ex_fn 1 (Fin 2)
  rw [RoadFootRankAll.start_eq 1 Q]
  obtain ⟨E₁, _, _, ⟨N⟩⟩ := Col.two (D := First.D) (hD := RoadFootRankNest.first_wf) Q
  obtain ⟨g, hg⟩ := size N
  rw [← type_toType α]
  let f : E → α.ToType := fun e => ToType.mk ⟨v (g e), h1 _⟩
  have mono : StrictMono f := fun a b l => ToType.mk.lt_iff_lt.2 (h2 _ _ (hg a b l))
  exact type_le_iff'.2 ⟨⟨⟨f, mono.injective⟩, mono.lt_iff_lt⟩⟩

/-- **The rule M, over the ordinals: each `α ≤₁ ∞` is at least the rank of the word 0 3.** -/
theorem rank_M {R : Ordinal.{0} → Ordinal.{0} → Prop} (h : Jump.ResP (Jump.Gr Pow fun x y => y + labM x) R)
    (big : ∀ m, ∃ μ > m, μ ∈ Pow ∧ ∀ β, μ ≤ β → R μ β) {α : Ordinal.{0}} (hα : ∀ β, α ≤ β → R α β) : (ends (start 1)).rank ≤ α := by
  obtain ⟨v, h1, h2⟩ := rule_M h big hα
  exact rank_of v h1 h2

/-- The same for every rule `y + lab x` with codes for larger and larger labels. -/
theorem rank_label (lab cd : Ordinal.{0} → Ordinal.{0}) (hl : ∀ x, lab x ≤ x)
    (cd1 : ∀ v w, v = 0 ∨ (LimP v ∧ cd 0 < v) → LimP w → cd 0 < w → v < w → lab (cd v) < lab (cd w))
    (cd2 : ∀ v, v = 0 ∨ (LimP v ∧ cd 0 < v) → v ≤ cd v)
    (cd3 : ∀ v κ, v = 0 ∨ (LimP v ∧ cd 0 < v) → LimP κ → cd 0 < κ → v < κ → cd v < κ)
    {R : Ordinal.{0} → Ordinal.{0} → Prop} (h : Jump.ResP (Jump.Gr Pow fun x y => y + lab x) R)
    (big : ∀ m, ∃ μ > m, μ ∈ Pow ∧ ∀ β, μ ≤ β → R μ β) {α : Ordinal.{0}} (hα : ∀ β, α ≤ β → R α β) (hc : cd 0 < α) :
    (ends (start 1)).rank ≤ α := by
  obtain ⟨v, h1, h2⟩ := label_rule lab cd hl cd1 cd2 cd3 h big hα hc
  exact rank_of v h1 h2

end LogicUnity.CrossRepo.RoadFoothillBase.Label
