import LogicUnity.CrossRepo.RoadFootZerosGame
import LogicUnity.CrossRepo.RoadFootBuchholzLow

/-!
# Bounds 0 above the last kind without a bound: the top level of the lower half

Contents of a point of kind K, with the kinds 1, …, K without a bound and K + 1, …, K + e with the bound 0, read as sums of terms of
level ≤ K of Buchholz's notation, all arguments below Ω^(1+e).

* `dl τ`: the place of D_K τ among the terms, also if D_K τ is not one of them.
* `s0`: what a point of kind K adds: if its contents realize D_K τ + ρ, τ a multiple of Ω and ρ < Ω, it adds D_K (τ + ρ).
* `sp`: what a point of kind K + i, i > 0, does: behind a word that realizes p + D_K τ, with contents that realize y, it gives
  p + D_K (τ + Ω^i · ω^y). `bs`: the last leaf of this kind.
* `gen`: so all sums have realizers, if the terms of lower level have.
-/

namespace LogicUnity.CrossRepo.RoadFootZerosTop
open RoadFootReachMono RoadFootReachMono.F RoadFootReachCount Relation Ordinal
open RnDilatorIteratedCollapse (CNF cnf_lt_iff)
open RoadFootBuchholz RoadFootBuchholz.Bz RoadFootZerosUp RoadFootZerosGame
open RoadFootRankLow (rk rk_lt rest)

/-! ### Lists -/
section list
variable {X : Type} [LinearOrder X]
theorem lex_app {σ : List X} {l l' : List X} (h : List.Lex (· < ·) l l') (hσ : ∀ t ∈ l', ∀ y ∈ σ, y < t) : List.Lex (· < ·) (l ++ σ) l' := by
  induction h with
  | nil =>
    cases σ with
    | nil => exact .nil
    | cons y σ => exact .rel (hσ _ List.mem_cons_self _ List.mem_cons_self)
  | rel h => exact .rel h
  | cons _ ih => exact .cons (ih fun t ht => hσ t (List.mem_cons_of_mem _ ht))
theorem lex_prefix {ρ m : List X} : ∀ {l : List X}, ¬ List.Lex (· < ·) ρ l → List.Lex (· < ·) ρ (l ++ m) → ∃ r, ρ = l ++ r := by
  intro l
  induction l generalizing ρ with
  | nil => exact fun _ _ => ⟨ρ, rfl⟩
  | cons a l ih =>
    intro h1 h2
    cases h2 with
    | nil => exact absurd .nil h1
    | rel h => exact absurd (.rel h) h1
    | cons h =>
      obtain ⟨r, rfl⟩ := ih (fun h => h1 (.cons h)) h
      exact ⟨r, rfl⟩
variable [WellFoundedLT X]
theorem osl_append (l m : List X) : osl (l ++ m) = osl l + osl m := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons x l ih => change pw x + osl (l ++ m) = pw x + osl l + osl m; rw [ih, add_assoc]
theorem pw_rk (x : X) : pw x = ω ^ rk x := rfl
theorem osl_lt' {y : X} (l : List X) (h : ∀ x ∈ l, x ≤ y) : osl l < ω ^ (rk y + 1) := by
  have one : ω ^ rk y < ω ^ (rk y + 1) := (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _)
  induction l with
  | nil => exact opow_pos _ omega0_pos
  | cons x l ih =>
    refine isPrincipal_add_omega0_opow _ (lt_of_le_of_lt ?_ one) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
    refine opow_le_opow_right omega0_pos ?_
    rw [← not_lt]; exact fun q => absurd (rk_lt.1 q) (not_lt.2 (h x List.mem_cons_self))
/-- The leading term of an end piece. -/
theorem lead_l : ∀ {l : List X}, l.Pairwise (· ≥ ·) → ∀ {j d}, osl l = j + d → d = 0 ∨ ∃ x ∈ l, pw x ≤ d ∧ d < ω ^ (rk x + 1)
  | [], _, j, d, e => by
    left
    by_contra c
    exact absurd e.symm (add_pos_of_nonneg_of_pos zero_le (pos_iff_ne_zero.2 c)).ne'
  | x :: l, h, j, d, e => by
    change pw x + osl l = j + d at e
    rcases le_total (pw x) j with q | q
    · obtain ⟨j', rfl⟩ := exists_add_of_le q
      rw [add_assoc] at e
      exact (lead_l (List.pairwise_cons.1 h).2 (add_left_cancel e)).imp_right fun ⟨y, h1, h2⟩ => ⟨y, List.mem_cons_of_mem _ h1, h2⟩
    · obtain ⟨d', e'⟩ := exists_add_of_le q
      have hd : d = d' + osl l := by rw [e', add_assoc] at e; exact (add_left_cancel e).symm
      rcases rest e'.symm with h' | h'
      · subst h'
        rw [add_zero] at e'
        rw [zero_add] at hd
        exact (lead_l (List.pairwise_cons.1 h).2 (j := 0) (by rw [zero_add, hd])).imp_right fun ⟨y, h1, h2⟩ => ⟨y, List.mem_cons_of_mem _ h1, h2⟩
      · refine .inr ⟨x, List.mem_cons_self, ?_, ?_⟩
        · rw [hd, h']; exact le_self_add
        · rw [hd, h']
          exact isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _)) (osl_lt' l (List.pairwise_cons.1 h).1)
theorem lead_o {v : CNF X} {j d} (e : os v = j + d) : d = 0 ∨ ∃ x ∈ v.1, pw x ≤ d ∧ d < ω ^ (rk x + 1) := lead_l v.2 e
end list

variable {X : Type} [LinearOrder X] [WellFoundedLT X] {K : ℕ} (B : Bz (K + 1) X) (hB : ∀ x, B.lv x ≤ K + 1)

/-- Only terms of level K + 1. -/
def Tp (τ : CNF X) : Prop := ∀ y ∈ τ.1, B.lv y = K + 1
omit [WellFoundedLT X] in
theorem gap {τ τ' ρ : CNF X} (h' : Tp B τ') (hρ : Lw B ρ) (l : τ < τ') {σ : CNF X} (e : σ.1 = τ.1 ++ ρ.1) : σ < τ' := by
  refine (cnf_lt_iff _ _).2 ?_
  rw [e]
  exact lex_app ((cnf_lt_iff _ _).1 l) fun t ht y hy => (B.lt_iff _ _).2 (.inl (by have := h' t ht; have := hρ y hy; omega))
include hB in
omit [WellFoundedLT X] in
theorem ex_split (σ : CNF X) : ∃ σ0 σ1 : CNF X, σ.1 = σ0.1 ++ σ1.1 ∧ Tp B σ0 ∧ Lw B σ1 := by
  obtain ⟨l, hl⟩ := σ
  induction l with
  | nil => exact ⟨nl, nl, rfl, fun y h => (nomatch h), fun y h => (nomatch h)⟩
  | cons x l ih =>
    rcases (hB x).lt_or_eq with q | q
    · refine ⟨nl, ⟨x :: l, hl⟩, rfl, fun y h => (nomatch h), fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · rcases ((List.pairwise_cons.1 hl).1 y hy : y ≤ x).lt_or_eq with h | rfl
        · rcases (B.lt_iff _ _).1 h with h | h <;> omega
        · omega
    · obtain ⟨σ0, σ1, e, h0, h1⟩ := ih (List.pairwise_cons.1 hl).2
      refine ⟨⟨x :: σ0.1, List.pairwise_cons.2 ⟨fun y hy => (List.pairwise_cons.1 hl).1 y ?_, σ0.2⟩⟩, σ1, ?_, fun y hy => ?_, h1⟩
      · rw [show l = σ0.1 ++ σ1.1 from e]; exact List.mem_append_left _ hy
      · change x :: l = x :: (σ0.1 ++ σ1.1)
        rw [show l = σ0.1 ++ σ1.1 from e]
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact q
        · exact h0 y hy
theorem os_split {σ σ0 σ1 : CNF X} (e : σ.1 = σ0.1 ++ σ1.1) : σ = pl σ0 σ1 := os_mono.injective (by
  rw [os_pl]; change osl σ.1 = _; rw [e, osl_append]; rfl)
/-- Ω is the least term of level K + 1. -/
theorem om_le_tp {s} (hs : B.lv s = K + 1) : B.tp hB nl ≤ s := not_lt.1 fun l => by
  have := (B.lt_iff _ _).1 l
  rw [lv_tp, arg_tp] at this
  rcases this with h | h
  · omega
  · exact absurd h.2 (not_lt.2 (nl_le _))
theorem tp_step {τ τ' : CNF X} (h' : Tp B τ') (l : τ < τ') : pl τ (sg (B.tp hB nl)) ≤ τ' := by
  refine os_mono.le_iff_le.1 ?_
  obtain ⟨r, e⟩ := exists_add_of_le (os_mono l).le
  rw [os_pl, os_sg, e]
  rcases lead_o e with rfl | ⟨s, hs, h1, _⟩
  · rw [add_zero] at e; exact absurd e (os_mono l).ne'
  · exact add_le_add_right ((opow_le_opow_right omega0_pos (by rw [← not_lt]; exact fun q => absurd (rk_lt.1 q) (not_lt.2 (om_le_tp B hB (h' s hs))))).trans h1) _

/-- The least term. -/
theorem ex_one (B : Bz (K + 1) X) : ∃ o : X, B.lv o = 0 ∧ B.arg o = nl ∧ ∀ v : CNF X, os (pl v (sg o)) = os v + 1 := by
  obtain ⟨o, h1, h2⟩ := B.ex 0 (Nat.zero_le _) nl fun σ g => absurd (gi_pos B g) (lt_irrefl _)
  refine ⟨o, h1, h2, fun v => ?_⟩
  have : rk o = 0 := by
    refine le_antisymm (RoadFootRankLow.rk_le_of fun y l => ?_) zero_le
    rcases (B.lt_iff _ _).1 l with h | h
    · omega
    · rw [h2] at h; exact absurd h.2 (not_lt.2 (nl_le _))
  rw [os_pl, os_sg, pw_rk, this, opow_zero]
noncomputable def one : X := (ex_one B).choose
noncomputable def sc (v : CNF X) : CNF X := pl v (sg (one B))
theorem os_sc (v) : os (sc B v) = os v + 1 := (ex_one B).choose_spec.2.2 v
theorem lt_sc (v) : v < sc B v := os_mono.lt_iff_lt.1 (by rw [os_sc]; exact lt_add_one _)
theorem lw_sc {v} (h : Lw B v) : Lw B (sc B v) := fun y hy => by
  rcases mem_pl _ hy with hy | hy
  · exact h y hy
  · rw [List.mem_singleton.1 hy, one, (ex_one B).choose_spec.1]; exact Nat.zero_le _

/-! ### The place of D_K τ -/
/-- The place of D_K τ, if it is a term or not. -/
noncomputable def dl (τ : CNF X) : Ordinal.{0} := sInf {a | ∃ x, rk x = a ∧ (K < B.lv x ∨ B.lv x = K ∧ τ ≤ B.arg x)}
include hB in
theorem dl_ne (τ) : {a | ∃ x, rk x = a ∧ (K < B.lv x ∨ B.lv x = K ∧ τ ≤ B.arg x)}.Nonempty := ⟨_, B.tp hB nl, rfl, .inl (by rw [lv_tp]; omega)⟩
theorem rk_mono {x y : X} (h : x ≤ y) : rk x ≤ rk y := by rw [← not_lt, rk_lt, not_lt]; exact h
include hB in
theorem dl_lt {x τ} (h : B.lv x ≤ K) : rk x < dl B τ ↔ (B.lv x = K → B.arg x < τ) := by
  constructor
  · intro l e
    by_contra c
    exact absurd (csInf_le' ⟨x, rfl, .inr ⟨e, not_lt.1 c⟩⟩ : dl B τ ≤ rk x) (not_le.2 l)
  · intro g
    obtain ⟨x0, h1, h2⟩ := csInf_mem (dl_ne B hB τ)
    change rk x < sInf _
    rw [← h1, rk_lt, B.lt_iff]
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact .inl (by omega)
    · rcases h.lt_or_eq with q | q
      · exact .inl (by omega)
      · exact .inr ⟨by omega, (g q).trans_le h3⟩
include hB in
theorem dl_arg {z} (h : B.lv z = K) : dl B (B.arg z) = rk z := by
  refine le_antisymm (csInf_le' ⟨z, rfl, .inr ⟨h, le_rfl⟩⟩) (le_csInf (dl_ne B hB _) ?_)
  rintro _ ⟨x, rfl, h1 | ⟨h1, h2⟩⟩
  · exact rk_mono ((B.lt_iff _ _).2 (.inl (by omega))).le
  · refine rk_mono (not_lt.1 fun l => ?_)
    rcases (B.lt_iff _ _).1 l with q | q
    · omega
    · exact absurd q.2 (not_lt.2 h2)
include hB in
theorem dl_mono {τ τ'} (h : τ ≤ τ') : dl B τ ≤ dl B τ' := le_csInf (dl_ne B hB _) (by
  rintro _ ⟨x, rfl, h1 | ⟨h1, h2⟩⟩
  · exact csInf_le' ⟨x, rfl, .inl h1⟩
  · exact csInf_le' ⟨x, rfl, .inr ⟨h1, h.trans h2⟩⟩)

/-! ### Arguments -/
/-- All arguments that occur are below Θ. -/
def Hz (Θ : CNF X) (x : X) : Prop := B.arg x < Θ ∧ ∀ σ, Gi B.lv B.arg 0 (B.arg x) σ → σ < Θ
variable {B hB}
omit [WellFoundedLT X] in
theorem Hz.mem {Θ x y} (h : Hz B Θ x) (hy : y ∈ (B.arg x).1) : Hz B Θ y := ⟨h.2 _ (.mk hy (Nat.zero_le _)), fun σ g => h.2 σ (.go hy (Nat.zero_le _) g)⟩
omit [WellFoundedLT X] in
theorem gi_sz {sz : X → ℕ} (hsz : ∀ x, sz x = 1 + ((B.arg x).1.map sz).sum) {k τ σ} (g : Gi B.lv B.arg k τ σ) : (σ.1.map sz).sum < (τ.1.map sz).sum := by
  have one : ∀ {τ : CNF X} {y}, y ∈ τ.1 → ((B.arg y).1.map sz).sum < (τ.1.map sz).sum := fun {τ y} hy => by
    have h1 : sz y ≤ (τ.1.map sz).sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)
    have h2 := hsz y
    omega
  induction g with
  | mk a _ => exact one a
  | go a _ _ ih => exact ih.trans (one a)
include hB in
/-- D_K σ, taken apart: σ = τ + ρ, τ a multiple of Ω, ρ < Ω; then D_K τ is a term, too. -/
theorem dec {Θ x} (hx : B.lv x = K) (hz : Hz B Θ x) : ∃ z σ1, B.lv z = K ∧ Tp B (B.arg z) ∧ Lw B σ1 ∧ (B.arg x).1 = (B.arg z).1 ++ σ1.1 ∧ Hz B Θ z := by
  obtain ⟨σ0, σ1, e, h0, h1⟩ := ex_split B hB (B.arg x)
  have le : σ0 ≤ B.arg x := by rw [os_split e]; exact le_pl' _ _
  have sub : ∀ y ∈ σ0.1, y ∈ (B.arg x).1 := fun y hy => by rw [e]; exact List.mem_append_left _ hy
  obtain ⟨sz, hsz⟩ := B.ex_rec (β := ℕ) fun _ l => 1 + l.sum
  obtain ⟨z, hz1, hz2⟩ := B.ex K (Nat.le_succ K) σ0 fun ρ g => by
    by_contra c
    have l : ρ < B.arg x := B.nf x ρ (by rw [hx]; exact g.sub sub)
    have l := (cnf_lt_iff _ _).1 l
    rw [e] at l
    obtain ⟨r, hr⟩ := lex_prefix (fun h => c ((cnf_lt_iff _ _).2 h)) l
    have := gi_sz hsz g
    rw [hr, List.map_append, List.sum_append] at this
    omega
  subst hz2
  exact ⟨z, σ1, hz1, h0, h1, e, le.trans_lt hz.1, fun σ g => hz.2 σ (g.sub sub)⟩
include hB in
theorem cmp {Θ x z σ1 z0 ρ} (hx : B.lv x = K) (hz : B.lv z = K) (h0 : Tp B (B.arg z)) (h1 : Lw B σ1) (e : (B.arg x).1 = (B.arg z).1 ++ σ1.1) (_ : Hz B Θ x)
    (hz0 : B.lv z0 = K) (g0 : Tp B (B.arg z0)) (g1 : Lw B ρ) (l : B.arg x < pl (B.arg z0) ρ) : pw z + os σ1 < pw z0 + os ρ := by
  have e' := os_split e
  rcases lt_trichotomy (B.arg z) (B.arg z0) with q | q | q
  · have hzz : z < z0 := (B.lt_iff _ _).2 (.inr ⟨by omega, q⟩)
    have lx := gap B g0 h1 q e
    refine (pw_add (pw_lt hzz) (osl_lt _ fun y hy => (B.lt_iff _ _).2 ?_)).trans_le le_self_add
    have m : y ∈ (B.arg x).1 := by rw [e]; exact List.mem_append_right _ hy
    rcases (h1 y hy).lt_or_eq with r | r
    · exact .inl (by omega)
    · exact .inr ⟨by omega, (B.nf x _ (.mk m (by omega))).trans lx⟩
  · have : z = z0 := by
      rcases lt_trichotomy z z0 with h | h | h
      · rcases (B.lt_iff _ _).1 h with h | h
        · omega
        · rw [q] at h; exact absurd h.2 (lt_irrefl _)
      · exact h
      · rcases (B.lt_iff _ _).1 h with h | h
        · omega
        · rw [q] at h; exact absurd h.2 (lt_irrefl _)
    subst this
    rw [e'] at l
    exact (add_lt_add_iff_left _).2 (os_mono (pl_lt.1 l))
  · exfalso
    have h2 : B.arg z ≤ B.arg x := by rw [e']; exact le_pl' _ _
    have h3 : pl (B.arg z0) ρ < B.arg z := by
      refine lt_of_lt_of_le ?_ (tp_step B hB h0 q)
      exact pl_lt.2 (os_mono.lt_iff_lt.1 (by rw [os_sg]; exact os_lw B hB g1))
    exact absurd (l.trans h3) (not_lt.2 h2)

/-! ### What the points add -/
variable (B) in
/-- Sums of terms of level ≤ K that are asked for: the points of lower level in them are allowed. -/
def KT (Θ : CNF X) (g : (ℕ → F) → X → Prop) (V : ℕ → F) (a : Ordinal.{0}) : Prop :=
  ∃ v : CNF X, (∀ y ∈ v.1, B.lv y ≤ K ∧ Hz B Θ y) ∧ os v = a ∧ ∀ y, B.lv y < K → B.Vis (K - 1) y v → g V y
variable {Θ : CNF X} {g : (ℕ → F) → X → Prop} {A : F → X → Prop}
theorem lead {V i j d} (h : KT B Θ g V i) (e : i = j + d) : d = 0 ∨ ∃ x, B.lv x ≤ K ∧ Hz B Θ x ∧ (∀ y, B.lv y < K → B.Vis (K - 1) y (sg x) → g V y) ∧ pw x ≤ d ∧ d < ω ^ (rk x + 1) := by
  obtain ⟨v, h1, h2, h3⟩ := h
  refine (lead_o (h2.trans e)).imp_right fun ⟨x, hx, h4⟩ => ⟨x, (h1 x hx).1, (h1 x hx).2, fun y l h => h3 y l (vis_iff.2 ⟨x, hx, h⟩), h4⟩
variable (B Θ g A) in
/-- What is known of the points of lower level: `A Y x` says that `Y` realizes x. -/
structure Lower : Prop where
  hA : ∀ V x, B.lv x < K → g V x → A (V (K - 1)) x
  had : ∀ P j Y x, B.lv x < K → A Y x → Real K K (KT B Θ g) P j → Real K K (KT B Θ g) (pt P (K - 1) Y) (j + ω ^ (rk x + 1))
theorem opow_le {a b : Ordinal.{0}} (h : a < b) : ω ^ (a + 1) ≤ ω ^ b := opow_le_opow_right omega0_pos (Order.add_one_le_of_lt h)
include hB in
/-- A point of kind K adds at least D_K 0. -/
theorem base (L : Lower B Θ g A) (Y) {P j} (r : Real K K (KT B Θ g) P j) : Real K K (KT B Θ g) (pt P K Y) (j + ω ^ dl B nl) := by
  have h0 : Real K K (KT B Θ g) (pt P K nil) (j + ω ^ dl B nl) := by
    have low : ∀ {x d}, B.lv x ≤ K → pw x ≤ d → d < ω ^ dl B nl → B.lv x < K := fun {x d} h1 h2 h3 => by
      refine lt_of_le_of_ne h1 fun e => ?_
      exact absurd ((dl_lt B hB h1).1 ((opow_lt_opow_iff_right one_lt_omega0).1 (h2.trans_lt h3)) e) (not_lt.2 (nl_le _))
    rcases Nat.eq_zero_or_pos K with k0 | k0
    · have h : Real K K (KT B Θ g) (pt P K nil) (j + 1) := by
        have : pt P K nil = pt P 0 nil := by rw [k0]
        rw [this]; exact r.top
      refine h.gap fun V i hV hi => ?_
      rcases lt_or_ge i j with q | q
      · exact q.trans (lt_add_one _)
      · obtain ⟨d, rfl⟩ := exists_add_of_le q
        have hi := lt_of_add_lt_add_left hi
        rcases lead hV rfl with rfl | ⟨x, h1, _, _, h2, _⟩
        · rw [add_zero]; exact lt_add_one _
        · have := low h1 h2 hi; omega
    · obtain ⟨κ, rfl⟩ : ∃ κ, K = κ + 1 := ⟨K - 1, by omega⟩
      refine .lim' fun i hi V hV => ⟨pt P κ (V κ), .sup [] P κ (Nat.lt_succ_self κ) (by simp), ?_⟩
      have r1 : Real (κ + 1) (κ + 1) (KT B Θ g) (pt P κ (V κ)) (j + 1) := r.succ _ _ _ (eraS _ [] _ κ _)
      rcases lt_or_ge i j with q | q
      · exact r1.le (add_le_add_left q.le 1)
      · obtain ⟨d, rfl⟩ := exists_add_of_le q
        have hi := lt_of_add_lt_add_left hi
        rcases lead hV rfl with rfl | ⟨x, h1, _, h3, h2, h4⟩
        · rw [add_zero]; exact r1
        · have lx := low h1 h2 hi
          refine (L.had P j _ x lx (L.hA V x lx (h3 x lx ((vis_low (by omega)).2 rfl))) r).le ?_
          rw [add_assoc]; exact add_le_add_right (Order.add_one_le_of_lt h4) j
  rcases reflTransGen_iff_eq_or_transGen.1 (era (β := K) K Y [(P, K)]) with h | h
  · have h : pt P K nil = pt P K Y := h
    rw [← h]; exact h0
  · exact h0.ups h

/-- What stands before is not lost. -/
theorem seen {x y z : X} {σ1 : CNF X} (hx : B.lv x = K) (hz : B.lv z = K) (e : (B.arg x).1 = (B.arg z).1 ++ σ1.1) (hy : B.lv y < K)
    (h : B.Vis (K - 1) y (pl (sg z) σ1)) : B.Vis (K - 1) y (sg x) := by
  rw [vis_high (by omega)]
  rcases vis_pl B h with h | h
  · rw [vis_high (by omega)] at h
    exact h.sub fun w hw => by rw [e]; exact List.mem_append_left _ hw
  · exact h.sub fun w hw => by rw [e]; exact List.mem_append_right _ hw

include hB in
/-- **What a point of kind K adds.** -/
theorem s0 (L : Lower B Θ g A) {Y a} (h : Real K K (KT B Θ g) Y a) : ∀ z0 ρ, B.lv z0 = K → Tp B (B.arg z0) → Lw B ρ → (∀ V i, KT B Θ g V i → i < pw z0 + os ρ → i < a) →
    ∀ P j, Real K K (KT B Θ g) P j → Real K K (KT B Θ g) (pt P K Y) (j + ω ^ dl B (pl (B.arg z0) ρ)) := by
  -- the ask that belongs to a term
  have ask : ∀ {V x}, B.lv x = K → Hz B Θ x → (∀ y, B.lv y < K → B.Vis (K - 1) y (sg x) → g V y) → ∃ z σ1, B.lv z = K ∧ Tp B (B.arg z) ∧ Lw B σ1 ∧
      (B.arg x).1 = (B.arg z).1 ++ σ1.1 ∧ KT B Θ g V (pw z + os σ1) := fun {V x} hx hz hg => by
    obtain ⟨z, σ1, h1, h2, h3, h4, h5⟩ := dec (hB := hB) hx hz
    refine ⟨z, σ1, h1, h2, h3, h4, pl (sg z) σ1, fun y hy => ?_, by rw [os_pl, os_sg], fun y hy h => hg y hy (seen hx h1 h4 hy h)⟩
    rcases mem_pl _ hy with hy | hy
    · rw [List.mem_singleton.1 hy]; exact ⟨h1.le, h5⟩
    · exact ⟨h3 y hy, hz.mem (by rw [h4]; exact List.mem_append_right _ hy)⟩
  have low : ∀ {x τ d}, B.lv x ≤ K → pw x ≤ d → d < ω ^ dl B τ → B.lv x = K → B.arg x < τ := fun h1 h2 h3 e =>
    (dl_lt B hB h1).1 ((opow_lt_opow_iff_right one_lt_omega0).1 (h2.trans_lt h3)) e
  have small : ∀ {x d}, B.lv x < K → d < ω ^ (rk x + 1) → d < ω ^ dl B nl := fun h1 h2 => h2.trans_le (opow_le ((dl_lt B hB h1.le).2 fun e => by omega))
  have nilc : ∀ {a}, Real K K (KT B Θ g) F.nil a → ∀ z0 ρ, B.lv z0 = K → Tp B (B.arg z0) → Lw B ρ → (∀ V i, KT B Θ g V i → i < pw z0 + os ρ → i < a) →
      ∀ P j, Real K K (KT B Θ g) P j → Real K K (KT B Θ g) (pt P K nil) (j + ω ^ dl B (pl (B.arg z0) ρ)) := by
    intro a h z0 ρ hz0 g0 g1 H P j r
    refine (base (hB := hB) L nil r).gap fun V i hV hi => ?_
    rcases lt_or_ge i j with q | q
    · exact q.trans_le le_self_add
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      have hi := lt_of_add_lt_add_left hi
      refine add_lt_add_right ?_ j
      rcases lead hV rfl with rfl | ⟨x, h1, h2, h3, h4, h5⟩
      · exact opow_pos _ omega0_pos
      · rcases h1.lt_or_eq with q | q
        · exact small q h5
        · obtain ⟨z, σ1, k1, k2, k3, k4, k5⟩ := ask q h2 h3
          exact absurd (H V _ k5 (cmp (hB := hB) q k1 k2 k3 k4 h2 hz0 g0 g1 (low h1 h4 hi q))) (h.nil k5)
  have step : ∀ {Y P j τ}, Y ≠ nil → Real K K (KT B Θ g) P j → (∀ V x, B.lv x = K → Hz B Θ x → (∀ y, B.lv y < K → B.Vis (K - 1) y (sg x) → g V y) → B.arg x < τ →
      ∀ d < ω ^ (rk x + 1), ∃ Z, TS K K V (pt P K Y) Z ∧ Real K K (KT B Θ g) Z (j + d + 1)) → Real K K (KT B Θ g) (pt P K Y) (j + ω ^ dl B τ) := by
    intro Y P j τ hY r H
    refine .lim' fun i hi V hV => ?_
    have old : i < j + ω ^ dl B nl → ∃ X', TS K K V (pt P K Y) X' ∧ Real K K (KT B Θ g) X' (i + 1) := fun q =>
      ((base (hB := hB) L Y r).inv i q V hV).resolve_left fun ⟨S, h, _⟩ => by
        injection h with _ _ h; exact hY h
    rcases lt_or_ge i j with q | q
    · exact old (q.trans_le le_self_add)
    · obtain ⟨d, rfl⟩ := exists_add_of_le q
      have hi := lt_of_add_lt_add_left hi
      rcases lead hV rfl with rfl | ⟨x, h1, h2, h3, h4, h5⟩
      · exact old (add_lt_add_right (opow_pos _ omega0_pos) j)
      · rcases h1.lt_or_eq with q | q
        · exact old (add_lt_add_right (small q h5) j)
        · exact H V x q h2 h3 (low h1 h4 hi q) d h5
  induction h with
  | @gap Y a b _ h ih => exact fun z0 ρ hz0 g0 g1 H => ih z0 ρ hz0 g0 g1 fun V i hV hi => h V i hV (H V i hV hi)
  | @top S a hS ih =>
    intro z0 ρ hz0 g0 g1 H P j r
    refine step (by simp) r fun V x lx hz hg l d hd => ?_
    obtain ⟨z, σ1, k1, k2, k3, k4, k5⟩ := ask lx hz hg
    have l' := Order.lt_add_one_iff.1 (H V _ k5 (cmp (hB := hB) lx k1 k2 k3 k4 hz hz0 g0 g1 l))
    have add : ∀ {P j}, Real K K (KT B Θ g) P j → Real K K (KT B Θ g) (pt P K S) (j + pw x) := fun {P j} r => by
      have := ih z σ1 k1 k2 k3 (fun V i _ hi => hi.trans_le l') P j r
      rwa [← os_split k4, dl_arg B hB lx] at this
    have run : ∀ n : ℕ, Real K K (KT B Θ g) (rep P K S n) (j + pw x * ((n + 1 : ℕ) : Ordinal.{0})) := fun n => by
      induction n with
      | zero => simpa [rep] using add r
      | succ n ihn => rw [Nat.cast_succ (n + 1), mul_add_one, ← add_assoc]; exact add ihn
    rw [opow_add_one] at hd
    obtain ⟨n, hn, hd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hd
    obtain ⟨n, rfl⟩ := lt_omega0.1 hn
    refine ⟨_, .inn (.zero P K [] S n), (run n).le (Order.add_one_le_of_lt (add_lt_add_right (hd.trans_le ?_) j))⟩
    rw [pw_rk]; gcongr; exact Nat.le_succ n
  | @lim Y a f h h' ih =>
    intro z0 ρ hz0 g0 g1 H P j r
    by_cases hY : Y = nil
    · subst hY; exact nilc (.lim f h h') z0 ρ hz0 g0 g1 H P j r
    refine step hY r fun V x lx hz hg l d hd => ?_
    obtain ⟨z, σ1, k1, k2, k3, k4, k5⟩ := ask lx hz hg
    have l' := H V _ k5 (cmp (hB := hB) lx k1 k2 k3 k4 hz hz0 g0 g1 l)
    have := ih _ l' V k5 z (sc B σ1) k1 k2 (lw_sc B k3) (fun V i _ hi => by rwa [os_sc, ← add_assoc] at hi) P j r
    refine ⟨_, ts_pt (h _ l' V k5) P le_rfl, this.le ?_⟩
    rw [add_assoc]
    refine add_le_add_right ((Order.add_one_le_of_lt hd).trans (opow_le ((dl_lt B hB lx.le).2 fun _ => ?_))) j
    rw [os_split k4]; exact pl_lt.2 (lt_sc B σ1)

/-! ### Kinds with the bound 0 -/
variable (B hB) in
/-- Ω^(i+1) · ω^y. -/
noncomputable def tm (i : ℕ) (y : CNF X) : X := B.tp hB (pl (om B hB i) y)
theorem tm_lt {i y y'} : tm B hB i y < tm B hB i y' ↔ y < y' := (B.tp_lt hB).trans pl_lt
theorem lv_tm (i y) : B.lv (tm B hB i y) = K + 1 := lv_tp B hB _
theorem tp_om (i) : Tp B (om B hB i) := fun y hy => by rw [List.eq_of_mem_replicate hy, lv_tp]
theorem tp_tm {τ i y} (h : Tp B τ) : Tp B (pl τ (sg (tm B hB i y))) := fun x hx => by
  rcases mem_pl _ hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx, lv_tm]
/-- Terms of level K + 1 between Ω^(i+1) and Ω^(i+1) · ω^y. -/
theorem ex_tm {i y s} (hy : Lw B y) (h1 : tm B hB i nl ≤ s) (h2 : s < tm B hB i y) : ∃ y1 : CNF X, Lw B y1 ∧ y1 < y ∧ s = tm B hB i y1 ∧ ∀ w ∈ y1.1, w ∈ (B.arg s).1 := by
  have ls : B.lv s = K + 1 := by
    have := (B.lt_iff _ _).1 h2
    rw [lv_tm] at this
    rcases h1.lt_or_eq with h | h
    · have := (B.lt_iff _ _).1 h; rw [lv_tm] at this; have := hB s; omega
    · rw [← h, lv_tm]
  have a2 : B.arg s < pl (om B hB i) y := by
    have := (((B.lt_iff _ _).1 h2).resolve_left (by rw [lv_tm]; omega)).2
    rwa [tm, arg_tp] at this
  have a1 : om B hB i ≤ B.arg s := by
    have : pl (om B hB i) nl = om B hB i := os_mono.injective (by rw [os_pl]; exact add_zero _)
    rcases h1.lt_or_eq with h | h
    · have := (((B.lt_iff _ _).1 h).resolve_left (by rw [lv_tm]; omega)).2
      rw [tm, arg_tp] at this; rw [‹pl _ nl = _›] at this; exact this.le
    · rw [← h, tm, arg_tp, this]
  obtain ⟨σ0, σ1, e, g0, g1⟩ := ex_split B hB (B.arg s)
  have e' := os_split e
  have : σ0 = om B hB i := by
    rcases lt_trichotomy σ0 (om B hB i) with q | q | q
    · exact absurd (gap B (tp_om i) g1 q e) (not_lt.2 a1)
    · exact q
    · refine absurd (a2.trans_le ?_) (not_lt.2 (show σ0 ≤ B.arg s by rw [e']; exact le_pl' _ _))
      refine le_trans ?_ (tp_step B hB g0 q)
      exact (pl_lt.2 (os_mono.lt_iff_lt.1 (by rw [os_sg]; exact os_lw B hB hy))).le
  subst this
  rw [e'] at a2
  refine ⟨σ1, g1, pl_lt.1 a2, ?_, fun w hw => by rw [e]; exact List.mem_append_right _ hw⟩
  rcases lt_trichotomy s (tm B hB i σ1) with h | h | h
  · have := (((B.lt_iff _ _).1 h).resolve_left (by rw [lv_tm]; omega)).2
    rw [tm, arg_tp, ← e'] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := (((B.lt_iff _ _).1 h).resolve_left (by rw [lv_tm]; omega)).2
    rw [tm, arg_tp, ← e'] at this; exact absurd this (lt_irrefl _)

theorem ts_up {i V Y Z} (h : TS K K V Y Z) (P) : TS K K V (pt P (K + i + 1) Y) (pt P (K + i + 1) Z) := by
  cases h with
  | inn h =>
    refine .inn ?_
    cases h with
    | rm C S i' =>
      change Mv K K (plug [(P, K + i + 1)] (plug C _)) (plug [(P, K + i + 1)] (plug C _))
      rw [← plug_app, ← plug_app]; exact .rm _ S i'
    | zero Q j B S n =>
      change Mv K K (plug [(P, K + i + 1)] (plug ((Q, j) :: B) _)) (plug [(P, K + i + 1)] (plug B _))
      rw [← plug_app, ← plug_app]; exact .zero Q j (B ++ [(P, K + i + 1)]) S n
    | go A B S i' n hb h h' h'' =>
      change Mv K K (plug [(P, K + i + 1)] (plug (A ++ B) _)) (plug [(P, K + i + 1)] (plug (A ++ B) _))
      rw [← plug_app, ← plug_app, List.append_assoc]
      refine .go A (B ++ [(P, K + i + 1)]) S i' n hb h (fun f B' e => ?_) (by simp)
      cases B with
      | nil => have := h'' rfl; omega
      | cons g B => cases e; exact h' _ _ rfl
    | st C S i' n hb =>
      change Mv K K (plug [(P, K + i + 1)] (plug C _)) (plug [(P, K + i + 1)] (plug C _))
      rw [← plug_app, ← plug_app]; exact .st _ S i' n hb
  | sup C S i' hi hC =>
    change TS K K V (plug [(P, K + i + 1)] (plug C _)) (plug [(P, K + i + 1)] (plug C _))
    rw [← plug_app, ← plug_app]
    refine .sup _ S i' hi fun f hf => ?_
    rcases List.mem_append.1 hf with h | h
    · exact hC f h
    · rw [List.mem_singleton.1 h]; change i' + 1 ≤ K + i + 1; omega
variable (B hB) in
/-- What the last leaf of kind K + i + 1 does. -/
def Bs (Θ : CNF X) (g : (ℕ → F) → X → Prop) (i : ℕ) : Prop := ∀ P p τ, Tp B τ → Real K K (KT B Θ g) P (p + ω ^ dl B τ) →
  Real K K (KT B Θ g) (pt P (K + i + 1) nil) (p + ω ^ dl B (pl τ (sg (tm B hB i nl))))
/-- **What a point of kind K + i + 1 does.** -/
theorem sp {i} (hi : Bs B hB Θ g i) {Y a} (h : Real K K (KT B Θ g) Y a) : ∀ y, Lw B y → (∀ V i, KT B Θ g V i → i < os y → i < a) → ∀ P p τ, Tp B τ →
    Real K K (KT B Θ g) P (p + ω ^ dl B τ) → Real K K (KT B Θ g) (pt P (K + i + 1) Y) (p + ω ^ dl B (pl τ (sg (tm B hB i y)))) := by
  have step : ∀ {Y y P p τ}, Lw B y → Tp B τ → Real K K (KT B Θ g) P (p + ω ^ dl B τ) → (∀ V y1, KT B Θ g V (os y1) → Lw B y1 → y1 < y →
      ∀ x, B.lv x = K → (∃ r, os (B.arg x) = os τ + r ∧ r < ω ^ (rk (tm B hB i y1) + 1)) → ∀ d < ω ^ (rk x + 1), ∃ Z, TS K K V (pt P (K + i + 1) Y) Z ∧ Real K K (KT B Θ g) Z (p + d + 1)) →
      Real K K (KT B Θ g) (pt P (K + i + 1) Y) (p + ω ^ dl B (pl τ (sg (tm B hB i y)))) := by
    intro Y y P p τ hy hτ r H
    refine .lim' fun i' hi' V hV => ?_
    have b : Real K K (KT B Θ g) (pt P (K + i + 1) Y) (p + ω ^ dl B (pl τ (sg (tm B hB i nl)))) := by
      rcases reflTransGen_iff_eq_or_transGen.1 (era (β := K) K Y [(P, K + i + 1)]) with h | h
      · have h : pt P (K + i + 1) nil = pt P (K + i + 1) Y := h
        rw [← h]; exact hi P p τ hτ r
      · exact (hi P p τ hτ r).ups h
    have old : i' < p + ω ^ dl B (pl τ (sg (tm B hB i nl))) → ∃ X', TS K K V (pt P (K + i + 1) Y) X' ∧ Real K K (KT B Θ g) X' (i' + 1) := fun q =>
      (b.inv i' q V hV).resolve_left fun ⟨S, h, _⟩ => by injection h with _ h; omega
    rcases lt_or_ge i' p with q | q
    · exact old (q.trans_le le_self_add)
    obtain ⟨d, rfl⟩ := exists_add_of_le q
    have hi' := lt_of_add_lt_add_left hi'
    rcases lead hV rfl with rfl | ⟨x, h1, h2, h3, h4, h5⟩
    · exact old (add_lt_add_right (opow_pos _ omega0_pos) p)
    by_cases c : B.lv x = K → B.arg x < pl τ (sg (tm B hB i nl))
    · exact old (add_lt_add_right (h5.trans_le (opow_le ((dl_lt B hB h1).2 c))) p)
    push Not at c
    obtain ⟨lx, c⟩ := c
    have l := (dl_lt B hB h1).1 ((opow_lt_opow_iff_right one_lt_omega0).1 (h4.trans_lt hi')) lx
    have c' := os_mono.monotone c
    have l' := os_mono l
    rw [os_pl, os_sg] at c' l'
    obtain ⟨r', er⟩ := exists_add_of_le (le_self_add.trans c')
    rw [er] at c' l'
    have c' := (add_le_add_iff_left _).1 c'
    have l' := lt_of_add_lt_add_left l'
    rcases lead_o er with rfl | ⟨s, hs, g1, g2⟩
    · exact absurd c' (not_le.2 (pw_pos _))
    have s1 : tm B hB i nl ≤ s := by
      rw [← not_lt, ← rk_lt, not_lt]
      exact Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 (c'.trans_lt g2))
    have s2 : s < tm B hB i y := rk_lt.1 ((opow_lt_opow_iff_right one_lt_omega0).1 (g1.trans_lt l'))
    obtain ⟨y1, k1, k2, rfl, k3⟩ := ex_tm hy s1 s2
    have hs' := h2.mem hs
    refine H V y1 ⟨y1, fun w hw => ⟨k1 w hw, hs'.mem (k3 w hw)⟩, rfl, fun w hw hv => h3 w hw ?_⟩ k1 k2 x lx ⟨r', er, g2⟩ d h5
    rw [vis_high (by omega)]
    exact .go hs (by rw [lv_tm]; omega) (hv.sub k3)
  have fin : ∀ {x τ y1}, B.lv x = K → (∃ r, os (B.arg x) = os τ + r ∧ r < ω ^ (rk (tm B hB i y1) + 1)) → rk x < dl B (pl τ (sg (tm B hB i (sc B y1)))) := fun {x τ y1} lx ⟨r, e, h⟩ => by
    refine (dl_lt B hB lx.le).2 fun _ => os_mono.lt_iff_lt.1 ?_
    rw [e, os_pl, os_sg]
    exact (add_lt_add_iff_left _).2 (h.trans_le (opow_le (rk_lt.2 (tm_lt.2 (lt_sc B y1)))))
  induction h with
  | @gap Y a b _ h ih => exact fun y hy H => ih y hy fun V i hV hi => h V i hV (H V i hV hi)
  | @top S a hS ih =>
    intro y hy H P p τ hτ r
    refine step hy hτ r fun V y1 k0 k1 k2 x lx ⟨r', er, hr⟩ d hd => ?_
    have l' := Order.lt_add_one_iff.1 (H V _ k0 (os_mono k2))
    have run : ∀ n : ℕ, ∃ τ', Tp B τ' ∧ os τ' = os τ + pw (tm B hB i y1) * ((n + 1 : ℕ) : Ordinal.{0}) ∧ Real K K (KT B Θ g) (rep P (K + i + 1) S n) (p + ω ^ dl B τ') := fun n => by
      induction n with
      | zero => exact ⟨_, tp_tm hτ, by simp [os_pl, os_sg], ih y1 k1 (fun V i _ hi => hi.trans_le l') P p τ hτ r⟩
      | succ n ihn =>
        obtain ⟨τ', h1, h2, h3⟩ := ihn
        exact ⟨_, tp_tm h1, by rw [os_pl, os_sg, h2, Nat.cast_succ (n + 1), mul_add_one, ← add_assoc], ih y1 k1 (fun V i _ hi => hi.trans_le l') _ p τ' h1 h3⟩
    rw [opow_add_one] at hr
    obtain ⟨n, hn, hr⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hr
    obtain ⟨n, rfl⟩ := lt_omega0.1 hn
    obtain ⟨τ', h1, h2, h3⟩ := run n
    refine ⟨_, .inn (.zero P (K + i + 1) [] S n), h3.le ?_⟩
    rw [add_assoc]
    refine add_le_add_right ((Order.add_one_le_of_lt hd).trans (opow_le ((dl_lt B hB lx.le).2 fun _ => os_mono.lt_iff_lt.1 ?_))) p
    rw [er, h2]
    refine (add_lt_add_iff_left _).2 (hr.trans_le ?_)
    rw [pw_rk]; gcongr; exact Nat.le_succ n
  | @lim Y a f h h' ih =>
    intro y hy H P p τ hτ r
    refine step hy hτ r fun V y1 k0 k1 k2 x lx hr d hd => ?_
    have l' := H V _ k0 (os_mono k2)
    have := ih _ l' V k0 (sc B y1) (lw_sc B k1) (fun V i _ hi => by rwa [os_sc] at hi) P p τ hτ r
    refine ⟨_, ts_up (h _ l' V k0) P, this.le ?_⟩
    rw [add_assoc]
    exact add_le_add_right ((Order.add_one_le_of_lt hd).trans (opow_le (fin lx hr))) p
end LogicUnity.CrossRepo.RoadFootZerosTop
