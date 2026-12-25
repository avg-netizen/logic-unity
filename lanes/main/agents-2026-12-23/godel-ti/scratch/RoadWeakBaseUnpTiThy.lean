import LogicUnity.CrossRepo.RoadWeakBaseUnpTiPi
import LogicUnity.CrossRepo.RoadWeakBaseUnprovPat
import LogicUnity.CrossRepo.RoadWeakBaseUnprovCond
import LogicUnity.CrossRepo.RoadWeakBaseLopStd

/-!
# WEAK BASE: ACA₀ with induction for all formulas and transfinite induction along each notation below φ(1,0,0,0)

* `lam`: the formula "x and y are notations and x ≺ y", ∃z θ with θ bounded, without set variables; one formula for all models of RCA₀ (`sat_lam`). `la s t`: the same for two terms.
* **`tiAx N φ`**: the closure of ∀x(∀y(y ≺ x → φ(y)) → φ(x)) → ∀x(x ≺ N → φ(x)). Here N is a natural number, written as the numeral 0 + 1 + … + 1 (`nT N`); so a fixed notation is written as the numeral of its number. φ is any formula of the language with set variables,
  also with quantifiers over sets.
* **`TIx`**: `SOx` (ACA₀ with induction for all formulas) and all `tiAx N φ` where N is, on ℕ, a notation in normal form below φ(1,0,0,0). `tru_tiAx`: what the axiom says in a model. **`tix_nat`**: all axioms are true on ℕ with all sets.
* `bdd_std`: a bounded formula without set variables has the same truth value at standard numbers in ℕ and in every model of RCA₀; so `vn_std`: the number N is a notation in every model.
* **`uq_prv`**: RCA₀ derives: a set G of codes of pairs that satisfies the clauses for ≺ contains (x, y) whenever `lam` holds for x, y. This is the uniqueness `sat_unique` of `RoadWeakBaseRamCla` as a sentence; it links the formula `lam` with the function symbol χ of S + TI.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ram.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (L)
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (L_zero L_succ L_lt')
open LogicUnity.CrossRepo.WeakBase.Ram.Pit (pLt pNFV)
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx sox_nat nT ev_nT)

set_option autoImplicit false

noncomputable section

/-! ### The order as a formula -/

/-- **"x and y are notations below φ(1,0,0,0) and x ≺ y"**, for the variables 0 and 1. -/
def lam : Fml Syn.Tm 2 0 := pLt.pos.θ.ex
theorem sat_lam (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 2 → 𝔐.N) (V : Fin 0 → 𝔐.sets) : Syn.Sat lam v V ↔ chi (v 0) (v 1) = 1 := sat_ex.trans (pLt.pos.sat 𝔐 v V).symm
/-- s ≺ t. -/
def la {n k : ℕ} (s t : Syn.Tm n) : Fml Syn.Tm n k := lam.sub (cns s (cns t nil)) nil
theorem sat_la (𝔐 : Model.{0}) [RCA0 𝔐] {n k : ℕ} (s t : Syn.Tm n) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets) : Syn.Sat (la s t : Fml Syn.Tm n k) v V ↔ chi (s.val v) (t.val v) = 1 :=
  (sat_sub _ _ _ _ _).trans (sat_lam 𝔐 _ _)

/-! ### Transfinite induction -/

/-- The numeral of N, with room for n variables. -/
def nu {n : ℕ} (N : ℕ) : Syn.Tm n := (nT N).sub nil
theorem val_nu {𝔐 : Model.{0}} [RCA0 𝔐] {n : ℕ} (N : ℕ) (v : Fin n → 𝔐.N) : (nu N).val v = L N := (Syn.Tm.val_sub _ _ _).trans (ev_nT _ N)
/-- φ(y) below ∀x∀y. -/
def wk1 {m k : ℕ} (φ : Fml Syn.Tm (m+1) k) : Fml Syn.Tm (m+2) k := φ.sub (cns (.var 0) fun i => .var i.succ.succ) id
/-- ∀x(∀y(y ≺ x → φ(y)) → φ(x)). -/
def prog {m k : ℕ} (φ : Fml Syn.Tm (m+1) k) : Fml Syn.Tm m k := .all (.all (la (.var 0) (.var 1) ⟹ wk1 φ) ⟹ φ)
/-- The axiom before the closure. -/
def tiFm {m k : ℕ} (N : ℕ) (φ : Fml Syn.Tm (m+1) k) : Fml Syn.Tm m k := prog φ ⟹ .all (la (.var 0) (nu N) ⟹ φ)
/-- **Transfinite induction for φ along the notations below N**. -/
def tiAx {m k : ℕ} (N : ℕ) (φ : Fml Syn.Tm (m+1) k) : Sentence := (tiFm N φ).cl
theorem sat_wk1 {𝔐 : Model.{0}} {m k : ℕ} (φ : Fml Syn.Tm (m+1) k) (x y : 𝔐.N) (p : Fin m → 𝔐.N) (V : Fin k → 𝔐.sets) : Syn.Sat (wk1 φ) (cns y (cns x p)) V ↔ Syn.Sat φ (cns y p) V := by
  refine (sat_sub φ _ _ _ _).trans (iff_of_eq ?_); congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
/-- **What the axiom says in a model of RCA₀.** -/
theorem tru_tiAx {𝔐 : Model.{0}} [RCA0 𝔐] {m k : ℕ} (N : ℕ) (φ : Fml Syn.Tm (m+1) k) : Syn.Tru 𝔐 (tiAx N φ) ↔ ∀ (V : Fin k → 𝔐.sets) (p : Fin m → 𝔐.N),
    (∀ x, (∀ y, chi y x = 1 → Syn.Sat φ (cns y p) V) → Syn.Sat φ (cns x p) V) → ∀ x, chi x (L N) = 1 → Syn.Sat φ (cns x p) V := by
  refine (sat_cl _).trans (forall_congr' fun V => forall_congr' fun p => ?_)
  simp only [tiFm, prog, sat_imp, sat_all, sat_la, sat_wk1, val_nu]; rfl
/-- **`SOx` with transfinite induction for all formulas along each notation below φ(1,0,0,0).** -/
def TIx : Set Sentence := SOx ∪ {χ | ∃ N : ℕ, NFV (𝔐 := standard) N ∧ ∃ m k, ∃ φ : Fml Syn.Tm (m+1) k, χ = tiAx N φ}
theorem sox_tix : SOx ⊆ TIx := Set.subset_union_left
/-- **All axioms are true on ℕ.** -/
theorem tix_nat : Mod standard TIx := by
  rintro χ (h | ⟨N, -, m, k, φ, rfl⟩)
  · exact sox_nat χ h
  · refine (tru_tiAx N φ).mpr fun V p h => ?_
    have w : WellFounded fun x y : standard.N => chi x y = 1 := by
      refine Subrelation.wf (r := InvImage (· < ·) (Std.Lop.ev)) (fun {x y} e => ?_) (InvImage.wf _ wellFounded_lt)
      obtain ⟨a, b, c⟩ := chi_one.mp e
      exact (Std.Lop.vLt_ev a b).mp c
    intro x _
    exact w.induction (C := fun x => Syn.Sat φ (cns x p) V) x h

/-! ### Standard numbers -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- A number below a standard number is standard. -/
theorem lt_std {x : 𝔐.N} : ∀ {m : ℕ}, x < L m → ∃ j, j < m ∧ x = L j
  | 0, h => by rw [L_zero] at h; exact absurd h (not_lt_zero _)
  | m+1, h => by
    rw [L_succ] at h
    rcases (lt_succ _ _).mp h with h | h
    · obtain ⟨j, l, e⟩ := lt_std h; exact ⟨j, by omega, e⟩
    · exact ⟨m, by omega, h⟩
theorem val_std {n : ℕ} (v : Fin n → ℕ) (t : Syn.Tm n) : t.val (𝔐 := 𝔐) (fun i => L (v i)) = L (t.val (𝔐 := standard) v) := by
  induction t with
  | var => rfl
  | zero => exact L_zero.symm
  | one => exact (Nat.cast_one (R := 𝔐.N)).symm
  | add s t a b => exact (congrArg₂ (· + ·) a b).trans (Nat.cast_add (R := 𝔐.N) _ _).symm
  | mul s t a b => exact (congrArg₂ (· * ·) a b).trans (Nat.cast_mul (α := 𝔐.N) _ _).symm
/-- **Bounded formulas without set variables have the same truth value at standard numbers.** -/
theorem bdd_std {n k : ℕ} {θ : Fml Syn.Tm n k} (b : Bdd θ) (hk : k = 0) : ∀ (v : Fin n → ℕ) (V : Fin k → 𝔐.sets) (W : Fin k → standard.sets), Syn.Sat θ (fun i => (L (v i) : 𝔐.N)) V ↔ Syn.Sat (𝔐 := standard) θ v W := by
  induction b with
  | eq s t => intro v V W; exact (iff_of_eq (congrArg₂ _ (val_std v s) (val_std v t))).trans Gtz.L_inj
  | lt s t => intro v V W; exact (iff_of_eq (congrArg₂ _ (val_std v s) (val_std v t))).trans L_lt'
  | mem t X => subst hk; exact X.elim0
  | not _ h => intro v V W; exact not_congr (h hk v V W)
  | and _ _ h k => intro v V W; exact and_congr (h hk v V W) (k hk v V W)
  | @ball n k t φ _ h =>
    intro v V W
    rw [sat_ball, sat_ball]
    have q (j : ℕ) : (cns (L j : 𝔐.N) fun i => L (v i)) = fun i => L ((cns j v : Fin (n+1) → ℕ) i) := funext fun i => Fin.cases rfl (fun _ => rfl) i
    constructor
    · intro g j l
      refine (h hk (cns j v) V W).mp ?_
      rw [← q]
      exact g (L j) ((congrArg (L j < ·) (val_std v t)).mpr (L_lt'.mpr l))
    · intro g x l
      obtain ⟨j, l1, rfl⟩ := lt_std ((congrArg (x < ·) (val_std v t)).mp l)
      rw [q]
      exact (h hk (cns j v) V W).mpr (g j l1)
/-- **A notation of ℕ is a notation in every model.** -/
theorem vn_std {N : ℕ} (h : NFV (𝔐 := standard) N) : NFV (L N : 𝔐.N) := by
  obtain ⟨x, hx⟩ := (pNFV.pos.sat standard (cns N nil) nil).mp h
  refine (pNFV.pos.sat 𝔐 (cns (L N) nil) nil).mpr ⟨L (show ℕ from x), ?_⟩
  have := (bdd_std (𝔐 := 𝔐) pNFV.pos.b rfl (cns (show ℕ from x) (cns N nil)) nil nil).mpr hx
  convert this using 1
  funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
end

/-! ### The clauses with a set for the order -/

/-- The code (s + t)² + s of a pair. -/
def pr {n : ℕ} (s t : Syn.Tm n) : Syn.Tm n := .add (.mul (.add s t) (.add s t)) s
theorem val_pr {𝔐 : Model.{0}} [RCA0 𝔐] {n : ℕ} (s t : Syn.Tm n) (v : Fin n → 𝔐.N) : (pr s t).val v = RCA0.pair (s.val v) (t.val v) := rfl
/-- The terms of the clauses as terms of the language. -/
def tmT : Tt → Syn.Tm 8
  | .v i => if h : i < 8 then .var ⟨i, h⟩ else .zero | .z => .zero | .s x => .add (tmT x) .one | .ad x y => .add (tmT x) (tmT y) | .mu x y => .mul (tmT x) (tmT y) | .xc _ _ => .zero
/-- No χ, only the variables v 0 to v 7. -/
def pure : Tt → Bool
  | .v i => decide (i < 8) | .z => true | .s x => pure x | .ad x y => pure x && pure y | .mu x y => pure x && pure y | .xc _ _ => false
/-- An equation, or s ≺ t. -/
def atm : Tt × Tt → Fml Syn.Tm 8 1
  | (.xc s t, _) => .mem (pr (tmT s) (tmT t)) 0 | (.v i, t) => tmT (.v i) ≐ tmT t | (.z, t) => tmT .z ≐ tmT t | (.s x, t) => tmT (.s x) ≐ tmT t | (.ad x y, t) => tmT (.ad x y) ≐ tmT t | (.mu x y, t) => tmT (.mu x y) ≐ tmT t
def lit (l : Tt.Li) : Fml Syn.Tm 8 1 := if l.1 then atm l.2 else ∼(atm l.2)
/-- The literal is an equation or inequation without χ, or χ(s,t) = S0, χ(s,t) ≠ S0. -/
def good : Tt.Li → Bool
  | (_, .xc s t, .s .z) => pure s && pure t | (_, .xc _ _, _) => false | (_, s, t) => pure s && pure t
theorem good_ne {b : Bool} {s t : Tt} (h : ∀ x y, s ≠ .xc x y) (g : good (b, s, t) = true) : pure s = true ∧ pure t = true := by
  cases s with
  | xc x y => exact absurd rfl (h x y)
  | _ => simpa [good] using g
def cls (c : List Tt.Li) : Fml Syn.Tm 8 1 := c.foldr (fun l ψ => lit l ⋎ ψ) ∼(.zero ≐ .zero)
/-- The clauses without the first two, which say that χ is a function with the values 0 and 1. -/
def cla2 : List (List Tt.Li) := cla.drop 2
theorem cla2_good : ∀ c ∈ cla2, ∀ l ∈ c, good l = true := by decide
/-- (x, y) ∈ G whenever x ≺ y. -/
def concl : Fml Syn.Tm 0 1 := .all (.all (la (.var 0) (.var 1) ⟹ .mem (pr (.var 0) (.var 1)) 0))
def ccl (k : List (List Tt.Li)) : Fml Syn.Tm 0 1 := k.foldr (fun c ψ => (cls c).clN ⟹ ψ) concl
/-- **A set of pairs that satisfies the clauses contains all pairs with x ≺ y.** -/
def Uq : Sentence := (ccl cla2).allS
section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
open Classical in
/-- The characteristic function of G. -/
noncomputable def chG (G : Set 𝔐.N) (x y : 𝔐.N) : 𝔐.N := if RCA0.pair x y ∈ G then 1 else 0
theorem chG_one {G : Set 𝔐.N} {x y : 𝔐.N} : chG G x y = 1 ↔ RCA0.pair x y ∈ G := by unfold chG; split_ifs with h; exacts [iff_of_true rfl h, iff_of_false one_ne.symm h]
def sg (v : Fin 8 → 𝔐.N) (i : ℕ) : 𝔐.N := if h : i < 8 then v ⟨i, h⟩ else 0
theorem val_tmT (E : 𝔐.N → 𝔐.N → 𝔐.N) (v : Fin 8 → 𝔐.N) : ∀ t : Tt, pure t = true → (tmT t).val v = t.val E (sg v)
  | .v i, h => by have h : i < 8 := by simpa [pure] using h
                  simp only [tmT, dif_pos h, Tt.val, sg]; rfl
  | .z, _ => rfl
  | .s x, h => congrArg (· + 1) (val_tmT E v x h)
  | .ad x y, h => by simp only [pure, Bool.and_eq_true] at h; exact congrArg₂ (· + ·) (val_tmT E v x h.1) (val_tmT E v y h.2)
  | .mu x y, h => by simp only [pure, Bool.and_eq_true] at h; exact congrArg₂ (· * ·) (val_tmT E v x h.1) (val_tmT E v y h.2)
  | .xc _ _, h => by simp [pure] at h
theorem sat_atm (V : Fin 1 → 𝔐.sets) (v : Fin 8 → 𝔐.N) (b : Bool) (s t : Tt) (g : good (b, s, t) = true) : Syn.Sat (atm (s, t)) v V ↔ s.val (chG (V 0).1) (sg v) = t.val (chG (V 0).1) (sg v) := by
  have E {a b : Tt} (g : (pure a && pure b) = true) : (tmT a).val v = (tmT b).val v ↔ a.val (chG (V 0).1) (sg v) = b.val (chG (V 0).1) (sg v) := by
    rw [Bool.and_eq_true] at g; rw [val_tmT _ v _ g.1, val_tmT _ v _ g.2]
  cases s with
  | xc x y =>
    match t, g with
    | .s .z, g =>
      simp only [good, Bool.and_eq_true] at g
      refine Iff.trans ?_ (Iff.trans (chG_one (G := (V 0).1)).symm (iff_of_eq (congrArg _ (zero_add (1 : 𝔐.N)).symm)))
      rw [← val_tmT _ v _ g.1, ← val_tmT _ v _ g.2]; exact Iff.rfl
  | v i => exact E (by rw [Bool.and_eq_true]; exact good_ne (by simp) g)
  | z => exact E (by rw [Bool.and_eq_true]; exact good_ne (by simp) g)
  | s x => exact E (by rw [Bool.and_eq_true]; exact good_ne (by simp) g)
  | ad x y => exact E (by rw [Bool.and_eq_true]; exact good_ne (by simp) g)
  | mu x y => exact E (by rw [Bool.and_eq_true]; exact good_ne (by simp) g)
theorem sat_cls (V : Fin 1 → 𝔐.sets) (v : Fin 8 → 𝔐.N) : ∀ c : List Tt.Li, (∀ l ∈ c, good l = true) → (Syn.Sat (cls c) v V ↔ Ch' (chG (V 0).1) (sg v) c)
  | [], _ => iff_of_false (fun h => h rfl) (ch_nil _ _)
  | l :: c, g => by
    refine sat_or.trans (Iff.trans (or_congr ?_ (sat_cls V v c fun l h => g l (by simp [h]))) (ch_cons _ _ _ _).symm)
    obtain ⟨b, s, t⟩ := l
    have := sat_atm V v b s t (g _ (by simp))
    cases b
    · exact not_congr this
    · exact this
/-- What G ⊨ the clauses gives. -/
theorem sat_ccl (V : Fin 1 → 𝔐.sets) : ∀ k : List (List Tt.Li), (∀ c ∈ k, ∀ l ∈ c, good l = true) → (Syn.Sat (ccl k) nil V ↔ ((∀ c ∈ k, ∀ v : Fin 8 → 𝔐.N, Ch' (chG (V 0).1) (sg v) c) → Syn.Sat concl nil V))
  | [], _ => by simp [ccl]
  | c :: k, g => by
    refine (sat_imp (φ := (cls c).clN) (ψ := ccl k)).trans ?_
    rw [sat_ccl V k fun c h => g c (by simp [h]), sat_clN, List.forall_mem_cons, and_imp]
    exact imp_congr_left (forall_congr' fun v => sat_cls V v c (g c (by simp)))
end
/-- A clause of `cla2` has only the variables v 0 to v 7. -/
theorem ch_sg {𝔐 : Model.{0}} [RCA0 𝔐] (E : 𝔐.N → 𝔐.N → 𝔐.N) (σ : ℕ → 𝔐.N) (c : List Tt.Li) (g : ∀ l ∈ c, good l = true) : Ch' E (sg fun i => σ i) c → Ch' E σ c := by
  have T : ∀ t : Tt, pure t = true → t.val E (sg fun i => σ i) = t.val E σ := by
    intro t h
    induction t with
    | v i => have h : i < 8 := by simpa [pure] using h
             simp [Tt.val, sg, h]
    | z => rfl
    | s x a => exact congrArg (· + 1) (a h)
    | ad x y a b => simp only [pure, Bool.and_eq_true] at h; exact congrArg₂ (· + ·) (a h.1) (b h.2)
    | mu x y a b => simp only [pure, Bool.and_eq_true] at h; exact congrArg₂ (· * ·) (a h.1) (b h.2)
    | xc => simp [pure] at h
  rintro ⟨l, m, h⟩
  refine ⟨l, m, ?_⟩
  obtain ⟨b, s, t⟩ := l
  have g := g _ m
  have : s.val E (sg fun i => σ i) = s.val E σ ∧ t.val E (sg fun i => σ i) = t.val E σ := by
    cases s with
    | xc x y =>
      match t, g with
      | .s .z, g => simp only [good, Bool.and_eq_true] at g; exact ⟨congrArg₂ E (T _ g.1) (T _ g.2), rfl⟩
    | v i => have g := good_ne (by simp) g; exact ⟨T _ g.1, T _ g.2⟩
    | z => have g := good_ne (by simp) g; exact ⟨T _ g.1, T _ g.2⟩
    | s x => have g := good_ne (by simp) g; exact ⟨T _ g.1, T _ g.2⟩
    | ad x y => have g := good_ne (by simp) g; exact ⟨T _ g.1, T _ g.2⟩
    | mu x y => have g := good_ne (by simp) g; exact ⟨T _ g.1, T _ g.2⟩
  unfold Lh at h ⊢
  rwa [this.1, this.2] at h
/-- **RCA₀ derives the uniqueness.** -/
theorem uq_prv : Prv RCA Uq := rca_prv.{0} fun 𝔐 _ => by
  refine fun G => (sat_ccl _ cla2 cla2_good).mpr fun h => ?_
  have hE : Fn fun v : Fin 2 → 𝔐.N => chG G.1 (v 0) (v 1) := by
    unfold chG; classical exact .ite (.mem G.2 (.pair (.var 0) (.var 1))) (.const _) (.const _)
  have S : Sat (𝔐 := 𝔐) (chG G.1) := by
    intro c hc σ
    rcases (show c = _ ∨ c = _ ∨ c ∈ cla2 by simpa [cla2, cla] using hc) with rfl | rfl | hc
    · simp only [ch_cons, ch_nil, lh_ne, lh_eq, val_v, val_ch, or_false]
      by_cases a : σ 0 = σ 1
      · by_cases b : σ 2 = σ 3; exacts [.inr (.inr (by rw [a, b])), .inr (.inl b)]
      · exact .inl a
    · simp only [ch_cons, ch_nil, lh_lt, lh_eq, val_v, val_ch, val_z, or_false]
      unfold chG; split_ifs; exacts [.inr rfl, .inl rfl]
    · exact ch_sg _ σ c (cla2_good c hc) (h c hc _)
  refine fun y x => sat_imp.mpr fun l => ?_
  have l := (sat_la 𝔐 _ _ _ _).mp l
  exact chG_one.mp ((sat_unique hE S x y).trans l)
/-- **The code of a pair determines the pair.** -/
def pinj : Sentence := .all (.all (.all (.all (pr (.var 0) (.var 1) ≐ pr (.var 2) (.var 3) ⟹ .var 0 ≐ .var 2 ⋏ .var 1 ≐ .var 3))))
theorem pinj_prv : Prv RCA pinj := rca_prv.{0} fun 𝔐 _ => fun d c b a => sat_imp.mpr fun h => pair_inj h
end
end LogicUnity.CrossRepo.WeakBase.Ram.Unp
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Unp.uq_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Unp.tix_nat
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Unp.vn_std
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Unp.pinj_prv
