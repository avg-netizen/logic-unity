import RoadWeakBaseClosSeq
import LogicUnity.CrossRepo.RoadWeakBaseChain

/-!
# WEAK BASE: recursion, ACA₀, well-orders in every model of RCA₀

* `fun1`: a total relation with a Σ⁰₁ graph and unique values is a function of the model.
* `rec_ex`: **recursion**: from a start a and a bounded relation R that can always be met there is a function f of the model with R n (f n) (f (n+1)). `rec_fun`: with a step function.
* `SigmaCA`: Σ⁰₁ comprehension, which is ACA₀ over RCA₀. `Ari`: the arithmetical formulas; `Ari.sig0`: with `SigmaCA` they are bounded formulas with new sets. `ca_iff_ranges`: the form with ranges of injective functions.
* `Lin D L`, `WO D L`: a linear order, a well-order of the model: no sequence of the model descends. `WO.min`: a nonempty set of the model has a least element. `lex_noDescent`: pairs of numbers.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem lt_succ_self (x : 𝔐.N) : x < x + 1 := (lt_succ_le _ _).mpr le_rfl

theorem pair_eta {p : 𝔐.N} (h : ∃ x y, p = pair x y) : p = pair (fst p) (snd p) := by obtain ⟨x, y, rfl⟩ := h; rw [fst_pair, snd_pair]

/-- Bounded formulas with functions, for Σ⁰₁ with a matrix of two variables. -/
theorem Sig1.app2 {P : 𝔐.N → 𝔐.N → Prop} (h : Sig1 𝔐 fun v : Fin 2 → 𝔐.N => P (v 0) (v 1)) {a b : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig1 𝔐 fun v => P (a v) (b v) := by
  obtain ⟨θ, h, k⟩ := h
  refine ⟨_, h.substF (σ := fun i (w : Fin (m+1) → 𝔐.N) => (Fin.cons (w 0) (fun j => ![a, b] j fun l => w l.succ) : Fin 3 → 𝔐.N) i) ?_, fun v => (k ![a v, b v]).trans ?_⟩
  · intro i
    refine Fin.cases (.var 0) (fun j => ?_) i
    fin_cases j
    exacts [ha.up_pre, hb.up_pre]
  · refine exists_congr fun x => iff_of_eq (congrArg θ (funext fun i => ?_))
    refine Fin.cases rfl (fun j => ?_) i
    fin_cases j <;> rfl

/-- The matrix of a Σ⁰₁ formula with one variable, as a relation. -/
theorem Sig1.mat1 {P : 𝔐.N → Prop} (h : Sig1 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) : ∃ T : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => T (v 0) (v 1)) ∧ ∀ y, P y ↔ ∃ x, T x y := by
  obtain ⟨θ, b, k⟩ := h
  exact ⟨fun x y => θ (Fin.cons x fun _ => y),
    (b.subst (σ := fun i w => (Fin.cons (w 0) (fun _ => w 1) : Fin 2 → 𝔐.N) i) (by intro i; exact Fin.cases (.var 0) (fun _ => .var 1) i)).of_iff fun _ => Iff.rfl, fun y => k fun _ => y⟩
/-- The same with two variables. -/
theorem Sig1.mat2 {R : 𝔐.N → 𝔐.N → Prop} (h : Sig1 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) : ∃ T : 𝔐.N → 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 3 → 𝔐.N => T (v 0) (v 1) (v 2)) ∧ ∀ x y, R x y ↔ ∃ z, T z x y := by
  obtain ⟨θ, b, k⟩ := h
  exact ⟨fun z x y => θ (Fin.cons z ![x, y]),
    (b.subst (σ := fun i w => (Fin.cons (w 0) ![w 1, w 2] : Fin 3 → 𝔐.N) i) (by intro i; fin_cases i; exacts [.var 0, .var 1, .var 2])).of_iff fun _ => Iff.rfl, fun x y => k ![x, y]⟩

/-- **A total relation with a Σ⁰₁ graph and unique values is a function of the model.** -/
theorem fun1 {R : 𝔐.N → 𝔐.N → Prop} (h : Sig1 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (t : ∀ x, ∃ y, R x y) (q : ∀ x y z, R x y → R x z → y = z) :
    ∃ f : IsFun (relSet R), ∀ x, R x (f.val x) := by
  have S : relSet R ∈ 𝔐.sets := by
    obtain ⟨T, B, e⟩ := h.mat2
    refine comprehension (fun p => p ∈ relSet R)
      ((Sig1.mk (R := fun v z => v 0 = pair (fst (v 0)) (snd (v 0)) ∧ T z (fst (v 0)) (snd (v 0))) ?_).of_iff fun v => ?_)
      ((Pi1.mk (R := fun v c => v 0 = pair (fst (v 0)) (snd (v 0)) ∧ (T (fst c) (fst (v 0)) (snd c) → snd c = snd (v 0))) ?_).of_iff fun v => ?_)
    · bdd [B.app3, Fn0.fst, Fn0.snd]
    · constructor
      · rintro ⟨x, y, e', r⟩
        obtain ⟨z, hz⟩ := (e x y).mp r
        exact ⟨z, pair_eta ⟨x, y, e'⟩, by rw [e', fst_pair, snd_pair]; exact hz⟩
      · rintro ⟨z, e', hz⟩; exact ⟨_, _, e', (e _ _).mpr ⟨z, hz⟩⟩
    · bdd [B.app3, Fn0.fst, Fn0.snd]
    · constructor
      · rintro ⟨x, y, e', r⟩ c
        refine ⟨pair_eta ⟨x, y, e'⟩, fun hz => ?_⟩
        rw [e', fst_pair] at hz; rw [e', snd_pair]
        exact q x _ _ ((e _ _).mpr ⟨_, hz⟩) r
      · intro w
        obtain ⟨y, r⟩ := t (fst (v 0))
        obtain ⟨z, hz⟩ := (e _ _).mp r
        obtain ⟨e', k'⟩ := w (pair z y)
        rw [fst_pair, snd_pair] at k'
        exact ⟨_, _, e', k' hz ▸ r⟩
  have f : IsFun (relSet R) := ⟨S, fun x => (t x).imp fun y r => mem_relSet.mpr r, fun x y z a b => q x y z (mem_relSet.mp a) (mem_relSet.mp b)⟩
  exact ⟨f, fun x => mem_relSet.mp (f.pair_val x)⟩

/-! ### Recursion -/

/-- **Recursion in a model of RCA₀.** From a on, a bounded relation R that can always be met inside P, P bounded, has a sequence of the model. -/
theorem rec_ex {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) {P : 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) {a : 𝔐.N} (ha : P a)
    (t : ∀ n y, P y → ∃ y', P y' ∧ R n y y') : ∃ F, ∃ f : IsFun F, f.val 0 = a ∧ ∀ n, P (f.val n) ∧ R n (f.val n) (f.val (n + 1)) := by
  let T (n y y' : 𝔐.N) : Prop := P y → P y' ∧ R n y y'
  have hT : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => T (v 0) (v 1) (v 2) := by simp only [T]; bdd [hP.app1, hR.app3]
  let Q (n y y' : 𝔐.N) : Prop := T n y y' ∧ ∀ z, z < y' → ¬ T n y z
  have hQ : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Q (v 0) (v 1) (v 2) := by simp only [Q]; bdd [hT.app3]
  have tQ (n y : 𝔐.N) : ∃ y', Q n y y' := by
    have : ∃ y', T n y y' := by
      by_cases h : P y
      · obtain ⟨y', h'⟩ := t n y h; exact ⟨y', fun _ => h'⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    obtain ⟨y', h⟩ := this
    obtain ⟨x, h1, h2⟩ := sig_least (P := fun y' => T n y y') (Sig0.sig1 (by bdd [hT.app3])) h
    exact ⟨x, h1, h2⟩
  have uQ {n y y' y'' : 𝔐.N} (h : Q n y y') (k : Q n y y'') : y' = y'' := by
    rcases lt_trichotomy y' y'' with l | l | l
    exacts [absurd h.1 (k.2 _ l), l, absurd k.1 (h.2 _ l)]
  let H (s n : 𝔐.N) : Prop := len s = n + 1 ∧ ent s 0 = a ∧ ∀ i, i < n → Q i (ent s i) (ent s (i + 1))
  have hH : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => H (v 0) (v 1) := by simp only [H]; bdd [hQ.app3, Fn0.ent, Fn0.len]
  have tH : ∀ n, ∃ s, H s n := by
    refine induction _ (Sig1.mk (R := fun v s => H s (v 0)) (by bdd [hH.app2])) ?_ ?_
    · obtain ⟨s, h1, h2, -⟩ := snoc 0 0 a
      exact ⟨s, h1, h2, fun i h => absurd h (not_lt_zero i)⟩
    · rintro n ⟨s, h1, h2, h3⟩
      obtain ⟨y, hy⟩ := tQ n (ent s n)
      obtain ⟨s', k1, k2, k3⟩ := snoc s (n + 1) y
      refine ⟨s', k1, by rw [k3 0 ((lt_succ_le _ _).mpr zero_le), h2], fun i hi => ?_⟩
      rcases (lt_succ _ _).mp hi with l | rfl
      · rw [k3 i (l.trans (lt_succ_self _)), k3 (i + 1) (add_lt_add_left l 1)]; exact h3 i l
      · rw [k3 i (lt_succ_self _), k2]; exact hy
  have uH {s s' n n' : 𝔐.N} (h : H s n) (k : H s' n') : ∀ i, i ≤ n → i ≤ n' → ent s i = ent s' i := by
    refine indF (by bdd [Fn0.ent]) (fun _ _ => h.2.1.trans k.2.1.symm) fun i ih l l' => ?_
    have l := (succ_le _ _).mp l
    have l' := (succ_le _ _).mp l'
    have := k.2.2 i l'
    rw [← ih l.le l'.le] at this
    exact uQ (h.2.2 i l) this
  obtain ⟨f, hf⟩ := fun1 (R := fun n y => ∃ s, H s n ∧ ent s n = y) (Sig1.mk (R := fun v s => H s (v 0) ∧ ent s (v 0) = v 1) (by bdd [hH.app2, Fn0.ent]))
    (fun n => by obtain ⟨s, h⟩ := tH n; exact ⟨_, s, h, rfl⟩) (by rintro n y z ⟨s, h, rfl⟩ ⟨s', h', rfl⟩; exact uH h h' n le_rfl le_rfl)
  have at_n {s n : 𝔐.N} (h : H s n) (i) (l : i ≤ n) : ent s i = f.val i := by
    obtain ⟨s', h', e⟩ := hf i
    rw [← e]; exact uH h h' i l le_rfl
  have st (n) : Q n (f.val n) (f.val (n + 1)) := by
    obtain ⟨s, h⟩ := tH (n + 1)
    have := h.2.2 n (lt_succ_self n)
    rwa [at_n h n (lt_succ_self n).le, at_n h (n + 1) le_rfl] at this
  have z : f.val 0 = a := by obtain ⟨s, h, e⟩ := hf 0; rw [← e]; exact h.2.1
  have p : ∀ n, P (f.val n) := by
    refine pi_induction ((Pi1.mk (R := fun v y => pair (v 0) y ∈ relSet (fun n y => ∃ s, H s n ∧ ent s n = y) → P y) (by have := f.mem; bdd [hP.app1])).of_iff fun v => ?_) (z ▸ ha) fun n h => ((st n).1 h).1
    exact ⟨fun h y k => f.val_eq.mpr k ▸ h, fun h => h _ (f.pair_val _)⟩
  exact ⟨_, f, z, fun n => ⟨p n, ((st n).1 (p n)).2⟩⟩

/-- **Primitive recursion** for a step with a bounded graph. -/
theorem rec_fun {g : 𝔐.N → 𝔐.N → 𝔐.N} (hg : Fn0 fun v : Fin 2 → 𝔐.N => g (v 0) (v 1)) (a : 𝔐.N) : ∃ F, ∃ f : IsFun F, f.val 0 = a ∧ ∀ n, f.val (n + 1) = g n (f.val n) := by
  obtain ⟨F, f, h1, h2⟩ := rec_ex (R := fun n y y' => y' = g n y) (by bdd [hg.app2]) (P := fun _ => (0 : 𝔐.N) = 0) (by bdd) (a := a) rfl fun n y _ => ⟨g n y, rfl, rfl⟩
  exact ⟨F, f, h1, fun n => (h2 n).2⟩

/-! ### ACA₀ -/

variable (𝔐) in
/-- **Σ⁰₁ comprehension.** Over RCA₀ this is ACA₀. -/
def SigmaCA : Prop := ∀ P : 𝔐.N → Prop, Sig1 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) → {x | P x} ∈ 𝔐.sets

variable (𝔐) in
/-- The arithmetical formulas: quantifiers over numbers without bounds. -/
inductive Ari : {k : ℕ} → ((Fin k → 𝔐.N) → Prop) → Prop
  | base {k} {P : (Fin k → 𝔐.N) → Prop} : Sig0 𝔐 P → Ari P
  | not {k} {P : (Fin k → 𝔐.N) → Prop} : Ari P → Ari fun v => ¬ P v
  | and {k} {P Q : (Fin k → 𝔐.N) → Prop} : Ari P → Ari Q → Ari fun v => P v ∧ Q v
  | all {k} {P : (Fin (k+1) → 𝔐.N) → Prop} : Ari P → Ari fun v => ∀ x, P (Fin.cons x v)

/-- One code for n variables. -/
def tcode : (n : ℕ) → (Fin n → 𝔐.N) → 𝔐.N
  | 0, _ => 0
  | n+1, v => pair (v 0) (tcode n fun i => v i.succ)
noncomputable def tdec : (n : ℕ) → 𝔐.N → Fin n → 𝔐.N
  | 0, _ => fun i => i.elim0
  | n+1, c => Fin.cons (fst c) (tdec n (snd c))

theorem tdec_tcode : ∀ (n : ℕ) (v : Fin n → 𝔐.N), tdec n (tcode n v) = v
  | 0, _ => funext fun i => i.elim0
  | n+1, v => by
    rw [tcode, tdec, fst_pair, snd_pair, tdec_tcode n]
    funext i; exact Fin.cases rfl (fun _ => rfl) i
theorem fn0_tcode : ∀ {k : ℕ} (σ : Fin n → (Fin k → 𝔐.N) → 𝔐.N), (∀ i, Fn0 (σ i)) → Fn0 fun v => tcode n fun i => σ i v := by
  induction n with
  | zero => exact fun _ _ => .const 0
  | succ n ih => exact fun σ h => (h 0).pair (ih (fun i => σ i.succ) fun i => h i.succ)
theorem fn0_tdec : ∀ {k : ℕ} {a : (Fin k → 𝔐.N) → 𝔐.N}, Fn0 a → ∀ i, Fn0 fun v => tdec n (a v) i := by
  induction n with
  | zero => exact fun _ i => i.elim0
  | succ n ih => exact fun h i => Fin.cases h.fst (fun j => ih h.snd j) i

/-- **With Σ⁰₁ comprehension every arithmetical formula is a bounded formula with more sets as parameters.** -/
theorem Ari.sig0 (A : SigmaCA 𝔐) {P : (Fin n → 𝔐.N) → Prop} (h : Ari 𝔐 P) : Sig0 𝔐 P := by
  induction h with
  | base h => exact h
  | not _ h => exact h.not
  | and _ _ h k => exact h.and k
  | @all n P _ h =>
    have S : {c : 𝔐.N | ∃ x, ¬ P (Fin.cons x (tdec n c))} ∈ 𝔐.sets := by
      refine A _ (Sig1.mk (R := fun v x => ¬ P (Fin.cons x (tdec n (v 0)))) (.not ?_))
      refine (h.substF (σ := fun i (w : Fin 2 → 𝔐.N) => (Fin.cons (w 0) (tdec n (w 1)) : Fin (n+1) → 𝔐.N) i) ?_).of_iff fun _ => Iff.rfl
      intro i; exact Fin.cases (.var 0) (fun j => fn0_tdec (.var 1) j) i
    refine (Fn0.memF S (fn0_tcode (fun i v => v i) fun i => .var i)).not.of_iff fun v => ?_
    change _ ↔ ¬ ∃ x, ¬ P (Fin.cons x (tdec n (tcode n v)))
    rw [tdec_tcode]; push Not; rfl

theorem all_sig0 (A : SigmaCA 𝔐) {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Sig0 𝔐 fun v => ∀ x, R v x :=
  (Ari.sig0 A (.all (.base h))).of_iff fun _ => Iff.rfl
theorem ex_sig0 (A : SigmaCA 𝔐) {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Sig0 𝔐 fun v => ∃ x, R v x :=
  (all_sig0 A (R := fun v x => ¬ R v x) h.not).not.of_iff fun _ => by push Not; rfl

open Classical in
/-- **The usual form**: the range of every injective function exists. -/
theorem ca_iff_ranges : SigmaCA 𝔐 ↔ ∀ (F : Set 𝔐.N) (f : IsFun F), Function.Injective f.val → {y | ∃ x, f.val x = y} ∈ 𝔐.sets := by
  constructor
  · intro A F f _
    exact A _ ((Sig1.mk (R := fun v x => pair x (v 0) ∈ F) (by have := f.mem; bdd)).of_iff fun v => exists_congr fun x => f.val_eq)
  · intro H P hP
    obtain ⟨T, B, e⟩ := hP.mat1
    let W (p : 𝔐.N) : Prop := p = pair (fst p) (snd p) ∧ T (fst p) (snd p) ∧ ∀ x, x < fst p → ¬ T x (snd p)
    have hW : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => W (v 0) := by simp only [W]; bdd [B.app2, Fn0.fst, Fn0.snd]
    obtain ⟨f, hf⟩ := fun0 (F := fun p => if W p then 2 * snd p else 2 * p + 1) (.ite hW (by bdd [Fn0.snd]) (by bdd))
    have par {x y : 𝔐.N} (h : 2 * x = 2 * y + 1) : False := by
      rcases lt_or_ge y x with l | l
      · obtain ⟨d, rfl⟩ := (lt_iff _ _).mp l
        exact absurd h (ne_of_gt ((lt_iff _ _).mpr ⟨2 * d, by ring⟩))
      · obtain ⟨d, rfl⟩ := (le_iff _ _).mp l
        exact absurd h (ne_of_lt ((lt_iff _ _).mpr ⟨2 * d, by ring⟩))
    have two {x y : 𝔐.N} (h : 2 * x = 2 * y) : x = y := by
      rcases lt_trichotomy x y with l | l | l
      · obtain ⟨d, rfl⟩ := (lt_iff _ _).mp l
        exact absurd h (ne_of_lt ((lt_iff _ _).mpr ⟨2 * d + 1, by ring⟩))
      · exact l
      · obtain ⟨d, rfl⟩ := (lt_iff _ _).mp l
        exact absurd h.symm (ne_of_lt ((lt_iff _ _).mpr ⟨2 * d + 1, by ring⟩))
    have inj : Function.Injective f.val := by
      intro p q h
      rw [hf, hf] at h
      split_ifs at h with h1 h2 h2
      · have s := two h
        obtain ⟨e1, t1, l1⟩ := h1; obtain ⟨e2, t2, l2⟩ := h2
        rw [s] at t1 l1
        have : fst p = fst q := by
          rcases lt_trichotomy (fst p) (fst q) with l | l | l
          exacts [absurd t1 (l2 _ l), l, absurd t2 (l1 _ l)]
        rw [e1, e2, this, s]
      · exact (par h).elim
      · exact (par h.symm).elim
      · exact two (succ_inj _ _ h)
    have S := H _ f inj
    have : {y | P y} = {y : 𝔐.N | 2 * y ∈ {z | ∃ x, f.val x = z}} := by
      ext y
      change P y ↔ ∃ x, f.val x = 2 * y
      rw [e]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨x, h1, h2⟩ := sig_least (P := fun x => T x y) (Sig0.sig1 (by bdd [B.app2])) hx
        refine ⟨pair x y, ?_⟩
        rw [hf, if_pos ⟨by rw [fst_pair, snd_pair], by rw [fst_pair, snd_pair]; exact h1, by rw [fst_pair, snd_pair]; exact h2⟩, snd_pair]
      · rintro ⟨p, h⟩
        rw [hf] at h
        split_ifs at h with c
        · rw [← two h]; exact ⟨_, c.2.1⟩
        · exact (par h.symm).elim
    rw [this]
    exact set0 (by bdd)

/-! ### Well-orders -/

/-- A linear order of the model: the set D with the order whose graph is L. -/
structure Lin (D L : Set 𝔐.N) : Prop where
  dom : D ∈ 𝔐.sets
  graph : L ∈ 𝔐.sets
  irr : ∀ x, x ∈ D → ¬ Less L x x
  tr : ∀ x y z, x ∈ D → y ∈ D → z ∈ D → Less L x y → Less L y z → Less L x z
  tot : ∀ x y, x ∈ D → y ∈ D → Less L x y ∨ x = y ∨ Less L y x

theorem Lin.asymm {D L : Set 𝔐.N} (h : Lin D L) {x y : 𝔐.N} (hx : x ∈ D) (hy : y ∈ D) (l : Less L x y) : ¬ Less L y x := fun k => h.irr x hx (h.tr x y x hx hy hx l k)

/-- A well-order of the model: no sequence of the model descends. -/
structure WO (D L : Set 𝔐.N) : Prop extends Lin D L where
  nd : NoDescent D L

theorem Fn0.less {L : Set 𝔐.N} (hL : L ∈ 𝔐.sets) {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => Less L (a v) (b v) := Fn0.memF hL (ha.pair hb)

/-- **Least elements**, for a bounded condition, that is for a set of the model. -/
theorem WO.min {D L : Set 𝔐.N} (w : WO D L) {S : 𝔐.N → Prop} (hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => S (v 0)) (sub : ∀ x, S x → x ∈ D) {a : 𝔐.N} (ha : S a) : ∃ x, S x ∧ ∀ y, S y → ¬ Less L y x := by
  by_contra c
  push Not at c
  obtain ⟨F, f, -, h⟩ := rec_ex (R := fun _ y y' => Less L y' y) (by have := w.graph; bdd [Fn0.less]) hS ha fun _ y hy => c y hy
  exact w.nd ⟨F, f, fun n => sub _ (h n).1, fun n => (h n).2⟩

/-- A set of pairs of numbers in the lexicographic order has no descending sequence in the model. -/
theorem lex_noDescent {D L : Set 𝔐.N} (h : ∀ x y, x ∈ D → y ∈ D → Less L x y → fst x < fst y ∨ fst x = fst y ∧ snd x < snd y) : NoDescent D L := by
  rintro ⟨F, f, d, l⟩
  have mf := f.mem
  obtain ⟨a, ⟨n0, h0⟩, ma⟩ := sig_least (P := fun a => ∃ n, fst (f.val n) = a)
    ((Sig1.mk (R := fun v c => c = pair (fst c) (snd c) ∧ c ∈ F ∧ fst (snd c) = v 0) (by bdd [Fn0.fst, Fn0.snd])).of_iff fun v =>
      ⟨fun ⟨n, e⟩ => ⟨pair n (f.val n), by rw [fst_pair, snd_pair], f.pair_val n, by rw [snd_pair]; exact e⟩, fun ⟨c, e1, e2, e3⟩ => ⟨fst c, by rw [f.val_eq.mpr (e1 ▸ e2)]; exact e3⟩⟩) (a := fst (f.val 0)) ⟨0, rfl⟩
  obtain ⟨b, ⟨n, h1, h2⟩, mb⟩ := sig_least (P := fun b => ∃ n, fst (f.val n) = a ∧ snd (f.val n) = b)
    ((Sig1.mk (R := fun v c => c = pair (fst c) (snd c) ∧ c ∈ F ∧ fst (snd c) = a ∧ snd (snd c) = v 0) (by bdd [Fn0.fst, Fn0.snd])).of_iff fun v =>
      ⟨fun ⟨n, e, e'⟩ => ⟨pair n (f.val n), by rw [fst_pair, snd_pair], f.pair_val n, by rw [snd_pair]; exact ⟨e, e'⟩⟩, fun ⟨c, e1, e2, e3⟩ => ⟨fst c, by rw [f.val_eq.mpr (e1 ▸ e2)]; exact e3⟩⟩)
    (a := snd (f.val n0)) ⟨n0, h0, rfl⟩
  rcases h _ _ (d (n + 1)) (d n) (l n) with k | ⟨k, k'⟩
  · exact ma _ (h1 ▸ k) ⟨n + 1, rfl⟩
  · exact mb _ (h2 ▸ k') ⟨n + 1, k.trans h1, rfl⟩

#print axioms rec_fun
#print axioms ca_iff_ranges
end LogicUnity.CrossRepo.WeakBase
