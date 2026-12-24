import LogicUnity.CrossRepo.RoadWeakBaseCltAx

/-!
# WEAK BASE: every structure that satisfies the list is realized, in every model of RCA₀

* `Mu`: the numbers of the marks, a sequence of the model: a mark follows the one before it at once if the structure says "consecutive", and leaves out one mark if not.
* `Spec`, `Main`: the name of a place is computed from the names of its parts; the names are in the order of the places.
* `clt_real`: **if R satisfies `Axm R n` and the seeds get elements of a linear order in increasing order, there is an increasing tuple of names with the relations R**, and its set is closed.
The inductions are over the places below n, for bounded formulas about one coded tuple; the existence of the tuple is one Σ⁰₁ induction.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Inside the structure -/

theorem pos_of {p : 𝔐.N} (h : p ≠ 0) : 0 < p := pos_iff_ne_zero.mpr h
theorem one_le_of {p : 𝔐.N} (h : p ≠ 0) : 1 ≤ p := by have := (succ_le 0 p).mpr (pos_of h); rwa [zero_add] at this

section
variable {R : RS 𝔐} {n : 𝔐.N} (A : Axm R n)
include A

theorem Axm.pos : 0 < n := zero_lt_one'.trans A.two
theorem Axm.iz {p : 𝔐.N} (i : R.I p) : p ≠ 0 := fun e => A.zI (e ▸ i)
theorem Axm.self {p : 𝔐.N} (hp : p < n) (i : R.I p) : R.N 0 p p := ⟨(A.s1 p hp p hp i).mpr rfl, i, fun a h => absurd h (not_lt_zero a)⟩
theorem Axm.ind_cut {p a b : 𝔐.N} (hp : p < n) (ha : a < n) (hb : b < n) (i : R.I p) (H : R.N a b p) : a = 0 ∧ b = p := A.cut1 p hp a ha b hb 0 A.pos p hp H (A.self hp i)
theorem Axm.cut_z {p b : 𝔐.N} (hp : p < n) (hb : b < n) (H : R.N 0 b p) : p = b := (A.s1 b hb p hp H.2.1).mp H.1
theorem Axm.nonind {p : 𝔐.N} (hp : p < n) (ne : p ≠ 0) (i : ¬ R.I p) : ∃ a, a < n ∧ ∃ b, b < n ∧ (a ≠ 0 ∧ R.N a b p) := by
  obtain ⟨a, ha, b, hb, H⟩ := A.cut p hp ne
  refine ⟨a, ha, b, hb, fun e => i ?_, H⟩
  subst e; rw [A.cut_z hp hb H]; exact H.2.1
theorem Axm.cut_lt {p a b : 𝔐.N} (hp : p < n) (ha : a < n) (hb : b < n) (ne : a ≠ 0) (H : R.N a b p) : b < p :=
  lt_of_le_of_ne (A.cutL p hp a ha b hb H).2 fun e => by subst e; exact ne (A.ind_cut hp ha hb H.2.1 H).1
theorem Axm.cut_step {p a b a' e : 𝔐.N} (hp : p < n) (ha : a < n) (hb : b < n) (ha' : a' < n) (he : e < n) (H : R.N a b p) (H' : R.N a' e a) : b ≤ e := by
  by_contra k
  exact H.2.2 a' (A.cutL a ha a' ha' e he H').1 ((A.s2 a ha b hb p hp a' ha' e he H.2.1 H' (not_le.mp k)).mp H.1)
theorem Axm.fac_m {p x m : 𝔐.N} (hp : p < n) (hx : x < n) (hm : m < n) (H : R.P x m p) : R.M m := A.tM x hx m hm p hp H.2.1
theorem Axm.fac_ind {p x m : 𝔐.N} (hp : p < n) (hx : x < n) (hm : m < n) (H : R.P x m p) : R.I x := by
  by_contra i
  by_cases e : x = 0
  · subst e; exact A.iz H.1 ((A.t0 m hm p hp (A.fac_m hp hx hm H)).mp H.2.1)
  · obtain ⟨a, ha, b, hb, ne, K⟩ := A.nonind hx e i
    exact H.2.2 a (A.cutL x hx a ha b hb K).1 ((A.t1 x hx m hm p hp a ha b hb (A.fac_m hp hx hm H) K ne).mp H.2.1)
theorem Axm.fac_step {p x m x' k : 𝔐.N} (hp : p < n) (hx : x < n) (hm : m < n) (hx' : x' < n) (hk : k < n) (H : R.P x m p) (H' : R.P x' k x) : m ≤ k := by
  by_contra l
  exact H.2.2 x' (A.facL x hx x' hx' k hk H').1 ((A.t3 x hx m hm p hp x' hx' k hk (A.fac_m hp hx hm H) H' (not_le.mp l)).mp H.2.1)
theorem Axm.fac_open {p x m : 𝔐.N} (hp : p < n) (hx : x < n) (hm : m < n) (H : R.P x m p) : ¬ R.C p := (A.fac p hp H.1).mpr ⟨x, hx, m, hm, H⟩
theorem Axm.mark_ind {m : 𝔐.N} (hm : m < n) (H : R.M m) : R.I m := (A.mark m hm H).1
theorem Axm.mark_o {m : 𝔐.N} (hm : m < n) (H : R.M m) : 1 < m := (A.facL m hm 1 A.two m hm (A.mark m hm H)).1
theorem Axm.o_mark : ¬ R.M 1 := fun H => RCA0.irrefl _ (A.mark_o A.two H)
end

/-! ### The numbers of the marks -/

/-- What a place adds to the number. -/
def StepR (R : RS 𝔐) (q y y' : 𝔐.N) : Prop :=
  (¬ R.M q ∧ y' = y) ∨ (R.M q ∧ ((∃ a, a < q ∧ R.X a q) ∧ y' = y + 1)) ∨ (R.M q ∧ ((¬ ∃ a, a < q ∧ R.X a q) ∧ y' = y + 1 + 1))
/-- **u is the sequence of the numbers of the marks**, for the places below n. -/
def Mu (R : RS 𝔐) (n u : 𝔐.N) : Prop := ent u 0 = 0 ∧ ∀ p, p + 1 < n → StepR R (p + 1) (ent u p) (ent u (p + 1))

theorem RS.Bd.step {R : RS 𝔐} (B : R.Bd) : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => StepR R (v 0) (v 1) (v 2) := by unfold StepR; bdd [B.M.app1, B.X.app2]

theorem mu_ex {R : RS 𝔐} (B : R.Bd) {n : 𝔐.N} (hn : 0 < n) : ∃ u, Mu R n u := by
  obtain ⟨F, f, h0, h⟩ := rec_ex (R := fun p y y' => StepR R (p + 1) y y') (by bdd [B.step.app3]) (P := fun _ => (0 : 𝔐.N) = 0) (by bdd) (a := 0) rfl fun p y _ => by
    refine (Classical.em (R.M (p + 1))).elim (fun c => ?_) fun c => ⟨y, rfl, .inl ⟨c, rfl⟩⟩
    exact (Classical.em (∃ a, a < p + 1 ∧ R.X a (p + 1))).elim (fun d => ⟨_, rfl, .inr (.inl ⟨c, d, rfl⟩)⟩) fun d => ⟨_, rfl, .inr (.inr ⟨c, d, rfl⟩)⟩
  obtain ⟨u, -, -, hu⟩ := exists_seq (R := fun i y => f.val i = y) (f.graph (.var 0) (.var 1)) n fun i _ => ⟨_, rfl⟩
  exact ⟨u, (hu 0 hn).symm.trans h0, fun p hp => by rw [← hu p ((lt_succ_self p).trans hp), ← hu (p + 1) hp]; exact (h p).2⟩

section
variable {R : RS 𝔐} {n u : 𝔐.N} (B : R.Bd) (A : Axm R n) (U : Mu R n u)
include U

theorem StepR.le {q y y' : 𝔐.N} (h : StepR R q y y') : y ≤ y' := by
  rcases h with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  exacts [le_rfl, (lt_succ_self _).le, ((lt_succ_self _).trans (lt_succ_self _)).le]

theorem mu_mono {p : 𝔐.N} : ∀ q, q < n → p ≤ q → ent u p ≤ ent u q := by
  refine indF (by bdd [Fn0.ent]) (fun _ h => by rw [le_antisymm h zero_le]) fun q ih hq h => ?_
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (ih ((lt_succ_self q).trans hq) ((lt_succ_le _ _).mp h)).trans (StepR.le U (U.2 q hq))

include B
theorem mu_const {a : 𝔐.N} : ∀ q, q < n → a ≤ q → (∀ c, c < q + 1 → a < c → ¬ R.M c) → ent u q = ent u a := by
  refine indF (by bdd [Fn0.ent, B.M.app1]) (fun _ h _ => by rw [le_antisymm h zero_le]) fun q ih hq h no => ?_
  rcases h.eq_or_lt with rfl | h
  · rfl
  have q1 := lt_succ_self q
  rw [← ih (q1.trans hq) ((lt_succ_le _ _).mp h) fun c hc => no c (hc.trans (lt_succ_self _))]
  rcases U.2 q hq with ⟨-, e⟩ | ⟨m, -⟩ | ⟨m, -⟩
  exacts [e, absurd m (no _ (lt_succ_self _) h), absurd m (no _ (lt_succ_self _) h)]

include A
theorem mu_one : ent u 1 = 0 := by
  have := U.2 0 (by rw [zero_add]; exact A.two)
  rw [zero_add, U.1] at this
  rcases this with ⟨-, e⟩ | ⟨m, -⟩ | ⟨m, -⟩
  exacts [e, absurd m A.o_mark, absurd m A.o_mark]

/-- The step from a to the mark b, if no mark lies between. -/
theorem mu_next {a b : 𝔐.N} (hb : b < n) (l : a < b) (mb : R.M b) (no : ∀ c, c < n → R.M c → a < c → ¬ c < b) :
    ((∃ a, a < b ∧ R.X a b) ∧ ent u b = ent u a + 1) ∨ ((¬ ∃ a, a < b ∧ R.X a b) ∧ ent u b = ent u a + 1 + 1) := by
  obtain ⟨d, rfl⟩ := (zero_or_succ b).resolve_left fun e => not_lt_zero a (e ▸ l)
  have hd := lt_succ_self d
  rw [← mu_const B U d (hd.trans hb) ((lt_succ_le _ _).mp l) fun c hc ac m => no c (hc.trans hb) m ac hc]
  rcases U.2 d hb with ⟨m, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  exacts [absurd mb m, .inl h, .inr h]

theorem mu_lt {a b : 𝔐.N} (hb : b < n) (l : a < b) (mb : R.M b) : ent u a < ent u b := by
  obtain ⟨d, rfl⟩ := (zero_or_succ b).resolve_left fun e => not_lt_zero a (e ▸ l)
  have hd := lt_succ_self d
  refine (mu_mono U d (hd.trans hb) ((lt_succ_le _ _).mp l)).trans_lt ?_
  rcases U.2 d hb with ⟨m, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact absurd mb m
  · rw [h]; exact lt_succ_self _
  · rw [h]; exact (lt_succ_self _).trans (lt_succ_self _)

theorem mu_pos {m : 𝔐.N} (hm : m < n) (H : R.M m) : ent u m ≠ 0 := fun e => not_lt_zero _ (e ▸ mu_lt B A U hm (A.mark_o hm H) H)
theorem mu_prd {m : 𝔐.N} (hm : m < n) (H : R.M m) : ent u m = prd (ent u m) + 1 := by
  obtain ⟨j, e⟩ := (zero_or_succ (ent u m)).resolve_left (mu_pos B A U hm H)
  rw [e, prd_succ]
theorem prd_mono {a b : 𝔐.N} (h : a ≤ b) : prd a ≤ prd b := by
  rcases zero_or_succ a with rfl | ⟨c, rfl⟩
  · rw [prd_zero]; exact zero_le
  · rcases zero_or_succ b with rfl | ⟨d, rfl⟩
    · exact absurd ((lt_succ_self c).trans_le h) (not_lt_zero c)
    · rw [prd_succ, prd_succ]; exact le_of_add_le_add_right h
theorem prd_lt {a b : 𝔐.N} (hb : b < n) (ha : a < n) (l : a < b) (ma : R.M a) (mb : R.M b) : prd (ent u a) < prd (ent u b) := by
  have := mu_lt B A U hb l mb
  rw [mu_prd B A U ha ma, mu_prd B A U hb mb] at this
  exact lt_of_add_lt_add_right this

/-- **"Consecutive" is right.** -/
theorem mu_iff {a b : 𝔐.N} (ha : a < n) (hb : b < n) (qa : a = 1 ∨ R.M a) (mb : R.M b) : R.X a b ↔ ent u b = ent u a + 1 := by
  constructor
  · intro H
    obtain ⟨-, -, l, no⟩ := A.nx a ha b hb H
    exact (mu_next B A U hb l mb no).elim And.right fun h => absurd ⟨a, l, H⟩ h.1
  · intro e
    have l : a < b := by
      by_contra c
      have := mu_mono U a ha (not_lt.mp c)
      rw [e] at this; exact absurd (lt_succ_self _) (not_lt.mpr this)
    have no (c) (hc : c < n) (mc : R.M c) (l1 : a < c) : ¬ c < b := fun l2 => by
      have h1 := (succ_le _ _).mpr (mu_lt B A U hc l1 mc)
      have h2 := mu_lt B A U hb l2 mb
      rw [e] at h2; exact not_lt.mpr h1 h2
    rcases mu_next B A U hb l mb no with ⟨⟨a', l', H⟩, -⟩ | ⟨-, h⟩
    swap
    · exact absurd (e.symm.trans h) (lt_succ_self _).ne
    obtain ⟨qa', -, -, no'⟩ := A.nx a' (l'.trans hb) b hb H
    have low {p : 𝔐.N} (hp : p < n) (q : p = 1 ∨ R.M p) : ¬ p < 1 := fun h => by
      obtain rfl := lt_one h
      exact q.elim (fun e => zero_lt_one'.ne e) fun m => A.iz (A.mark_ind hp m) rfl
    have : a' = a := by
      rcases lt_trichotomy a' a with k | k | k
      · rcases qa with rfl | ma
        · exact absurd k (low (l'.trans hb) qa')
        · exact absurd l (no' a ha ma k)
      · exact k
      · rcases qa' with rfl | ma
        · exact absurd k (low ha qa)
        · exact absurd l' (no a' (l'.trans hb) ma k)
    exact this ▸ H
end

/-! ### The names of the places -/

/-- The places of seeds: closed, indecomposable, not 1. -/
def Sdp (R : RS 𝔐) (p : 𝔐.N) : Prop := R.C p ∧ (R.I p ∧ p ≠ 1)

/-- The seeds: elements of D for the seed places below n, in increasing order. -/
structure SdOk (R : RS 𝔐) (D L : Set 𝔐.N) (n : 𝔐.N) (τ : 𝔐.N → 𝔐.N → Prop) : Prop where
  bd : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => τ (v 0) (v 1)
  ex : ∀ p, p < n → Sdp R p → ∃ s, τ p s
  dom : ∀ p, p < n → ∀ s, τ p s → s ∈ D
  mono : ∀ p, p < n → ∀ q, q < n → Sdp R p → Sdp R q → p < q → ∀ s t, τ p s → τ q t → Less L s t

/-- The name of the place p is made from the names of its parts. -/
structure Spec (R : RS 𝔐) (D L : Set 𝔐.N) (n u : 𝔐.N) (τ : 𝔐.N → 𝔐.N → Prop) (x p : 𝔐.N) : Prop where
  nm : ent x p ∈ NmD D L
  z : p = 0 → len (ent x p) = 0
  o : p = 1 → One (ent x p)
  cut : ∀ a, a < p → ∀ b, b < p → a ≠ 0 → R.N a b p → LastR (ent x p) (ent x a) (ent x b)
  fac : ∀ y, y < p → ∀ m, m < n → R.P y m p → FacR (ent x p) (ent x y) (prd (ent u m))
  sd : Sdp R p → ∃ s, s < ent x p + 1 ∧ (τ p s ∧ SeedAt s (ent x p))

/-- What the names of the places satisfy. -/
structure Main (R : RS 𝔐) (D L : Set 𝔐.N) (n u : 𝔐.N) (τ : 𝔐.N → 𝔐.N → Prop) (x p : 𝔐.N) : Prop where
  spec : Spec R D L n u τ x p
  ind : R.I p → len (ent x p) = 1
  clo : R.C p → ClP (ent x p)
  inc : ∀ q, q < p → Less (NmL L) (ent x q) (ent x p)

section
variable {R : RS 𝔐} {D L : Set 𝔐.N} {n u : 𝔐.N} {τ : 𝔐.N → 𝔐.N → Prop}

theorem sig_main (l : Lin D L) (B : R.Bd) (hτ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => τ (v 0) (v 1)) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Main R D L n u τ (v 0) (v 1) := by
  have o := names_lin l
  have h1 := o.dom; have h2 := o.graph
  have e (x p : 𝔐.N) : Main R D L n u τ x p ↔ (ent x p ∈ NmD D L ∧ (p = 0 → len (ent x p) = 0) ∧ (p = 1 → One (ent x p)) ∧ (∀ a, a < p → ∀ b, b < p → ¬ a = 0 → R.N a b p → LastR (ent x p) (ent x a) (ent x b)) ∧
      (∀ y, y < p → ∀ m, m < n → R.P y m p → FacR (ent x p) (ent x y) (prd (ent u m))) ∧ ((R.C p ∧ (R.I p ∧ ¬ p = 1)) → ∃ s, s < ent x p + 1 ∧ (τ p s ∧ SeedAt s (ent x p)))) ∧
      (R.I p → len (ent x p) = 1) ∧ (R.C p → ClP (ent x p)) ∧ ∀ q, q < p → Less (NmL L) (ent x q) (ent x p) :=
    ⟨fun h => ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6⟩, h.2, h.3, h.4⟩, fun h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  simp only [e]
  bdd [Fn0.memF h1, Fn0.less h2, Fn0.one, Fn0.clP, sig_lastR, sig_facR, Fn0.seedAt, B.N.app3, B.P.app3, B.C.app1, B.I.app1, hτ.app2, Fn0.prd, Fn0.len, Fn0.ent]

theorem Main.congr {x x' p : 𝔐.N} (e : ∀ q, q < p + 1 → ent x' q = ent x q) (h : Main R D L n u τ x p) : Main R D L n u τ x' p := by
  have ep := e p (lt_succ_self p)
  have eq {q} (hq : q < p) := e q (hq.trans (lt_succ_self p))
  refine ⟨⟨ep ▸ h.1.1, fun z => ep ▸ h.1.2 z, fun z => ep ▸ h.1.3 z, fun a ha b hb ne H => ?_, fun y hy m hm H => ?_, fun s => ep ▸ h.1.6 s⟩, fun i => ep ▸ h.2 i, fun c => ep ▸ h.3 c, fun q hq => ?_⟩
  · rw [ep, eq ha, eq hb]; exact h.1.4 a ha b hb ne H
  · rw [ep, eq hy]; exact h.1.5 y hy m hm H
  · rw [ep, eq hq]; exact h.4 q hq

variable (l : Lin D L) (B : R.Bd) (A : Axm R n) (U : Mu R n u) (T : SdOk R D L n τ)
include l B A U T

omit T in
/-- The last cut of a place, also for indecomposable places. -/
theorem Main.last {x p a b : 𝔐.N} (hp : p < n) (ha : a < n) (hb : b < n) (h : Main R D L n u τ x p) (z : Main R D L n u τ x 0) (H : R.N a b p) : LastR (ent x p) (ent x a) (ent x b) := by
  by_cases e : a = 0
  · subst e
    rw [← A.cut_z hp hb H]
    exact lastR_self (h.ind (by rw [A.cut_z hp hb H]; exact H.2.1)) (z.spec.z rfl)
  · exact h.spec.cut a (A.cutL p hp a ha b hb H).1 b (A.cut_lt hp ha hb e H) e H

omit T in
theorem closed_place {p : 𝔐.N} (hp : p < n) (H : R.C p) : p = 0 ∨ p = 1 ∨ Sdp R p := by
  by_cases e : p = 1
  · exact .inr (.inl e)
  · exact (A.cI p hp H).imp id fun i => .inr ⟨H, i, e⟩

/-- **The names are in the order of the places.** -/
theorem main_of_spec {x p : 𝔐.N} (hp : p < n) (ih : ∀ q, q < p → Main R D L n u τ x q) (h : Spec R D L n u τ x p) : Main R D L n u τ x p := by
  have o := names_lin l
  -- the first three facts
  have ci : (R.I p → len (ent x p) = 1) ∧ (R.C p → ClP (ent x p)) := by
    have J (s : Sdp R p) : len (ent x p) = 1 ∧ len (snd (ent (ent x p) 0)) = 0 := by obtain ⟨s, -, -, k⟩ := h.sd s; exact ⟨k.1, k.2.2⟩
    constructor
    · intro i
      by_cases c : R.C p
      · rcases closed_place l B A U hp c with e | e | s
        exacts [absurd e (A.iz i), (h.o e).1, (J s).1]
      · obtain ⟨y, hy, m, hm, H⟩ := (A.fac p hp i).mp c
        exact (h.fac y (A.facL p hp y hy m hm H).1 m hm H).1
    · intro c
      rcases closed_place l B A U hp c with e | e | s
      exacts [.inl (h.z e), .inr ⟨(h.o e).1, (h.o e).2.2⟩, .inr (J s)]
  refine ⟨h, ci.1, ci.2, ?_⟩
  by_cases p0 : p = 0
  · subst p0; exact fun q hq => absurd hq (not_lt_zero q)
  have M0 : Main R D L n u τ x 0 := ih 0 (pos_of p0)
  have dm {q} (hq : q < p) : ent x q ∈ NmD D L := (ih q hq).spec.nm
  have Lst {q a b} (hq : q < p) (ha : a < n) (hb : b < n) (H : R.N a b q) := (ih q hq).last l B A U (hq.trans hp) ha hb M0 H
  have F {q y m} (hq : q < p) (hy : y < n) (hm : m < n) (H : R.P y m q) : FacR (ent x q) (ent x y) (prd (ent u m)) := (ih q hq).spec.fac y (A.facL q (hq.trans hp) y hy m hm H).1 m hm H
  have Fp {y m} (hy : y < n) (hm : m < n) (H : R.P y m p) : FacR (ent x p) (ent x y) (prd (ent u m)) := h.fac y (A.facL p hp y hy m hm H).1 m hm H
  refine strongF (by have := o.graph; bdd [Fn0.less, Fn0.ent]) fun q iq qp => ?_
  have hq := qp.trans hp
  obtain ⟨a, ha, b, hb, H⟩ := A.cut p hp p0
  have ap := (A.cutL p hp a ha b hb H).1
  have Lp : LastR (ent x p) (ent x a) (ent x b) := by
    by_cases e : a = 0
    · subst e
      rw [← A.cut_z hp hb H]
      exact lastR_self (ci.1 (by rw [A.cut_z hp hb H]; exact H.2.1)) (M0.spec.z rfl)
    · exact h.cut a ap b (A.cut_lt hp ha hb e H) e H
  -- below a part of p
  have below {c : 𝔐.N} (cp : c < p) (qc : q ≤ c) (k : Less (NmL L) (ent x c) (ent x p)) : Less (NmL L) (ent x q) (ent x p) := by
    rcases qc.eq_or_lt with rfl | qc
    · exact k
    · exact o.tr _ _ _ (dm qp) (dm cp) h.nm ((ih c cp).inc q qc) k
  by_cases q0 : q = 0
  · subst q0
    refine lexL.mpr ⟨0, ?_, zero_le, fun i hi => absurd hi (not_lt_zero i), .inl (M0.spec.z rfl).symm⟩
    exact pos_of Lp.2.ne
  obtain ⟨c, hc, d, hd, K⟩ := A.cut q hq q0
  have cq := (A.cutL q hq c hc d hd K).1
  rcases lt_trichotomy a c with k | rfl | k
  · exact Lp.lt l (Lst qp hc hd K) (dm ap) ((ih c (cq.trans qp)).inc a k) (iq c cq (cq.trans qp))
  · by_cases a0 : a = 0
    · -- both are indecomposable
      subst a0
      have ip : R.I p := by rw [A.cut_z hp hb H]; exact H.2.1
      have iq' : R.I q := by rw [A.cut_z hq hd K]; exact K.2.1
      by_cases cp : R.C p
      · obtain sp : Sdp R p := by
          rcases closed_place l B A U hp cp with e | e | s
          · exact absurd e p0
          · subst e; exact absurd (lt_one qp) q0
          · exact s
        obtain ⟨s, -, hs, kp⟩ := h.sd sp
        by_cases cq : R.C q
        · rcases closed_place l B A U hq cq with e | e | s'
          · exact absurd e q0
          · have := (ih q qp).spec.o e
            refine (one_lt this.1 kp.1).mpr (.inl ?_)
            rw [this.2.1, kp.2.1]; exact zero_olt s
          · obtain ⟨t, -, ht, kq⟩ := (ih q qp).spec.sd s'
            exact (seedAt_lt kq kp).mpr (T.mono q hq p hp s' sp qp t s ht hs)
        · obtain ⟨y, hy, m, hm, G⟩ := (A.fac q hq iq').mp cq
          have yq := (A.facL q hq y hy m hm G).1
          exact ((F qp hy hm G).closed kp.1 kp.2.2).mpr (iq y yq (yq.trans qp))
      · obtain ⟨y, hy, m, hm, G⟩ := (A.fac p hp ip).mp cp
        have yp := (A.facL p hp y hy m hm G).1
        have Gp := Fp hy hm G
        by_cases cq : R.C q
        · exact below yp (not_lt.mp fun t => lt_asymm qp ((A.mulC p hp q hq y hy m hm G cq q0).mpr t)) Gp.left
        · obtain ⟨y', hy', k, hk, G'⟩ := (A.fac q hq iq').mp cq
          have yq := (A.facL q hq y' hy' k hk G').1
          rcases lt_trichotomy y y' with e | rfl | e
          · exact Gp.lt l (F qp hy' hk G') (dm yp) (dm (yq.trans qp)) ((ih y' (yq.trans qp)).inc y e) (iq y' yq (yq.trans qp))
          · have := (A.mulE q hq p hp y hy k hk m hm G' G).mp qp
            exact ((F qp hy hk G').same l Gp (dm yp)).mpr (prd_lt B A U hm hk this (A.fac_m hq hy hk G') (A.fac_m hp hy hm G))
          · exact below yp ((A.mulL q hq p hp y' hy' k hk y hy m hm G' G e).mp qp) Gp.left
    · have bp := A.cut_lt hp ha hb a0 H
      exact ((Lst qp ha hd K).same l Lp (dm ap)).mpr ((ih b bp).inc d ((A.sumE q hq p hp a ha d hd b hb K H).mp qp))
  · exact below ap ((A.sumL q hq p hp c hc d hd a ha b hb K H k).mp qp) Lp.left

/-- **The name of a place exists.** -/
theorem spec_ex {x p : 𝔐.N} (hp : p < n) (ih : ∀ q, q < p → Main R D L n u τ x q) : ∃ z, ∀ x', (∀ q, q < p → ent x' q = ent x q) → ent x' p = z → Spec R D L n u τ x' p := by
  have o := names_lin l
  by_cases p0 : p = 0
  · subst p0
    exact ⟨0, fun x' _ e => ⟨by rw [e]; exact pw_nil, fun _ => by rw [e]; exact len_zero, fun h => absurd h zero_lt_one'.ne, fun a ha => absurd ha (not_lt_zero a), fun a ha => absurd ha (not_lt_zero a), fun s => absurd rfl (A.iz s.2.1)⟩⟩
  have M0 : Main R D L n u τ x 0 := ih 0 (pos_of p0)
  by_cases i : R.I p
  swap
  · -- a sum
    obtain ⟨a, ha, b, hb, a0, H⟩ := A.nonind hp p0 i
    have ap := (A.cutL p hp a ha b hb H).1
    have bp := A.cut_lt hp ha hb a0 H
    have da := (ih a ap).spec.nm
    have b1 := (ih b bp).ind H.2.1
    obtain ⟨a', ha', e, he, K⟩ := A.cut a ha a0
    have La := (ih a ap).last l B A U ha ha' he M0 K
    have be := A.cut_step hp ha hb ha' he H K
    have ep : e < p := ((A.cutL a ha a' ha' e he K).2).trans_lt ap
    obtain ⟨z, hz, sz⟩ := snoc_mk da (nm_term (ih b bp).spec.nm b1) (La.2.all (td_lin l) da (nm_term (ih b bp).spec.nm b1) fun q => by
      have q : Less (NmL L) (ent x e) (ent x b) := lexL.mpr ((lexS_one La.1 b1).mpr q)
      rcases be.eq_or_lt with rfl | be
      · exact o.irr _ (ih b bp).spec.nm q
      · exact o.asymm (ih b bp).spec.nm (ih e ep).spec.nm ((ih e ep).inc b be) q)
    refine ⟨z, fun x' e e' => ⟨e' ▸ hz, fun h => absurd h p0, fun h => absurd A.oI (h ▸ i), fun c hc d hd _ H' => ?_, fun y _ m _ H' => absurd H'.1 i, fun s => absurd s.2.1 i⟩⟩
    obtain ⟨rfl, rfl⟩ := A.cut1 p hp a ha b hb c (hc.trans hp) d (hd.trans hp) H H'
    rw [e', e a ap, e b bp]; exact ⟨b1, sz⟩
  have nocut {a b} (ha : a < p) (hb : b < p) (ne : a ≠ 0) (H : R.N a b p) : False := ne (A.ind_cut hp (ha.trans hp) (hb.trans hp) i H).1
  by_cases c : R.C p
  · have nofac {y m} (hy : y < p) (hm : m < n) (H : R.P y m p) : False := A.fac_open hp (hy.trans hp) hm H c
    by_cases p1 : p = 1
    · obtain ⟨z, h1, h2, h3⟩ := one_mk (L := L) (t := pair 0 0) (show pair 0 0 ∈ TD D from ⟨by rw [fst_pair, snd_pair], .inl (fst_pair _ _), by rw [snd_pair]; exact pw_nil⟩)
      refine ⟨z, fun x' _ e => ⟨e ▸ h1, fun h => absurd h p0, fun _ => ⟨e ▸ h2, by rw [e, h3, fst_pair], by rw [e, h3, snd_pair, len_zero]⟩, fun _ ha _ hb ne H => (nocut ha hb ne H).elim, fun _ hy _ hm H => (nofac hy hm H).elim, fun s => absurd p1 s.2.2⟩⟩
    · obtain ⟨s, hs⟩ := T.ex p hp ⟨c, i, p1⟩
      obtain ⟨z, h1, h2, h3⟩ := one_mk (L := L) (t := pair (s + 1) 0) (show pair (s + 1) 0 ∈ TD D from ⟨by rw [fst_pair, snd_pair], .inr ⟨s, by rw [fst_pair]; exact lt_succ_self s, fst_pair _ _, T.dom p hp s hs⟩, by rw [snd_pair]; exact pw_nil⟩)
      have k : SeedAt s z := ⟨h2, by rw [h3, fst_pair], by rw [h3, snd_pair, len_zero]⟩
      exact ⟨z, fun x' _ e => ⟨e ▸ h1, fun h => absurd h p0, fun h => absurd h p1, fun _ ha _ hb ne H => (nocut ha hb ne H).elim, fun _ hy _ hm H => (nofac hy hm H).elim, fun _ => ⟨s, e ▸ k.lt, hs, e ▸ k⟩⟩⟩
  · -- a product
    obtain ⟨y, hy, m, hm, H⟩ := (A.fac p hp i).mp c
    have yp := (A.facL p hp y hy m hm H).1
    have iy := A.fac_ind hp hy hm H
    have My := ih y yp
    have y1 := My.ind iy
    have ty := nm_term My.spec.nm y1
    have low : ∀ j, j < len (snd (ent (ent x y) 0)) → ¬ Less (NLt 𝔐) (ent (snd (ent (ent x y) 0)) j) (prd (ent u m)) := by
      by_cases cy : R.C y
      · have z := ((My.clo cy).resolve_left fun e => zero_lt_one'.ne (e.symm.trans y1)).2
        exact fun j hj => absurd (z ▸ hj) (not_lt_zero j)
      · obtain ⟨y', hy', k, hk, G⟩ := (A.fac y hy iy).mp cy
        have Gy := My.spec.fac y' (A.facL y hy y' hy' k hk G).1 k hk G
        exact Gy.2.2.2.all nlt_lin (nm_exp My.spec.nm y1) trivial fun q => not_lt.mpr (prd_mono B A U (mu_mono U k hk (A.fac_step hp hy hm hy' hk H G))) (nlt.mp q)
    obtain ⟨w, hw, sw⟩ := snoc_mk (nm_exp My.spec.nm y1) (Set.mem_univ _) low
    obtain ⟨z, h1, h2, h3⟩ := one_mk (L := L) (t := pair (fst (ent (ent x y) 0)) w) (show pair (fst (ent (ent x y) 0)) w ∈ TD D from ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact ty.2.1, by rw [snd_pair]; exact hw⟩)
    refine ⟨z, fun x' e e' => ⟨e' ▸ h1, fun h => absurd h p0, fun h => absurd A.oC (h ▸ c), fun _ ha _ hb ne H => (nocut ha hb ne H).elim, fun y' hy' m' hm' H' => ?_, fun s => absurd s.1 c⟩⟩
    obtain ⟨rfl, rfl⟩ := A.fac1 p hp y hy m hm y' (hy'.trans hp) m' hm' H H'
    rw [e', e y yp]
    exact ⟨h2, y1, by rw [h3, fst_pair], by rw [h3, snd_pair]; exact sw⟩

/-- **The names of all places exist, as one tuple of the model.** -/
theorem main_ex : ∃ x, IsSeq x ∧ len x = n ∧ ∀ p, p < n → Main R D L n u τ x p := by
  have hM := sig_main (n := n) (u := u) l B T.bd
  have key : ∀ k, ∃ x, k ≤ n → len x = k ∧ ∀ p, p < k → Main R D L n u τ x p := by
    refine induction _ (Sig1.mk (R := fun v x => v 0 ≤ n → len x = v 0 ∧ ∀ p, p < v 0 → Main R D L n u τ x p) (by bdd [hM.app2, Fn0.len])) ⟨0, fun _ => ⟨len_zero, fun p h => absurd h (not_lt_zero p)⟩⟩ ?_
    rintro k ⟨x, hx⟩
    by_cases h : k + 1 ≤ n
    swap; · exact ⟨0, fun h' => absurd h' h⟩
    have kn := (succ_le _ _).mp h
    obtain ⟨-, h2⟩ := hx kn.le
    obtain ⟨z, hz⟩ := spec_ex l B A U T kn h2
    obtain ⟨x', k1, k2, k3⟩ := snoc x k z
    have M' (p) (hp : p < k) : Main R D L n u τ x' p := (h2 p hp).congr fun q hq => k3 q (hq.trans_le ((succ_le _ _).mpr hp))
    refine ⟨x', fun _ => ⟨k1, fun p hp => ?_⟩⟩
    rcases (lt_succ _ _).mp hp with q | rfl
    · exact M' p q
    · exact main_of_spec l B A U T kn M' (hz x' k3 k2)
  obtain ⟨x, hx⟩ := key n
  obtain ⟨h1, h2⟩ := hx le_rfl
  obtain ⟨x', k1, k2, k3⟩ := seq_code x
  exact ⟨x', k1, k2.trans h1, fun p hp => (h2 p hp).congr fun q hq => k3 q (h1 ▸ hq.trans_le ((succ_le _ _).mpr hp))⟩

/-! ### The relations between the names -/

variable {x : 𝔐.N} (sx : IsSeq x) (lx : len x = n) (H : ∀ p, p < n → Main R D L n u τ x p)
include H

omit T in
theorem main_mark {m : 𝔐.N} (hm : m < n) (h : R.M m) : Mrk (prd (ent u m)) (ent x m) :=
  ((mrk_fac ((H 1 A.two).spec.o rfl)).mp ((H m hm).spec.fac 1 (A.mark_o hm h) m hm (A.mark m hm h))).1

include sx lx in
omit T in
theorem main_tup : Tup (NmD D L) (NmL L) n x := ⟨sx, lx, fun p hp => (H p hp).spec.nm, fun p hp => (H p hp).inc⟩

include sx lx in
omit T in
/-- **The set of the names is closed.** -/
theorem main_closed : Closed n x := by
  have o := names_lin l
  have z0 := (H 0 A.pos).spec.z rfl
  refine ⟨⟨0, A.pos, z0⟩, ⟨1, A.two, (H 1 A.two).spec.o rfl⟩, fun p hp k _ ek => ?_, fun p hp e k _ ek => ?_⟩
  · have p0 : p ≠ 0 := fun e => by subst e; rw [z0] at ek; exact succ_ne_zero _ ek.symm
    obtain ⟨a, ha, b, hb, K⟩ := A.cut p hp p0
    obtain ⟨b1, s1, s2, s3⟩ := (H p hp).last l B A U hp ha hb (H 0 A.pos) K
    have e := succ_inj _ _ (s1.symm.trans ek)
    exact ⟨⟨a, ha, e, fun i hi => s2 i (e ▸ hi)⟩, b, hb, b1, by rw [← s3, e]⟩
  · have i : R.I p := by
      by_contra i
      have p0 : p ≠ 0 := fun h => by subst h; exact zero_lt_one'.ne (z0.symm.trans e)
      obtain ⟨a, ha, b, hb, a0, K⟩ := A.nonind hp p0 i
      have La := (H p hp).last l B A U hp ha hb (H 0 A.pos) K
      have : len (ent x a) = 0 := succ_inj _ _ (by rw [← La.2.1, e, zero_add])
      exact lexS_nil this (lexL.mp ((H a ha).inc 0 (pos_of a0)))
    have c : ¬ R.C p := fun c => by
      rcases (H p hp).clo c with h | h
      · exact zero_lt_one'.ne (h.symm.trans e)
      · exact succ_ne_zero _ (ek.symm.trans h.2)
    obtain ⟨y, hy, m, hm, G⟩ := (A.fac p hp i).mp c
    obtain ⟨-, y1, f1, s1, s2, s3⟩ := (H p hp).spec.fac y (A.facL p hp y hy m hm G).1 m hm G
    have e := succ_inj _ _ (s1.symm.trans ek)
    exact ⟨⟨y, hy, y1, f1, e, fun i hi => s2 i (e ▸ hi)⟩, m, hm, by rw [← e, s3]; exact main_mark l B A U H hm (A.fac_m hp hy hm G)⟩

include sx lx in
omit T in
/-- **The relations between the names are those of the structure.** -/
theorem main_agree : Agree n R (relT L x) := by
  have o := names_lin l
  have hT := (td_lin l).graph
  have X := main_tup l B A U sx lx H
  have cl := main_closed l B A U sx lx H
  have hP : Pat D L x := ⟨lx.symm ▸ X, lx.symm ▸ cl⟩
  have inj {a b} (ha : a < n) (hb : b < n) := X.eq_iff o ha hb
  have dm {p} (hp : p < n) := (H p hp).spec.nm
  have z0 := (H 0 A.pos).spec.z rfl
  have nz {p} (hp : p < n) : len (ent x p) = 0 ↔ p = 0 := hP.nz l (lx.symm ▸ hp)
  have Lst {p a b} (hp : p < n) (ha : a < n) (hb : b < n) (K : R.N a b p) := (H p hp).last l B A U hp ha hb (H 0 A.pos) K
  have F {p y m} (hp : p < n) (hy : y < n) (hm : m < n) (K : R.P y m p) : FacR (ent x p) (ent x y) (prd (ent u m)) := (H p hp).spec.fac y (A.facL p hp y hy m hm K).1 m hm K
  have mk {m} (hm : m < n) (h : R.M m) := main_mark l B A U H hm h
  -- a last cut of a name comes from the structure
  have cut {c a b} (hc : c < n) (ha : a < n) (hb : b < n) (K : LastR (ent x c) (ent x a) (ent x b)) : R.N a b c := by
    obtain ⟨a1, ha1, b1, hb1, G⟩ := A.cut c hc fun e => K.2.ne ((nz hc).mpr e)
    obtain ⟨e1, e2⟩ := K.uniq (Lst hc ha1 hb1 G) (dm ha).1 (dm hb).1 (dm ha1).1 (dm hb1).1
    rw [(inj ha ha1).mp e1, (inj hb hb1).mp e2]; exact G
  have hI (p) (hp : p < n) : R.I p ↔ len (ent x p) = 1 := by
    refine ⟨(H p hp).ind, fun i => ?_⟩
    exact (cut hp A.pos hp (lastR_self i z0)).2.1
  have hC (p) (hp : p < n) : R.C p ↔ ClP (ent x p) := by
    refine ⟨(H p hp).clo, fun c => ?_⟩
    rcases c with e | c
    · rw [(nz hp).mp e]; exact A.zC
    · by_contra nc
      obtain ⟨y, hy, m, hm, G⟩ := (A.fac p hp ((hI p hp).mpr c.1)).mp nc
      exact (F hp hy hm G).2.2.2.ne c.2
  have fc {q y m} (hq : q < n) (hy : y < n) (hm : m < n) (mm : R.M m) (K : FacR (ent x q) (ent x y) (prd (ent u m))) : R.P y m q := by
    have i := (hI q hq).mpr K.1
    obtain ⟨y1, hy1, m1, hm1, G⟩ := (A.fac q hq i).mp fun c => ((hC q hq).mp c).elim (fun e => zero_lt_one'.ne (e.symm.trans K.1)) fun c => K.2.2.2.ne c.2
    obtain ⟨e1, e2⟩ := K.uniq (F hq hy1 hm1 G) (dm hy) (dm hy1)
    have M1 := A.fac_m hq hy1 hm1 G
    have : m = m1 := by
      rcases lt_trichotomy m m1 with k | k | k
      · exact absurd e2 (prd_lt B A U hm1 hm k mm M1).ne
      · exact k
      · exact absurd e2 (prd_lt B A U hm hm1 k M1 mm).ne'
    rw [(inj hy hy1).mp e1, this]; exact G
  have o1 := (H 1 A.two).spec.o rfl
  have hO (p) (hp : p < n) : R.O p ↔ One (ent x p) := (A.one p hp).trans ((axm_of_closed l hP).one p (lx.symm ▸ hp)).symm
  have hM (p) (hp : p < n) : R.M p ↔ IsM (ent x p) := by
    refine ⟨fun h => ⟨_, (mk hp h).lt, mk hp h⟩, fun ⟨j, _, h⟩ => ?_⟩
    have G := (mrk_fac (x := ent x 1) (p := ent x p) (j := j) o1).mpr ⟨h, h.2.2.1⟩
    have i := (hI p hp).mpr h.1
    obtain ⟨y1, hy1, m1, hm1, K⟩ := (A.fac p hp i).mp fun c => ((hC p hp).mp c).elim (fun e => zero_lt_one'.ne (e.symm.trans h.1)) fun c => G.2.2.2.ne c.2
    obtain ⟨e1, e2⟩ := G.uniq (F hp hy1 hm1 K) (dm A.two) (dm hy1)
    have M1 := A.fac_m hp hy1 hm1 K
    have : p = m1 := by
      refine (inj hp hm1).mp (nm_one (dm hp) (dm hm1) h.1 (mk hm1 M1).1 (h.2.1.trans (mk hm1 M1).2.1.symm) ?_)
      refine seq_ext (nm_exp (dm hp) h.1).1 (nm_exp (dm hm1) (mk hm1 M1).1).1 (h.2.2.1.trans (mk hm1 M1).2.2.1.symm) fun i hi => ?_
      obtain rfl := lt_one (h.2.2.1 ▸ hi)
      rw [h.2.2.2, (mk hm1 M1).2.2.2, e2]
    exact this ▸ M1
  have hX (a) (ha : a < n) (b) (hb : b < n) : R.X a b ↔ Nxt (ent x a) (ent x b) := by
    have val {a j} (ha : a < n) (h : Mrk j (ent x a)) : R.M a ∧ ent u a = j + 1 := by
      have m := (hM a ha).mpr ⟨j, h.lt, h⟩
      exact ⟨m, by rw [mu_prd B A U ha m, (mk ha m).uniq h]⟩
    constructor
    · intro h
      obtain ⟨qa, mb, -⟩ := A.nx a ha b hb h
      have e := (mu_iff B A U ha hb qa mb).mp h
      have kb := mk hb mb
      rw [e, prd_succ] at kb
      rcases qa with rfl | ma
      · rw [mu_one B A U] at kb; exact .inl ⟨o1, kb⟩
      · have ka := mk ha ma
        rw [mu_prd B A U ha ma] at kb
        exact .inr ⟨_, ka.lt, ka, kb⟩
    · rintro (⟨h1, h2⟩ | ⟨j, -, h1, h2⟩)
      · obtain ⟨mb, e⟩ := val hb h2
        obtain rfl := (A.one a ha).mp ((hO a ha).mpr h1)
        exact (mu_iff B A U ha hb (.inl rfl) mb).mpr (by rw [e, mu_one B A U])
      · obtain ⟨mb, e⟩ := val hb h2
        obtain ⟨ma, e'⟩ := val ha h1
        exact (mu_iff B A U ha hb (.inr ma) mb).mpr (by rw [e, e'])
  have le {a b} (ha : a < n) (hb : b < n) (h : a ≤ b) : ¬ Less (NmL L) (ent x b) (ent x a) := fun k => not_lt.mpr h ((X.lt_iff o hb ha).mp k)
  have hS : ∀ b, b < n → ∀ a, a < n → ∀ c, c < n → (R.S a b c ↔ AddR (TL L) (ent x a) (ent x b) (ent x c)) := by
    refine strongF (by bdd [B.S.app3, Fn0.addR hT, Fn0.ent]) fun b ib hb => ?_
    by_cases b0 : b = 0
    · subst b0
      intro a ha c hc
      rw [A.s0 a ha c hc, add_nil z0, inj hc ha]
    by_cases i : R.I b
    · have b1 := (hI b hb).mp i
      refine strongF (by bdd [B.S.app3, Fn0.addR hT, Fn0.ent]) fun a ia ha c hc => ?_
      by_cases a0 : a = 0
      · subst a0
        rw [A.s1 b hb c hc i, nil_add z0 (dm ha).1 (dm hb).1 (dm hc).1, inj hc hb]
      obtain ⟨a', ha', e, he, K⟩ := A.cut a ha a0
      have G := Lst ha ha' he K
      by_cases k : e < b
      · rw [A.s2 a ha b hb c hc a' ha' e he i K k, ia a' (A.cutL a ha a' ha' e he K).1 ha' c hc]
        exact (add_absorb l G b1 ((X.lt_iff o he hb).mpr k)).symm
      · have k := not_lt.mp k
        rw [A.s3 a ha b hb c hc a' ha' e he i K k, add_glue l G (dm ha) (dm hb) b1 (le hb he k)]
        exact ⟨Lst hc ha hb, cut hc ha hb⟩
    · intro a ha c hc
      obtain ⟨b', hb', f, hf, ne, K⟩ := A.nonind hb b0 i
      have G := Lst hb hb' hf K
      have lb := (A.cutL b hb b' hb' f hf K).1
      rw [A.s4 a ha b hb c hc b' hb' f hf K ne, add_last G (fun e => ne ((nz hb').mp e)) (dm hc)]
      constructor
      · rintro ⟨c', hc', h1, h2⟩
        exact ⟨_, dm hc', Lst hc hc' hf h1, (ib b' lb hb' a ha c' hc').mp h2⟩
      · rintro ⟨z, hz, h1, h2⟩
        obtain ⟨c', hc', f', hf', Q⟩ := A.cut c hc fun e => h1.2.ne ((nz hc).mpr e)
        obtain ⟨rfl, e2⟩ := h1.uniq (Lst hc hc' hf' Q) hz.1 (dm hf).1 (dm hc').1 (dm hf').1
        rw [← (inj hf hf').mp e2] at Q
        exact ⟨c', hc', Q, (ib b' lb hb' a ha c' hc').mpr h2⟩
  have hTt (m) (hm : m < n) (q) (hq : q < n) : ∀ y, y < n → (R.T y m q ↔ TimesR (ent x y) (ent x m) (ent x q)) := by
    by_cases mm : R.M m
    swap
    · exact fun y hy => iff_of_false (fun t => mm (A.tM y hy m hm q hq t)) fun ⟨j, h1, h2, _⟩ => mm ((hM m hm).mpr ⟨j, h1, h2⟩)
    have em := mk hm mm
    refine strongF (by bdd [B.T.app3, Fn0.timesR, Fn0.ent]) fun y ih hy => ?_
    by_cases y0 : y = 0
    · subst y0; rw [A.t0 m hm q hq mm, times_nil em z0, nz hq]
    have PF : R.P y m q ↔ FacR (ent x q) (ent x y) (prd (ent u m)) := ⟨F hq hy hm, fc hq hy hm mm⟩
    by_cases i : R.I y
    swap
    · obtain ⟨a, ha, b, hb, ne, K⟩ := A.nonind hy y0 i
      rw [A.t1 y hy m hm q hq a ha b hb mm K ne, ih a (A.cutL y hy a ha b hb K).1 ha]
      exact (times_head em (Lst hy ha hb K) fun e => ne ((nz ha).mp e)).symm
    have y1 := (hI y hy).mp i
    by_cases c : R.C y
    · rw [A.t2 y hy m hm q hq mm i c, times_closed em y1 (((hC y hy).mp c).resolve_left fun e => zero_lt_one'.ne (e.symm.trans y1)).2]; exact PF
    · obtain ⟨y', hy', k, hk, K⟩ := (A.fac y hy i).mp c
      have G := F hy hy' hk K
      by_cases z : k < m
      · rw [A.t3 y hy m hm q hq y' hy' k hk mm K z, ih y' (A.facL y hy y' hy' k hk K).1 hy']
        exact (times_absorb em G (prd_lt B A U hm hk z (A.fac_m hy hy' hk K) mm)).symm
      · have z := not_lt.mp z
        rw [A.t4 y hy m hm q hq y' hy' k hk mm K z, times_glue em G (dm hy) (prd_mono B A U (mu_mono U k hk z))]; exact PF
  exact ⟨fun a ha b hb d hd => hS b hb a ha d hd, hC, hO, hI, fun a ha b hb d hd => hTt b hb d hd a ha, hM, hX⟩
end

/-- **Every structure that satisfies the list is realized** along every linear order of the model, with any increasing seeds; the tuple is closed. -/
theorem clt_real {R : RS 𝔐} {D L : Set 𝔐.N} {n : 𝔐.N} {τ : 𝔐.N → 𝔐.N → Prop} (l : Lin D L) (B : R.Bd) (A : Axm R n) (T : SdOk R D L n τ) :
    ∃ x, len x = n ∧ Pat D L x ∧ Agree n R (relT L x) ∧ ∀ p, p < n → Sdp R p → ∃ s, τ p s ∧ SeedAt s (ent x p) := by
  obtain ⟨u, U⟩ := mu_ex B A.pos
  obtain ⟨x, h1, h2, H⟩ := main_ex l B A U T
  refine ⟨x, h2, ⟨?_, ?_⟩, main_agree l B A U h1 h2 H, fun p hp s => ?_⟩
  · rw [h2]; exact main_tup l B A U h1 h2 H
  · rw [h2]; exact main_closed l B A U h1 h2 H
  · obtain ⟨s, -, h⟩ := (H p hp).spec.sd s; exact ⟨s, h⟩

end LogicUnity.CrossRepo.WeakBase
