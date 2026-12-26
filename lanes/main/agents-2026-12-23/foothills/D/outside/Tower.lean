import Saturate

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Order 1 as an instance of `saturation`: k gaps cost k rounds of Σ¹₁ questions.** A *tower* has levels E 0, …, E k of numbers. A point x of level i < k is the collapse of a term `tm x` of level i + 1;
`K y t`: the point y, of lower level, occurs in t. The laws (`Laws`) say, for each i < k: what occurs in `tm x` on the level of x is below x; if y < x on level i, then `tm y < tm x` or y lies under a
point that occurs in `tm x`; what occurs in `tm x`, or in such points, on lower levels occurs in x. `Top`: in each model of ACA₀, the terms of level k over a set V of points are well-ordered as soon as
V is, on each level. Then level 0 has order type less than `pto 1`, the ordinal of Π¹₁-CA₀ (`tower`). Only level 0 is an initial segment.

Round i asks, for each point q of level i over the set V reached so far, for a set of such points that contains q and has no least element. The points without an answer are added to V. -/
namespace QiOutside.Witness

open QiOutside Ordinal
open LogicUnity.OrderThree (Ord)
open LogicUnity.Strength (HasType)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds (theory pto)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The laws of a tower with k gaps, on ℕ. -/
structure Laws (k : ℕ) (E : ℕ → ℕ → Prop) (lt K : ℕ → ℕ → Prop) (tm : ℕ → ℕ) : Prop where
  dj : ∀ i j x, E i x → E j x → i = j
  tr : ∀ x y z, lt x y → lt y z → lt x z
  z : ∀ x u, E 0 x → ¬ K u x
  t1 : ∀ i < k, ∀ x, E i x → E (i + 1) (tm x)
  l1 : ∀ i < k, ∀ x y, E i x → K y (tm x) → E i y → lt y x ∧ y < x
  l2 : ∀ i < k, ∀ x y, E i x → E i y → lt y x → lt (tm y) (tm x) ∨ ∃ z, K z (tm x) ∧ E i z ∧ (y = z ∨ lt y z)
  l3 : ∀ i < k, ∀ x z, E i x → K z (tm x) → E i z ∨ K z x
  l4 : ∀ i < k, ∀ x z u, E i x → K z (tm x) → E i z → K u z → K u x

section model
variable {M : Str} [T : Tru M] [Th0 M] (E : ℕ → ℕ → Prop) (lt K : ℕ → ℕ → Prop)

/-- Points of level i over V. -/
def Mm (i : ℕ) (V : Num M → Prop) (x : Num M) : Prop := sr₁ M (E i) x ∧ ∀ u, sr₂ M K u x → V u
/-- S contains q and has no least element. -/
def Des (i : ℕ) (V S : Num M → Prop) (q : Num M) : Prop := S q ∧ ∀ a, S a → Mm E K i V a ∧ ∃ b, S b ∧ sr₂ M lt b a
/-- The accessible points of level i over V, in the sense of M. -/
def Wa (i : ℕ) (V : Num M → Prop) (q : Num M) : Prop := Mm E K i V q ∧ ¬ ∃ S : Real M, Des E lt K i V (member · S) q
def VV : ℕ → Num M → Prop
  | 0 => fun _ => False
  | i + 1 => fun q => VV i q ∨ Wa E lt K i (VV i) q
/-- Each non-empty set with p has a least element. -/
def WfOn (p : Num M → Prop) : Prop := ∀ Q : Real M, (∃ x, member x Q) → (∀ x, member x Q → p x) → ∃ x, member x Q ∧ ∀ y, sr₂ M lt y x → ¬ member y Q

/-! The code of a state. -/
def bs (W : Num M → Prop) (x : Num M) : Prop := W (pair (succ (zero M)) (pair (zero M) x))
def wt (W : Num M → Prop) (x : Num M) : Prop := W (pair (succ (zero M)) (pair (succ (zero M)) x))
def Dec : ℕ → (Num M → Prop) → Num M → Prop
  | 0, _ => fun _ => False
  | i + 1, Q => fun q => Dec i (fun x => Q (pair (zero M) x)) q ∨ (Mm E K i (Dec i fun x => Q (pair (zero M) x)) q ∧
      ¬ Des E lt K i (Dec i fun x => Q (pair (zero M) x)) (wt fun x => Q (pair (succ (succ q)) x)) q)
/-- W is an answer to question q of round i. -/
def Ans (i : ℕ) (W : Num M → Prop) (q : Num M) : Prop := (q = zero M ∧ ∀ x, bs W x ↔ W (pair (zero M) x)) ∨
  ∃ m, q = succ m ∧ (∀ x, bs W x ↔ bs (fun x => W (pair (zero M) x)) x) ∧ Des E lt K i (Dec E lt K i (bs W)) (wt W) m
end model

section uniform
variable (E : ℕ → ℕ → Prop) (lt K : ℕ → ℕ → Prop) [∀ i, Ari₁ (E i)] [Ari₂ lt] [Ari₂ K]
theorem un_dec1 (i : ℕ) {D Q : ∀ P : Pt, Num P.M → Num P.M → Prop} (d : Un₂ D) (h : Un₂ Q) :
    Un₂ fun P p q => D P p q ∨ (Mm E K i (D P p) q ∧ ¬ Des E lt K i (D P p) (wt fun x => Q P p (pair (succ (succ q)) x)) q) := by
  have p := ut_pair; have e := un_sr₁ (E i); have l := un_sr₂ lt; have k := un_sr₂ K; have s := ut_succ
  unfold Mm Des Mm wt; un
theorem un_dec : ∀ (i : ℕ) {Q : ∀ P : Pt, Num P.M → Num P.M → Prop}, Un₂ Q → Un₂ fun P p => Dec E lt K i (Q P p)
  | 0, Q, h => .const _ _
  | i + 1, Q, h => by
    have p := ut_pair
    exact un_dec1 E lt K i (un_dec i (Q := fun P p x => Q P p (pair (zero P.M) x)) (by un)) h
theorem un_ans1 (i : ℕ) {D : ∀ P : Pt, Num P.M → Num P.M → Prop} (d : Un₂ D) : Un₁ fun P q => (q = zero P.M ∧ ∀ x, bs (member · P.Z) x ↔ member (pair (zero P.M) x) P.Z) ∨
    ∃ m, q = succ m ∧ (∀ x, bs (member · P.Z) x ↔ bs (fun x => member (pair (zero P.M) x) P.Z) x) ∧ Des E lt K i (D P (zero P.M)) (wt (member · P.Z)) m := by
  have p := ut_pair; have e := un_sr₁ (E i); have l := un_sr₂ lt; have k := un_sr₂ K; have s := ut_succ
  unfold Des Mm bs wt; un
theorem un_ans (i : ℕ) : Un₁ fun P q => Ans E lt K i (member · P.Z) q := by
  have p := ut_pair; have s := ut_succ
  exact un_ans1 E lt K i (D := fun P (_ : Num P.M) => Dec E lt K i (bs (member · P.Z))) (un_dec E lt K i (Q := fun P (_ : Num P.M) x => bs (member · P.Z) x) (by unfold bs; un))
end uniform

section proof
variable {M : Str} [T : Tru M] [H : Th0 M] {E : ℕ → ℕ → Prop} {lt K : ℕ → ℕ → Prop} [∀ i, Ari₁ (E i)] [Ari₂ lt] [Ari₂ K]

theorem strong {R : Num M → Prop} (h : Dn₁ R) (hs : ∀ x, (∀ y, below y x → R y) → R x) (x : Num M) : R x := by
  by_contra c
  obtain ⟨m, h1, h2⟩ := Dn₁.least (R := fun x => ¬ R x) h.not ⟨x, c⟩
  exact h1 (hs m fun y hy => not_not.1 (h2 y hy))

/-- The questions of round i. -/
def Rq (E : ℕ → ℕ → Prop) (lt K : ℕ → ℕ → Prop) (i : ℕ) (P : Pt) (q : Num P.M) : Prop := ¬ Ans E lt K i (member · P.Z) q
theorem dec_dn {Q : Num M → Prop} (h : Dn₁ Q) (i : ℕ) : Dn₁ (Dec E lt K i Q) := by
  obtain ⟨Z, hZ⟩ := h.set
  obtain rfl : (member · Z) = Q := funext fun x => propext (hZ x)
  exact ((un_dec E lt K i un_Z).dn ⟨M, ‹_›, ‹_›, Z⟩).at (zero M)

/-- An answer can be put together. -/
theorem join3 (Z X S : Real M) : ∃ W : Real M, C0 W Z ∧ bs (member · W) = (member · X) ∧ wt (member · W) = (member · S) := by
  obtain ⟨J, a, b⟩ := jn_ex X S
  obtain ⟨W, c, d⟩ := jn_ex Z J
  have d : ∀ x, member (pair (succ (zero M)) x) W ↔ member x J := fun x => Iff.of_eq (congrFun d x)
  exact ⟨W, c0_pj.2 c, funext fun x => propext ((d _).trans (Iff.of_eq (congrFun a x))), funext fun x => propext ((d _).trans (Iff.of_eq (congrFun b x)))⟩

/-- **What a round finds out.** -/
theorem round (i : ℕ) {X Y : Real M} (h : Sq M 0 (Rq E lt K i) X Y) (hV : Dec E lt K i (member · X) = VV E lt K i) : Dec E lt K (i + 1) (member · Y) = VV E lt K (i + 1) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  have cc : ∀ m, (fun x => member (pair m x) Y) = (member · (c m)) := fun m => funext fun x => propext (h1 m x).symm
  have an : ∀ m, (∃ W, C0 W (c m) ∧ Ans E lt K i (member · W) m) → C0 (c (succ m)) (c m) ∧ Ans E lt K i (member · (c (succ m))) m := by
    rintro m ⟨W, w1, w2⟩
    rcases h3 m with ⟨a, b⟩ | ⟨a, -⟩
    · exact ⟨a, not_not.1 b⟩
    · exact absurd ⟨W, w1, not_not.2 w2⟩ a
  have co : ∀ {W Z : Real M}, C0 W Z → (fun x => member (pair (zero M) x) W) = (member · Z) := fun h => funext fun x => propext (h x)
  have nz : ∀ m : Num M, ¬ succ m = zero M := fun m e => not_below_zero m (e ▸ below_succ.2 (.inr rfl))
  -- the base
  have b0 : bs (member · (c (succ (zero M)))) = (member · X) := by
    obtain ⟨W, w1, w2, -⟩ := join3 (c (zero M)) (c (zero M)) (c (zero M))
    obtain ⟨a, b⟩ := an (zero M) ⟨W, w1, .inl ⟨rfl, fun x => (Iff.of_eq (congrFun w2 x)).trans (w1 x).symm⟩⟩
    rcases b with ⟨-, b⟩ | ⟨m, e, -⟩
    · refine funext fun x => propext ((b x).trans ((a x).trans ?_)); rw [h2]
    · exact absurd e.symm (nz m)
  have base : ∀ m, bs (member · (c (succ m))) = (member · X) := by
    have e : ∀ m, bs (member · (c m)) = fun x => member (pair m (pair (succ (zero M)) (pair (zero M) x))) Y := fun m => funext fun x => propext (h1 m _)
    have p : Dt₂ (M := M) pair := ut_pair.dn ⟨M, T, H, Y⟩
    have s := dt_succ (M := M)
    have d : Dn₁ (M := M) fun m => ∀ x, member (pair (succ m) (pair (succ (zero M)) (pair (zero M) x))) Y ↔ member x X := by dn
    have key := Dn₁.ind d (fun x => (Iff.of_eq (congrFun (e _) x)).symm.trans (Iff.of_eq (congrFun b0 x))) fun m ih x => by
      have ih' : bs (member · (c (succ m))) = (member · X) := by rw [e]; exact funext fun x => propext (ih x)
      refine (Iff.of_eq (congrFun (e _) x)).symm.trans ?_
      rcases h3 (succ m) with ⟨a, b⟩ | ⟨-, b⟩
      · rcases not_not.1 b with ⟨b, -⟩ | ⟨m', -, b, -⟩
        · exact absurd b (nz m)
        · refine (b x).trans ?_; rw [co a, ih']
      · rw [b, ih']
    intro m; rw [e]; exact funext fun x => propext (key m x)
  -- the questions
  have qu : ∀ q, (∃ S : Real M, Des E lt K i (VV E lt K i) (member · S) q) ↔ Des E lt K i (VV E lt K i) (wt (member · (c (succ (succ q))))) q := fun q => by
    constructor
    · rintro ⟨S, hS⟩
      obtain ⟨W, w1, w2, w3⟩ := join3 (c (succ q)) X S
      obtain ⟨a, b⟩ := an (succ q) ⟨W, w1, .inr ⟨q, rfl, fun x => by rw [w2, co w1, base], by rw [w2, w3, hV]; exact hS⟩⟩
      rcases b with ⟨b, -⟩ | ⟨m, e, -, b⟩
      · exact absurd b (nz q)
      · obtain rfl := succ_inj e; rwa [base, hV] at b
    · intro h
      have d : Dn₁ (wt (member · (c (succ (succ q))))) := by
        have p : Dt₂ (M := M) pair := ut_pair.dn ⟨M, T, H, Y⟩
        unfold wt; dn
      obtain ⟨S, hS⟩ := d.set
      refine ⟨S, ?_⟩
      rwa [show (member · S) = wt (member · (c (succ (succ q)))) from funext fun x => propext (hS x)]
  funext q
  show (Dec E lt K i (fun x => member (pair (zero M) x) Y) q ∨ (Mm E K i (Dec E lt K i fun x => member (pair (zero M) x) Y) q ∧
    ¬ Des E lt K i (Dec E lt K i fun x => member (pair (zero M) x) Y) (wt fun x => member (pair (succ (succ q)) x) Y) q)) = (VV E lt K i q ∨ (Mm E K i (VV E lt K i) q ∧ ¬ ∃ S : Real M, Des E lt K i (VV E lt K i) (member · S) q))
  rw [cc, cc, h2, hV, propext (qu q)]

/-- After i rounds. -/
def Good (E : ℕ → ℕ → Prop) (lt K : ℕ → ℕ → Prop) (M : Str) [Tru M] [Th0 M] (i : ℕ) (X : Real M) : Prop :=
  (∀ j ≤ i, Dn₁ (M := M) (VV E lt K j)) ∧ Dec E lt K i (member · X) = VV (M := M) E lt K i

/-! ### From the top to level 0 -/
variable {k : ℕ} {tm : ℕ → ℕ} [Arf₁ tm] (L : Laws k E lt K tm)
include L

theorem vv_low (i : ℕ) (hi : i ≤ k) : ∀ j, ∀ x : Num M, VV E lt K i x → i ≤ j → ¬ sr₁ M (E j) x := by
  induction i with
  | zero => exact fun _ _ h => h.elim
  | succ i ih =>
    rintro j x (h | ⟨h, -⟩) hj e
    · exact ih (by omega) j x h (by omega) e
    · have dj : ∀ x : Num M, sr₁ M (E i) x → sr₁ M (E j) x → False := by
        transfer (fun x h g => by have := L.dj _ _ _ h g; omega : ∀ x : ℕ, E i x → E j x → False)
      exact dj x h.1 e

/-- **One step down.** -/
theorem down {i : ℕ} (hi : i < k) (d0 : Dn₁ (M := M) (VV E lt K i)) (d1 : Dn₁ (M := M) (VV E lt K (i + 1))) (h : WfOn lt (Mm (M := M) E K (i + 1) (VV E lt K (i + 1)))) :
    ∀ x : Num M, Mm E K i (VV E lt K i) x → Wa E lt K i (VV E lt K i) x := by
  have t1 : ∀ x : Num M, sr₁ M (E i) x → sr₁ M (E (i + 1)) (sf₁ M tm x) := by transfer L.t1 i hi
  have l1 : ∀ x y : Num M, sr₁ M (E i) x → sr₂ M K y (sf₁ M tm x) → sr₁ M (E i) y → sr₂ M lt y x ∧ below y x := by transfer L.l1 i hi
  have l2 : ∀ x y : Num M, sr₁ M (E i) x → sr₁ M (E i) y → sr₂ M lt y x → sr₂ M lt (sf₁ M tm y) (sf₁ M tm x) ∨ ∃ z, sr₂ M K z (sf₁ M tm x) ∧ sr₁ M (E i) z ∧ (y = z ∨ sr₂ M lt y z) := by transfer L.l2 i hi
  have l3 : ∀ x z : Num M, sr₁ M (E i) x → sr₂ M K z (sf₁ M tm x) → sr₁ M (E i) z ∨ sr₂ M K z x := by transfer L.l3 i hi
  have l4 : ∀ x z u : Num M, sr₁ M (E i) x → sr₂ M K z (sf₁ M tm x) → sr₁ M (E i) z → sr₂ M K u z → sr₂ M K u x := by transfer L.l4 i hi
  have tr : ∀ x y z : Num M, sr₂ M lt x y → sr₂ M lt y z → sr₂ M lt x z := by transfer L.tr
  have low := vv_low L i (by omega) i (M := M)
  obtain ⟨V, hV⟩ : ∃ V : Num M → Prop, V = VV E lt K i := ⟨_, rfl⟩
  have hV' : VV (M := M) E lt K (i + 1) = fun q => V q ∨ Wa E lt K i V q := by rw [hV]; rfl
  rw [hV'] at h
  rw [← hV] at d0 low ⊢
  obtain ⟨W, hW⟩ : ∃ W : Num M → Prop, W = Wa E lt K i V := ⟨_, rfl⟩
  have wm : ∀ x, W x → Mm E K i V x := fun x hx => (hW ▸ hx : Wa E lt K i V x).1
  have dM : Dn₁ (Mm E K i V) := by unfold Mm; dn
  have dW : Dn₁ W := by
    refine Dn.congr (show Dn₁ fun q => VV E lt K (i + 1) q ∧ sr₁ M (E i) q by generalize VV E lt K (i + 1) = V' at d1 ⊢; dn) fun d => ⟨?_, fun h => ?_⟩
    · rintro ⟨h, e⟩
      have h : V d.2 ∨ Wa E lt K i V d.2 := (Iff.of_eq (congrFun hV' d.2)).1 h
      rcases h with h | h
      · exact absurd e (low _ h le_rfl)
      · exact hW ▸ h
    · have h : W d.2 := h
      exact ⟨(Iff.of_eq (congrFun hV' d.2)).2 (.inr (hW ▸ h)), (wm _ h).1⟩
  rw [← hW] at h ⊢
  -- W is closed downwards; what has only points of W below it is in W
  have cl : ∀ x y, W x → Mm E K i V y → sr₂ M lt y x → W y := fun x y hx hy l => by
    rw [hW] at hx ⊢
    refine ⟨hy, fun ⟨S, s1, s2⟩ => hx.2 ?_⟩
    obtain ⟨S', hS'⟩ := Dn₁.set (M := M) (R := fun a => member a S ∨ a = x) (by dn)
    refine ⟨S', (hS' x).2 (.inr rfl), fun a ha => ?_⟩
    rcases (hS' a).1 ha with ha | rfl
    · obtain ⟨m, b, hb, l⟩ := s2 a ha; exact ⟨m, b, (hS' b).2 (.inl hb), l⟩
    · exact ⟨hx.1, y, (hS' y).2 (.inl s1), l⟩
  have op : ∀ x, Mm E K i V x → (∀ y, Mm E K i V y → sr₂ M lt y x → W y) → W x := fun x hx hy => by
    rw [hW]
    refine ⟨hx, fun ⟨S, s1, s2⟩ => ?_⟩
    obtain ⟨-, b, hb, l⟩ := s2 x s1
    have := hy b (s2 b hb).1 l
    rw [hW] at this
    exact this.2 ⟨S, hb, s2⟩
  -- terms over V and W
  have ov : ∀ x, Mm E K i V x → (∀ z, Mm E K i V z → below z x → sr₂ M lt z x → W z) → Mm E K (i + 1) (fun q => V q ∨ W q) (sf₁ M tm x) := fun x hx hz =>
    ⟨t1 x hx.1, fun z k => (l3 x z hx.1 k).elim (fun e => .inr (hz z ⟨e, fun u hu => hx.2 u (l4 x z u hx.1 k e hu)⟩ (l1 x z hx.1 k e).2 (l1 x z hx.1 k e).1)) fun k => .inl (hx.2 z k)⟩
  have key : ∀ x, Mm E K i V x → Mm E K (i + 1) (fun q => V q ∨ W q) (sf₁ M tm x) → W x := by
    by_contra c
    push Not at c
    obtain ⟨x₀, a0, a1, a2⟩ := c
    have dV' : Dn₁ fun q => V q ∨ W q := by dn
    have dM' : Dn₁ (Mm E K (i + 1) fun q => V q ∨ W q) := by
      generalize (fun q => V q ∨ W q) = V' at dV' ⊢; unfold Mm; dn
    obtain ⟨B, hB⟩ := Dn₁.set (M := M) (R := fun s => ∃ x, Mm E K i V x ∧ Mm E K (i + 1) (fun q => V q ∨ W q) s ∧ s = sf₁ M tm x ∧ ¬ W x) (by
      generalize (Mm E K (i + 1) fun q => V q ∨ W q) = m' at dM' ⊢; generalize Mm E K i V = m at dM ⊢; dn)
    obtain ⟨s, hs, mn⟩ := h B ⟨_, (hB _).2 ⟨x₀, a0, a1, rfl, a2⟩⟩ fun s hs => by obtain ⟨_, -, h, -⟩ := (hB s).1 hs; exact h
    obtain ⟨x, b0, b1, rfl, b2⟩ := (hB s).1 hs
    refine b2 (op x b0 ?_)
    refine strong (R := fun y => Mm E K i V y → sr₂ M lt y x → W y) (by generalize Mm E K i V = m at dM ⊢; dn) fun y ih hy l => ?_
    rcases l2 x y b0.1 hy.1 l with l' | ⟨z, z1, z2, z3⟩
    · by_contra c
      exact mn _ l' ((hB _).2 ⟨y, hy, ov y hy fun z hz hb lz => ih z hb hz (tr z y x lz l), rfl, c⟩)
    · have hz : W z := (b1.2 z z1).resolve_left fun h => low z h le_rfl z2
      rcases z3 with rfl | z3
      · exact hz
      · exact cl z y hz hy z3
  refine strong (R := fun x => Mm E K i V x → W x) (by generalize Mm E K i V = m at dM ⊢; dn) fun x ih hx => key x hx (ov x hx fun z hz hb _ => ih z hb hz)

/-- In V k there are only accessible points on level i. -/
theorem vv_lev {i : ℕ} (hi : i < k) : ∀ j, i < j → j ≤ k → ∀ x : Num M, sr₁ M (E i) x → VV E lt K j x → Wa E lt K i (VV E lt K i) x := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rintro hk x e (h | h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
      · exact ih h' (by omega) x e h
      · exact absurd e (vv_low L i (by omega) i x h le_rfl)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
      · have dj : ∀ x : Num M, sr₁ M (E i) x → sr₁ M (E j) x → False := by
          transfer (fun x h g => by have := L.dj _ _ _ h g; omega : ∀ x : ℕ, E i x → E j x → False)
        exact (dj x e h.1.1).elim
      · exact h

theorem wa_wf {i : ℕ} {V : Num M → Prop} (Q : Real M) (ne : ∃ x, member x Q) (h : ∀ x, member x Q → Wa E lt K i V x) : ∃ x, member x Q ∧ ∀ y, sr₂ M lt y x → ¬ member y Q := by
  by_contra c
  push Not at c
  obtain ⟨x, hx⟩ := ne
  exact (h x hx).2 ⟨Q, hx, fun a ha => ⟨(h a ha).1, by obtain ⟨b, l, hb⟩ := c a ha; exact ⟨b, hb, l⟩⟩⟩

/-- **The way down.** -/
theorem all_down (d : ∀ j ≤ k, Dn₁ (M := M) (VV E lt K j)) (h : WfOn lt (Mm (M := M) E K k (VV E lt K k))) : ∀ i ≤ k, WfOn lt (Mm (M := M) E K (k - i) (VV E lt K (k - i)))
  | 0, _ => h
  | i + 1, hi => by
    have ih := all_down d h i (by omega)
    obtain ⟨m, e⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
    rw [e] at ih
    rw [show k - (i + 1) = m by omega]
    exact fun Q ne hQ => wa_wf L Q ne fun x hx => down L (by omega) (d m (by omega)) (d (m + 1) (by omega)) ih x (hQ x hx)
end proof

/-- The relation on level 0. -/
def lt0 (E : ℕ → ℕ → Prop) (lt : ℕ → ℕ → Prop) (x y : ℕ) : Prop := E 0 x ∧ E 0 y ∧ lt x y

/-- **A tower with k gaps, over a top that is well-ordered whenever its points are, has type less than `pto 1`.** -/
theorem tower {E : ℕ → ℕ → Prop} {lt K : ℕ → ℕ → Prop} {k : ℕ} {tm : ℕ → ℕ} (hE : ∀ i, ComputablePred (E i)) (hl : ComputablePred fun p : ℕ × ℕ => lt p.1 p.2)
    (hK : ComputablePred fun p : ℕ × ℕ => K p.1 p.2) [Arf₁ tm] (L : Laws k E lt K tm) (irr : ∀ x, ¬ lt x x) (total : ∀ x y, E 0 x → E 0 y → lt x y ∨ x = y ∨ lt y x)
    (Top : ∀ (M : Str) [Tru M] [Th0 M] (V : Num M → Prop), Dn₁ V → (∀ i < k, WfOn lt fun x => V x ∧ sr₁ M (E i) x) → WfOn lt (Mm (M := M) E K k V))
    {θ : Ord} (hθ : HasType (fun x y : {x // E 0 x} => lt x.1 y.1) θ) : θ < pto 1 := by
  haveI a1 : ∀ i, Ari₁ (E i) := fun i => ari₁ (hE i)
  haveI a2 : Ari₂ lt := ari₂ hl
  haveI a3 : Ari₂ K := ari₂ hK
  have hl0 : ComputablePred fun p : ℕ × ℕ => lt0 E lt p.1 p.2 := by
    obtain ⟨e1, e2⟩ := hE 0; obtain ⟨l1, l2⟩ := hl
    classical
    exact ⟨inferInstance, ((Primrec.and.to_comp.comp (e2.comp Computable.fst) (Primrec.and.to_comp.comp (e2.comp Computable.snd) l2))).of_eq fun p => by simp [lt0]⟩
  haveI : Ari₂ (lt0 E lt) := ari₂ hl0
  refine saturation (j := 0) (k := k) (D := E 0) (lt := lt0 E lt) (hE 0) hl0 (fun x y h => ⟨h.1, h.2.1⟩) (fun x h => irr x h.2.2) (fun x y z h g => ⟨h.1, g.2.1, L.tr x y z h.2.2 g.2.2⟩)
    (fun x y hx hy => (total x y hx hy).imp (fun h => ⟨hx, hy, h⟩) (Or.imp_right fun h => ⟨hy, hx, h⟩)) (R := Rq E lt K) (fun i => (un_ans E lt K i).not) (Good E lt K)
    ?_ ?_ ?_ (θ := θ) ?_
  · intro M _ _ X
    refine ⟨fun j hj => ?_, rfl⟩
    obtain rfl : j = 0 := by omega
    exact Dn.const _ _
  · intro M _ _ i X Y h q
    have e := round i q h.2
    refine ⟨fun j hj => ?_, e⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with h' | rfl
    · exact h.1 j (by omega)
    · rw [← e]; exact dec_dn (Q := (member · Y)) (by dn) _
  · intro M _ _ X h Q ne
    have T := Top M (VV E lt K k) (h.1 k le_rfl) fun i hi Q ne hQ => wa_wf L Q ne fun x hx => vv_lev L hi k hi le_rfl x (hQ x hx).2 (hQ x hx).1
    have W := all_down L h.1 T k le_rfl
    rw [Nat.sub_self] at W
    have t0 : ∀ x y : Num M, sr₂ M (lt0 E lt) y x → sr₁ M (E 0) y ∧ sr₁ M (E 0) x ∧ sr₂ M lt y x := by
      transfer (fun x y h => h : ∀ x y, lt0 E lt y x → E 0 y ∧ E 0 x ∧ lt y x)
    have z : ∀ x u : Num M, sr₁ M (E 0) x → ¬ sr₂ M K u x := by transfer L.z
    by_cases c : ∃ x, member x Q ∧ sr₁ M (E 0) x
    · obtain ⟨Q', hQ'⟩ := Dn₁.set (M := M) (R := fun x => member x Q ∧ sr₁ M (E 0) x) (by dn)
      obtain ⟨x, hx, m⟩ := W Q' (c.imp fun x => (hQ' x).2) fun x hx => ⟨((hQ' x).1 hx).2, fun u hu => (z x u ((hQ' x).1 hx).2 hu).elim⟩
      exact ⟨x, ((hQ' x).1 hx).1, fun y l hy => m y (t0 x y l).2.2 ((hQ' y).2 ⟨hy, (t0 x y l).1⟩)⟩
    · obtain ⟨x, hx⟩ := ne
      exact ⟨x, hx, fun y l _ => c ⟨x, hx, (t0 x y l).2.1⟩⟩
  · have e : (fun x y : {x // E 0 x} => lt0 E lt x.1 y.1) = fun x y => lt x.1 y.1 := by
      funext x y; exact propext ⟨fun h => h.2.2, fun h => ⟨x.2, y.2, h⟩⟩
    rw [e]; exact hθ

/-! ### The laws are not empty: a small tower with one gap

Level 0: the even numbers, level 1: the odd ones, in the usual order; `tm x = x + 1`; in the term x + 1 the point x - 2 occurs. This only shows that the hypotheses can be met. -/
theorem small_laws : Laws 1 (fun i x => x % 2 = i) (· < ·) (fun u x => x % 2 = 1 ∧ u + 3 = x) (· + 1) where
  dj := by intros; omega
  tr := by intros; omega
  z := by intros; omega
  t1 := by intros; omega
  l1 := by intros; omega
  l2 := by intros; omega
  l3 := by intros; omega
  l4 := by intros; omega
theorem small_top (M : Str) [Tru M] [Th0 M] (V : Num M → Prop) : WfOn (fun x y : ℕ => x < y) (Mm (M := M) (fun i x => x % 2 = i) (fun u x => x % 2 = 1 ∧ u + 3 = x) 1 V) := by
  intro Q ne _
  haveI : Ari₂ fun x y : ℕ => x < y := ari₂ (by obtain ⟨d, h⟩ := Primrec.nat_lt; exact ⟨d, h.to_comp⟩)
  have e : ∀ x y : Num M, sr₂ M (fun x y : ℕ => x < y) y x → below y x := by transfer (fun x y h => h : ∀ x y : ℕ, y < x → y < x)
  obtain ⟨x, hx, m⟩ := Dn₁.least (R := (member · Q)) (by dn) ne
  exact ⟨x, hx, fun y h => m y (e x y h)⟩

#print axioms small_top
#print axioms down
#print axioms tower
end QiOutside.Witness
