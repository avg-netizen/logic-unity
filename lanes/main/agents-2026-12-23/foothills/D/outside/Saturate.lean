import WitnessSide
import ClosedM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**A count by saturation, for each n = j + 1.** M is a model of ACA₀ with true arithmetic, a *state* is a set of M. R is a uniformly definable (arithmetical) relation of a set and a number.

* `F j R X q`: a Σ¹ⱼ question on the state X with the number q, with j alternating set quantifiers over larger and larger sets: `F (j+1) R X q` says "there is W with column 0 = X (an *answer*),
  such that not `F j R W q`".
* `Sq M j R X Y`: Y is a saturation of X. Its columns are states, the first one is X; the next column is an answer to question m about column m if there is one, else column m again.
* `sat_step`: if A is coded in A', and A, U agree on Σ¹ⱼ₊₁, then each X in A has a saturation in the sense of U that is a set of A'.
* `saturation`: **k rounds of saturation give a count by `theory (j+1)`**. If each start is good, the saturation of a good state is good, and a good state after k rounds shows that a computable linear
  order has the minimum property, all this in each model of ACA₀, then the order has type less than `pto (j+1)`. -/
namespace QiOutside.Witness

open QiOutside Ordinal
open LogicUnity.OrderThree (Ord)
open LogicUnity.Strength (HasType)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds (theory pto)
open BMSBounds.RealSubmodel (Family model liftEnv)
open BMSBounds.ColumnDescent (Bits bits part owns)
open BMSBounds.RelativeChains (Code Next field)
open QiOutside.Chains (Cls)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### 1. Questions -/
def F (R : ∀ P : Pt, Num P.M → Prop) (M : Str) [Tru M] [Th0 M] : ℕ → Real M → Num M → Prop
  | 0, X, q => R ⟨M, ‹_›, ‹_›, X⟩ q
  | j + 1, X, q => ∃ W : Real M, C0 W X ∧ ¬ F R M j W q

def fF (p : Fm 1) : ℕ → {B G : SortContext sig} → ST B G → NT B G → Formula sig B G
  | 0, _, _, X, q => p.write (some X) fun _ => q
  | j + 1, _, _, X, q => .existsE S (.conj (c0F (.bvar .here) (X.weakenBound S)) (.neg (fF p j (.bvar .here) (q.weakenBound S))))

theorem fF_cls (p : Fm 1) : ∀ (j : ℕ) {B G : SortContext sig} (X : ST B G) (q : NT B G), Cls false j (fF p (j + 1) X q)
  | 0, _, _, X, q => .ex (.conj (.arith (c0F_ar _ _)) (.neg (.arith (write_ar _ _ _))))
  | j + 1, _, _, X, q => .ex (.conj (.arith (c0F_ar _ _)) (.neg (.up (fF_cls p j _ _))))

theorem fF_read {M : Str} [T : Tru M] [H : Th0 M] {p : Fm 1} {R : ∀ P : Pt, Num P.M → Prop} (hp : ∀ d : Ux.nil.more.D, p.holds (member · d.1.Z) (Ux.nil.more.v d) ↔ R d.1 d.2) :
    ∀ (j : ℕ) {B G : SortContext sig} (X : ST B G) (q : NT B G) (η : Env M B G), (fF p j X q).satisfies η ↔ F R M j (X.eval η) (q.eval η)
  | 0, _, _, X, q, η => (Fm.read _ _ _ _).trans ((Iff.of_eq (by congr 1; funext i; fin_cases i; rfl)).trans (hp ⟨⟨M, T, H, X.eval η⟩, q.eval η⟩))
  | j + 1, _, _, X, q, η => by
    refine exists_congr fun W => and_congr ((c0F_read _ _ _).trans ?_) (not_congr ((fF_read hp j _ _ _).trans ?_))
    · rw [Term.eval_weakenBound]; exact Iff.rfl
    · rw [Term.eval_weakenBound]; exact Iff.rfl

section agree
variable {M : Str} {A U : Family M} [Tru (model A)] [Th0 (model A)] [Tru (model U)] [Th0 (model U)]
theorem f_same {h : ℕ} (s : Chains.Same h A U) {R : ∀ P : Pt, Num P.M → Prop} (r : Un₁ R) (j : ℕ) (hj : j ≤ h) (X : Real (model A)) (X' : Real (model U)) (e : X.1 = X'.1) (q : Num M) :
    F R (model A) j X q ↔ F R (model U) j X' q := by
  cases j with
  | zero => exact un_abs r X X' e q
  | succ j =>
    obtain ⟨p, hp⟩ := r
    refine (fF_read hp (j + 1) (.fvar .here) (.fvar (.there .here)) (sgE X q)).symm.trans (Iff.trans (s _ (.base (u := false) (j := j) (by omega) (fF_cls p j _ _)) _ (sgE X' q) ?_) (fF_read hp (j + 1) _ _ _))
    apply Env.ext
    · intro _ i; cases i
    · intro _ i
      match i with
      | .here => exact e
      | .there .here => rfl
end agree

/-! ### 2. Saturations -/
/-- Y is a saturation of X. -/
def Sq (M : Str) [Tru M] [Th0 M] (j : ℕ) (R : ∀ P : Pt, Num P.M → Prop) (X Y : Real M) : Prop :=
  ∃ c : Num M → Real M, (∀ m x, member x (c m) ↔ member (pair m x) Y) ∧ c (zero M) = X ∧
    ∀ m, (C0 (c (succ m)) (c m) ∧ ¬ F R M j (c (succ m)) m) ∨ (¬ F R M (j + 1) (c m) m ∧ c (succ m) = c m)

section step
variable {M : Str} {A A' U : Family M} [TA : Tru (model A)] [HA : Th0 (model A)] [TA' : Tru (model A')] [HA' : Th0 (model A')] [TU : Tru (model U)] [HU : Th0 (model U)] (K : Cod A A')

/-- What is true in A about the set with the number l. -/
def Fc (R : ∀ P : Pt, Num P.M → Prop) (j : ℕ) (l q : Num (model A')) : Prop := F R (model A) j (K.C l) q
/-- It is arithmetical in the code of A. -/
theorem f_sat {R : ∀ P : Pt, Num P.M → Prop} (r : Un₁ R) : ∀ j, Dn₂ (M := model A') (Fc K R j)
  | 0 => K.sat r
  | j + 1 => by
    have ih := f_sat r j
    have a := K.dn_J1 false
    refine Dn.congr (show Dn₂ (M := model A') fun l q => ∃ w, K.J1 false w l ∧ ¬ Fc K R j w q by dn) fun d => ⟨?_, ?_⟩
    · rintro ⟨w, h1, h2⟩; exact ⟨K.C w, c0_pj.2 h1, h2⟩
    · rintro ⟨W, h1, h2⟩
      obtain ⟨w, hw⟩ := K.sur W
      obtain rfl : K.C w = W := Th0.ext _ _ hw
      exact ⟨w, c0_pj.1 h1, h2⟩

include K in
/-- **One round.** -/
theorem sat_step (s1 : ∀ X, A.belongs X → A'.belongs X) (s2 : ∀ X, A'.belongs X → U.belongs X) {j : ℕ} (sm : Chains.Same (j + 1) A U) {R : ∀ P : Pt, Num P.M → Prop} (r : Un₁ R) (X : Real (model A)) :
    ∃ Y : Real (model A'), Sq (model U) j R ⟨X.1, s2 _ (s1 _ X.2)⟩ ⟨Y.1, s2 _ Y.2⟩ := by
  have a := K.dn_J1 false
  have f0 := f_sat K r j; have f1 := f_sat K r (j + 1)
  let St : Num (model A') → Num (model A') → Num (model A') → Prop := fun m l l' =>
    (K.J1 false l' l ∧ ¬ Fc K R j l' m) ∨ (¬ Fc K R (j + 1) l m ∧ l' = l)
  have dS : Dn₃ (M := model A') St := by
    show Dn₃ (M := model A') fun m l l' => (K.J1 false l' l ∧ ¬ Fc K R j l' m) ∨ (¬ Fc K R (j + 1) l m ∧ l' = l)
    dn
  have ex : ∀ m l, ∃ l', St m l l' := fun m l => by
    by_cases h : F R (model A) (j + 1) (K.C l) m
    · obtain ⟨W, h1, h2⟩ := h
      obtain ⟨w, hw⟩ := K.sur W
      obtain rfl : K.C w = W := Th0.ext _ _ hw
      exact ⟨w, .inl ⟨c0_pj.1 h1, h2⟩⟩
    · exact ⟨l, .inr ⟨h, rfl⟩⟩
  obtain ⟨f, df, hf⟩ := skol dS
  obtain ⟨x₀, h0⟩ := K.sur X
  obtain rfl : K.C x₀ = X := Th0.ext _ _ h0
  obtain ⟨s, ds, s0, s1'⟩ := rec_ex df x₀
  have dp := K.dt_pair
  obtain ⟨Y, hY⟩ := Dn₁.set (M := model A') (R := fun z => ∃ m x, z = pair m x ∧ member (pair (s m) x) K.NA) (by dn)
  have inj : ∀ {a b c d : Num (model A')}, pair a b = pair c d → a = c ∧ b = d := fun {a b c d} h => BMSBounds.FragmentPairing.injective (HA'.out) h
  refine ⟨Y, fun m => ⟨(K.C (s m)).1, s2 _ (s1 _ (K.C (s m)).2)⟩, fun m x => ?_, ?_, fun m => ?_⟩
  · refine (K.hC (s m) x).trans ⟨fun h => (hY _).2 ⟨m, x, rfl, h⟩, fun h => ?_⟩
    obtain ⟨m', x', e, h⟩ := (hY (pair (M := model A') m x)).1 h
    obtain ⟨rfl, rfl⟩ := inj e
    exact h
  · exact Subtype.ext (by show (K.C (s (zero (model A')))).1 = _; rw [s0])
  · have h := hf m (s m) (ex m (s m))
    rw [← s1' m] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨fun x => (c0_pj.2 h1) x, fun h => h2 ((f_same sm r j (by omega) _ _ rfl m).2 h)⟩
    · refine .inr ⟨fun h => h1 ((f_same sm r (j + 1) le_rfl _ _ rfl m).2 h), Subtype.ext ?_⟩
      show (K.C (s (succ (M := model A') m))).1 = (K.C (s m)).1
      rw [h2]
end step

/-! ### 3. The count -/
/-- **k rounds need k + 2 models.** -/
theorem rounds {M : Str} [Tru M] [Th0 M] {j k : ℕ} (f : Fin (k + 2) → Code M) (nx : Next f) (sm : ∀ i i', i < i' → Chains.Same (j + 1) (f i).sets (f i').sets)
    {R : ℕ → ∀ P : Pt, Num P.M → Prop} (r : ∀ i, Un₁ (R i)) {Good : ℕ → Real (model (f (Fin.last (k + 1))).sets) → Prop} (X₀ : Real (model (f ⟨0, by omega⟩).sets))
    (h0 : ∀ X : Real (model (f (Fin.last (k + 1))).sets), X.1 = X₀.1 → Good 0 X) (h1 : ∀ i < k, ∀ X Y, Good i X → Sq _ j (R i) X Y → Good (i + 1) Y) : ∃ X, Good k X := by
  have key : ∀ i, ∀ h : i ≤ k, ∃ X : Real (model (f ⟨i, by omega⟩).sets), ∀ X' : Real (model (f (Fin.last (k + 1))).sets), X'.1 = X.1 → Good i X' := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨X₀, h0⟩
    | succ i ih =>
      intro hi
      obtain ⟨X, hX⟩ := ih (by omega)
      have h' : i + 1 < k + 2 := by omega
      have m : owns (bits (f ⟨i + 1, h'⟩).name) (bits (f ⟨i, by omega⟩).name) := nx ⟨i, by omega⟩ h'
      have s2 : ∀ X, (f ⟨i + 1, h'⟩).sets.belongs X → (f (Fin.last (k + 1))).sets.belongs X :=
        sub_of (BMSBounds.RelativeChains.Code.transitive nx _ _ (show (⟨i + 1, h'⟩ : Fin (k + 2)) < Fin.last (k + 1) from by show i + 1 < k + 1; omega))
      obtain ⟨Y, hY⟩ := sat_step (codOf m) (sub_of m) s2 (sm ⟨i, by omega⟩ (Fin.last (k + 1)) (by show i < k + 1; omega)) (r i) X
      refine ⟨Y, fun Y' e => ?_⟩
      obtain rfl : Y' = ⟨Y.1, s2 _ Y.2⟩ := Subtype.ext e
      exact h1 i (by omega) _ _ (hX _ rfl) hY
  obtain ⟨X, hX⟩ := key k le_rfl
  have s : ∀ X, (f ⟨k, by omega⟩).sets.belongs X → (f (Fin.last (k + 1))).sets.belongs X := sub_of (nx ⟨k, by omega⟩ (by simp))
  exact ⟨⟨X.1, s _ X.2⟩, hX _ rfl⟩

/-- **The count.** -/
theorem saturation {j k : ℕ} {D : ℕ → Prop} {lt : ℕ → ℕ → Prop} (hD : ComputablePred D) (hlt : ComputablePred fun p : ℕ × ℕ => lt p.1 p.2)
    (sub : ∀ x y, lt x y → D x ∧ D y) (irr : ∀ x, ¬ lt x x) (trans : ∀ x y z, lt x y → lt y z → lt x z) (total : ∀ x y, D x → D y → lt x y ∨ x = y ∨ lt y x)
    {R : ℕ → ∀ P : Pt, Num P.M → Prop} (r : ∀ i, Un₁ (R i)) (Good : ∀ (M : Str) [Tru M] [Th0 M], ℕ → Real M → Prop)
    (h0 : ∀ (M : Str) [Tru M] [Th0 M] X, Good M 0 X) (h1 : ∀ (M : Str) [Tru M] [Th0 M] i X Y, Good M i X → Sq M j (R i) X Y → Good M (i + 1) Y)
    (h2 : ∀ (M : Str) [Tru M] [Th0 M] X, Good M k X → MinsR M (sr₂ M lt)) {θ : Ord} (hθ : HasType (fun x y : {x // D x} => lt x.1 y.1) θ) : θ < pto (j + 1) := by
  haveI aO : Ari₂ lt := ari₂ hlt
  obtain ⟨p, hp⟩ := aO.out
  obtain ⟨φ, g1, g2⟩ := Df.formula (Φ := fun M P w => p.holds (M := M) P w) ⟨_, fun _ _ _ => Iff.rfl⟩
  have rd : ∀ (M : Str) [Tru M] (x y : Num M), Rel M φ x y ↔ sr₂ M lt x y := fun M T x y => (g2 M x y).trans (sr_iff (M := M) hp ![x, y])
  have rN : ∀ x y : ℕ, Rel fullModel φ x y ↔ lt x y := fun x y => (g2 fullModel x y).trans (hp _)
  obtain ⟨g, a, b, h⟩ := guard_of_true (n := j + 1) (s := sentence φ) fun M hM hT =>
    BMSBounds.RealSubmodel.minimum_of_local_domains φ g1 fun P => by
      haveI : Th0 M := Th0.of hM
      obtain ⟨f, c1, c2, c3⟩ := Chains.chains (n := j + 1) (by omega) hM P k
      have inn : ∀ i, (f i).sets.belongs P := fun i => by
        have q := BMSBounds.RelativeChains.Code.contains c2 c1 i
        rw [← (f i).coded] at q
        obtain ⟨R, r1, r2⟩ := q
        exact Th0.ext _ _ (fun x => Iff.of_eq (congrFun r2 x)) ▸ r1
      obtain ⟨X, hX⟩ := rounds f c2 c3 r (Good := Good (model (f (Fin.last (k + 1))).sets)) ⟨P, inn _⟩ (fun X _ => h0 _ X) (fun i _ X Y => h1 _ i X Y)
      refine ⟨(f (Fin.last (k + 1))).sets, inn _, (mins_read φ _).2 fun Q e => ?_⟩
      obtain ⟨x, hx, m⟩ := h2 _ X hX Q e
      exact ⟨x, hx, fun y hy => m y ((rd _ y x).1 hy)⟩
  exact order_lt_pto (A := D) (lt := lt) hD hlt sub irr trans total (φ := BMSBounds.guardFormula g φ) ⟨BMSBounds.arithmetic_subst _ _ a, g1⟩
    (fun x y => (BMSBounds.guard_read (M := fullModel) g φ x y).trans ((and_iff_right b).trans (rN x y))) (BMSBounds.guardedProof g φ h) hθ

#print axioms sat_step
#print axioms rounds
#print axioms saturation
end QiOutside.Witness
