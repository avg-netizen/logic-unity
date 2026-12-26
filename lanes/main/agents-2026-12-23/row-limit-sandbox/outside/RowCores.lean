import Forest
import TheoremOne
import LogicUnity.CrossRepo.RoadStrengthPlainProof
import LogicUnity.CrossRepo.RoadCoreTwoPlainProof

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14 (see
`zfc-total-f/outside/OutsideBridge.lean` and `zfc-theorem-one/outside/OrdinalZ2.lean`).

**The ordinals of the fragments Π¹ₙ-CA₀ and the cores of the patterns of resemblance, for each n by itself.** `BMSBounds.pto n` and
`BMSBounds.theory n` are defined in the outside project proof-theoretic-ordinal-results (folder bms-bounds, module `Fragment`): `theory n` has the
basic axioms, induction for sets, and comprehension for the prenex formulas with at most n blocks of set quantifiers, the first one universal, with
parameters; `pto n` is the supremum of the order types of the arithmetical, decidable linear orders on ℕ whose minimum principle has a derivation
from `theory n`. The theorem of that project is `pto_eq_rowLimit`: `pto n` is the order type of the generated matrices with at most n + 1 rows. Here:

* `pto_matrices`: `pto n` is the order type of `Strength.MatLt (n + 1)`, the standard matrices of our library;
* `pto_le_core`: for n ≥ 1, `pto n` is at most the order type of the core of Rₙ⁺; `pto_le_value`: at most κ_{n+1}, in the pure case;
* `pto_two_le_sup`: `pto 2` is at most the supremum of the order types of the orders C_k^∞ (Carlson's rules, `CoreTwo`);
* `not_derivable`: `theory 2` does not derive that the orders C_k^∞, all k together and coded by numbers, are well-founded;
* `order_lt_pto`: a computable linear order on a computable set of numbers that `theory n` proves well-founded has type less than `pto n`. -/
namespace QiOutside

open LogicUnity LogicUnity.CrossRepo LogicUnity.CrossRepo.PatMat LogicUnity.CrossRepo.BoundedForm Ordinal
open LogicUnity.OrderThree (Ord Core)
open LogicUnity.Strength (HasType MatLt hasType_unique hasType_type)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open YesMetaZFC.BMS.StabilityFrame (GeneratedArray GeneratedStrictDescent)
open BMSBounds (pto rowLimit theory FragmentPresentation ArithMatrix)

/-! ### 1. The matrices with at most h rows -/

theorem toHun_seed (h : ℕ) : toHun (Item1Reduction.Oracle.seedMatrix h) = hseed h :=
  Subtype.ext ((toHun_same _).unique (same_seed h))

theorem height_iff (h : ℕ) (a : GeneratedArray) : YesMetaZFC.BMS.HeightDescent.height_l a.val ≤ h ↔ (toHun a).1.1 ≤ h := by
  rw [BMSBounds.rows_iff_below_seed, hun_le_iff (toHun a).2, ← generated_iso.map_rel_iff]
  show HunAll (toHun a) (toHun _) ↔ _
  rw [toHun_seed]; rfl

noncomputable def rowsIso (h : ℕ) : BMSBounds.RowLT h ≃r HunLt h where
  toFun a := ⟨(toHun a.1).1, (toHun a.1).2, (height_iff h a.1).1 a.2⟩
  invFun X := ⟨generated_iso.symm ⟨X.1, X.2.1⟩, (height_iff h _).2 (by
    show (generated_iso (generated_iso.symm ⟨X.1, X.2.1⟩)).1.1 ≤ h
    rw [generated_iso.apply_symm_apply]; exact X.2.2)⟩
  left_inv a := Subtype.ext (generated_iso.symm_apply_apply a.1)
  right_inv X := Subtype.ext (show (toHun (generated_iso.symm ⟨X.1, X.2.1⟩)).1 = X.1 from
    congrArg Subtype.val (generated_iso.apply_symm_apply ⟨X.1, X.2.1⟩))
  map_rel_iff' := generated_iso.map_rel_iff

/-- **The matrices with at most h rows, there and here.** -/
theorem rowLimit_std (h : ℕ) : rowLimit h = type (StdLt h) := by
  haveI : IsWellOrder _ (BMSBounds.RowLT h) := ((rowsIso h).trans (stdHun h).symm).toRelEmbedding.isWellOrder
  exact RelIso.ordinalType_congr ((rowsIso h).trans (stdHun h).symm)

/-- **The ordinal of Π¹ₙ-CA₀ is the order type of the standard matrices with at most n + 1 rows.** -/
theorem pto_std (n : ℕ) : pto n = type (StdLt (n + 1)) := (BMSBounds.pto_eq_rowLimit n).trans (rowLimit_std _)

theorem pto_matrices (n : ℕ) : HasType (MatLt (n + 1)) (pto n) := pto_std n ▸ Strength.mat_type (n + 1)

/-! ### 2. The cores -/

/-- **|Π¹ₙ-CA₀| and the core of Rₙ⁺**, n ≥ 1. -/
theorem pto_le_core {n : ℕ} (h : 1 ≤ n) : ∃ κ, HasType (fun x y : Core n true => x < y) κ ∧ pto n ≤ κ := by
  obtain ⟨σ, κ, hσ, hκ, l⟩ := Strength.bound n h
  exact ⟨κ, hκ, hasType_unique (pto_matrices n) hσ ▸ l⟩

/-- **|Π¹ₙ-CA₀| and the pure patterns of order n + 1.** -/
theorem pto_le_value (n : ℕ) : pto n ≤ Proofs.N61.canonicalAnswer (n + 1) := pto_std n ▸ type_std_le (n + 1)

/-- **|Π¹₂-CA₀| is at most the supremum of the order types of the orders C_k^∞**, for any generations. -/
theorem pto_two_le_sup {s : ℕ → ℕ → CoreTwo.Stage} {θ : ℕ → Ord} (hs : ∀ k, CoreTwo.Generation k (s k))
    (hθ : ∀ k, HasType (CoreTwo.Lt (s k)) (θ k)) : pto 2 ≤ ⨆ k, θ k := by
  obtain ⟨κ, h1, h2⟩ := pto_le_core (n := 2) (by decide)
  exact h2.trans ((CoreTwo.typeIsSup s θ κ hs hθ h1).2 fun _ ⟨k, e⟩ => e ▸ Ordinal.le_iSup θ k)

/-! ### 3. Arithmetical comprehension in the models of the fragments -/

variable {M : Str} {n m : ℕ}

theorem Fm.arithMatrix (p : Fm n) : ∀ {B F : SortContext sig} (X : Option (ST B F)) (e : Fin n → NT B F), ArithMatrix (p.write X e) := by
  induction p with
  | eq a b => intro _ _ _ _; exact rfl
  | mem a => intro _ _ X _; cases X <;> exact trivial
  | neg p ih => intro _ _ X e; exact ih X e
  | conj p q ih jh => intro _ _ X e; exact ⟨ih X e, jh X e⟩
  | all p ih => intro _ _ X e; exact ⟨rfl, ih _ _⟩

theorem Df.setN {Φ : URel 4} (h : Df Φ) (hM : Theory.Models M (theory m)) (P : Real M) (a b c : Num M) :
    ∃ Q : Real M, ∀ x, member x Q ↔ Φ M (member · P) ![x, a, b, c] := by
  obtain ⟨p, h⟩ := h
  let φ : OpenFormula sig (N :: [N, N, N, S]) := p.write (some (.fvar (.there (.there (.there (.there .here))))))
    ![.fvar .here, .fvar (.there .here), .fvar (.there (.there .here)), .fvar (.there (.there (.there .here)))]
  obtain ⟨Q, hQ⟩ := Z2BM4.DiagramColumns.comprehension_read φ (hM _ (.comprehension φ (.matrix (p.arithMatrix _ _))))
    ((((Env.empty (M := M)).pushFree (sort := S) P).pushFree (sort := N) c).pushFree (sort := N) b |>.pushFree (sort := N) a)
  refine ⟨Q, fun x => (hQ x).trans ?_⟩
  rw [p.read, ← h]
  refine Iff.of_eq ?_
  congr 1; funext i; fin_cases i <;> rfl

/-! ### 4. Formulas for computable relations -/

theorem comp_and {α : Type*} [Primcodable α] {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∧ q a := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.1 hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hq
  exact ComputablePred.computable_iff.2 ⟨fun a => f a && g a, Primrec.and.to_comp.comp hf hg, funext fun a => by simp⟩

theorem comp_or {α : Type*} [Primcodable α] {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∨ q a :=
  (comp_and hp.not hq.not).not.of_eq fun a => by tauto

theorem comp_comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred fun a => p (f a) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hp
  exact ComputablePred.computable_iff.2 ⟨fun a => g (f a), hg.comp hf, rfl⟩

/-- A computable relation between numbers has an arithmetical formula. -/
theorem form_of_comp {G : ℕ → ℕ → Prop} (h : ComputablePred fun p : ℕ × ℕ => G p.1 p.2) :
    ∃ χ : FormulaR, Arithmetic χ ∧ ∀ z w : ℕ, Rel fullModel χ z w ↔ G z w := by
  obtain ⟨f, hf, e⟩ := ComputablePred.computable_iff.1 h
  have e : ∀ z w, G z w ↔ f (z, w) = true := fun z w => iff_of_eq (congrFun e (z, w))
  let g : ℕ → Option ℕ := fun x => bif f x.unpair then some 0 else none
  have hg : Computable g := Computable.cond (hf.comp Computable.unpair) (.const _) (.const _)
  have g1 : Nat.Partrec fun x => (g x : Part ℕ) := Partrec.nat_iff.1 hg.ofOption
  have s : Sg (n := 2) fun v => G (v 0) (v 1) := by
    refine (((sg_pair (n := 4) (.var 2) (.var 3) (.var 0)).and ((sg_of_partrec g1).at 0 1)).ex.ex).of_iff fun v => ?_
    change _ ↔ ∃ y x, Nat.pair (v 0) (v 1) = x ∧ y ∈ (g x : Part ℕ)
    rw [e]
    constructor
    · intro h
      refine ⟨0, _, rfl, Part.mem_ofOption.2 ?_⟩
      simp [g, h]
    · rintro ⟨y, _, rfl, h⟩
      have := Part.mem_ofOption.1 h
      by_contra c
      simp only [g, Nat.unpair_pair, Bool.eq_false_iff.2 c, cond_false] at this
      cases this
  obtain ⟨p, hp⟩ := fm_of_sg s
  obtain ⟨φ, h1, h2⟩ := Df.formula (Φ := fun M P v => p.holds (M := M) P v) ⟨p, fun _ _ _ => Iff.rfl⟩
  exact ⟨φ, h1, fun z w => (h2 fullModel z w).trans (hp _ _)⟩

/-! ### 5. The sum of a family of orders, with all other numbers on top -/

/-- The pairing of the outside formulas; not every number is a pair. -/
def pr (k x : ℕ) : ℕ := (k + x) * (k + x) + k

def dk (z : ℕ) : ℕ := z - z.sqrt * z.sqrt
def dx (z : ℕ) : ℕ := z.sqrt - dk z

theorem sqrt_pr (k x : ℕ) : (pr k x).sqrt = k + x := by
  refine (Nat.eq_sqrt.2 ⟨Nat.le_add_right _ _, ?_⟩).symm
  show (k + x) * (k + x) + k < (k + x + 1) * (k + x + 1)
  nlinarith

theorem dk_pr (k x : ℕ) : dk (pr k x) = k := by unfold dk; rw [sqrt_pr]; unfold pr; omega
theorem dx_pr (k x : ℕ) : dx (pr k x) = x := by unfold dx; rw [sqrt_pr, dk_pr]; omega

/-- The family R(k, ·, ·) as one relation on the pairs, without the diagonal. -/
def Fam (R : ℕ → ℕ → ℕ → Prop) (z w : ℕ) : Prop := ∃ k x y, z = pr k x ∧ w = pr k y ∧ R k x y ∧ x ≠ y

/-- The pairs (k, x) with x in the field of R(k, ·, ·). -/
def FF (R : ℕ → ℕ → ℕ → Prop) (z : ℕ) : Prop := pr (dk z) (dx z) = z ∧ R (dk z) (dx z) (dx z)

/-- R(k, x, y) is, for each k, a linear order (≤) on its field. -/
structure Lin (R : ℕ → ℕ → ℕ → Prop) : Prop where
  fld : ∀ k x y, R k x y → R k x x ∧ R k y y
  anti : ∀ k x y, R k x y → R k y x → x = y
  trans : ∀ k x y z, R k x y → R k y z → R k x z
  total : ∀ k x y, R k x x → R k y y → R k x y ∨ R k y x

/-- The sum over k, and above it the numbers outside in their order. -/
def Pad (R : ℕ → ℕ → ℕ → Prop) (z w : ℕ) : Prop :=
  (FF R z ∧ ¬ FF R w) ∨ (FF R z ∧ FF R w ∧ (dk z < dk w ∨ Fam R z w)) ∨ (¬ FF R z ∧ ¬ FF R w ∧ z < w)

variable {R : ℕ → ℕ → ℕ → Prop}

theorem fam_iff {z w : ℕ} (hz : FF R z) (hw : FF R w) : Fam R z w ↔ dk z = dk w ∧ R (dk z) (dx z) (dx w) ∧ dx z ≠ dx w := by
  constructor
  · rintro ⟨k, x, y, rfl, rfl, h, ne⟩
    simp only [dk_pr, dx_pr]; exact ⟨trivial, h, ne⟩
  · rintro ⟨e, h, ne⟩
    exact ⟨dk z, dx z, dx w, hz.1.symm, by rw [e]; exact hw.1.symm, h, ne⟩

theorem Lin.pad_trans (L : Lin R) {x y z : ℕ} (h : Pad R x y) (g : Pad R y z) : Pad R x z := by
  rcases h with ⟨a, b⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩ <;> rcases g with ⟨c, d⟩ | ⟨c, d, g⟩ | ⟨c, d, g⟩
  · exact absurd c b
  · exact absurd c b
  · exact .inl ⟨a, d⟩
  · exact .inl ⟨a, d⟩
  · refine .inr (.inl ⟨a, d, ?_⟩)
    rw [fam_iff a b] at h; rw [fam_iff c d] at g; rw [fam_iff a d]
    rcases h with h | ⟨e, h, ne⟩ <;> rcases g with g | ⟨e', g, ne'⟩
    · exact .inl (h.trans g)
    · exact .inl (e' ▸ h)
    · exact .inl (e ▸ g)
    · rw [← e] at g
      exact .inr ⟨e.trans e', L.trans _ _ _ _ h g, fun q => ne (L.anti _ _ _ h (q ▸ g))⟩
  · exact absurd b c
  · exact absurd c b
  · exact absurd c b
  · exact .inr (.inr ⟨a, d, h.trans g⟩)

theorem Lin.pad_total (L : Lin R) (x y : ℕ) : x = y ∨ Pad R x y ∨ Pad R y x := by
  by_cases a : FF R x <;> by_cases b : FF R y
  · rcases lt_trichotomy (dk x) (dk y) with h | e | h
    · exact .inr (.inl (.inr (.inl ⟨a, b, .inl h⟩)))
    · by_cases q : dx x = dx y
      · exact .inl (by rw [← a.1, ← b.1, e, q])
      · rcases L.total (dk x) (dx x) (dx y) a.2 (e ▸ b.2) with h | h
        · exact .inr (.inl (.inr (.inl ⟨a, b, .inr ((fam_iff a b).2 ⟨e, h, q⟩)⟩)))
        · exact .inr (.inr (.inr (.inl ⟨b, a, .inr ((fam_iff b a).2 ⟨e.symm, e ▸ h, Ne.symm q⟩)⟩)))
    · exact .inr (.inr (.inr (.inl ⟨b, a, .inl h⟩)))
  · exact .inr (.inl (.inl ⟨a, b⟩))
  · exact .inr (.inr (.inl ⟨b, a⟩))
  · rcases lt_trichotomy x y with h | h | h
    · exact .inr (.inl (.inr (.inr ⟨a, b, h⟩)))
    · exact .inl h
    · exact .inr (.inr (.inr (.inr ⟨b, a, h⟩)))

theorem dk_prim : Primrec dk := Primrec.nat_sub.comp .id (Primrec.nat_mul.comp Primrec.nat_sqrt Primrec.nat_sqrt)
theorem dx_prim : Primrec dx := Primrec.nat_sub.comp Primrec.nat_sqrt dk_prim
theorem pr_prim : Primrec₂ pr :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp .fst .snd) (Primrec.nat_add.comp .fst .snd)) .fst

theorem ff_comp (hR : ComputablePred fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) : ComputablePred (FF R) :=
  comp_and (PrimrecPred.computablePred (Primrec.eq.comp (pr_prim.comp dk_prim dx_prim) .id))
    (comp_comp hR (f := fun z => (dk z, dx z, dx z)) (dk_prim.pair (dx_prim.pair dx_prim)).to_comp)

theorem fam_comp (L : Lin R) (hR : ComputablePred fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) : ComputablePred fun p : ℕ × ℕ => Fam R p.1 p.2 := by
  have k1 := dk_prim.comp (Primrec.fst (α := ℕ) (β := ℕ)); have k2 := dk_prim.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have x1 := dx_prim.comp (Primrec.fst (α := ℕ) (β := ℕ)); have x2 := dx_prim.comp (Primrec.snd (α := ℕ) (β := ℕ))
  refine (comp_and (comp_comp (ff_comp hR) Computable.fst) (comp_and (comp_comp (ff_comp hR) Computable.snd)
    (comp_and (PrimrecPred.computablePred (Primrec.eq.comp k1 k2)) (comp_and
      (comp_comp hR (f := fun p : ℕ × ℕ => (dk p.1, dx p.1, dx p.2)) (k1.pair (x1.pair x2)).to_comp)
      (PrimrecPred.computablePred (Primrec.eq.comp x1 x2)).not)))).of_eq fun p => ?_
  constructor
  · rintro ⟨a, b, h⟩; exact (fam_iff a b).2 h
  · intro h
    have ab : FF R p.1 ∧ FF R p.2 := by
      obtain ⟨k, x, y, e, e', h, _⟩ := h
      rw [e, e']; unfold FF; simp only [dk_pr, dx_pr]
      exact ⟨⟨trivial, (L.fld _ _ _ h).1⟩, trivial, (L.fld _ _ _ h).2⟩
    exact ⟨ab.1, ab.2, (fam_iff ab.1 ab.2).1 h⟩

theorem pad_comp (L : Lin R) (hR : ComputablePred fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) : ComputablePred fun p : ℕ × ℕ => Pad R p.1 p.2 := by
  have f1 : ComputablePred fun p : ℕ × ℕ => FF R p.1 := comp_comp (ff_comp hR) Computable.fst
  have f2 : ComputablePred fun p : ℕ × ℕ => FF R p.2 := comp_comp (ff_comp hR) Computable.snd
  exact comp_or (comp_and f1 f2.not) (comp_or
    (comp_and f1 (comp_and f2 (comp_or (PrimrecPred.computablePred (Primrec.nat_lt.comp (dk_prim.comp .fst) (dk_prim.comp .snd))) (fam_comp L hR))))
    (comp_and f1.not (comp_and f2.not (PrimrecPred.computablePred (Primrec.nat_lt.comp .fst .snd)))))

/-! ### 6. From the family to the sum, in every model -/

/-- The sum with the outside on top, from a formula φ for the family and a formula χ, read on the diagonal, for the field. -/
def PadM (M : Str) (φ χ : FormulaR) (z w : Num M) : Prop :=
  (Rel M χ z z ∧ ¬ Rel M χ w w) ∨ (Rel M χ z z ∧ Rel M χ w w ∧ ∃ k x l y, z = pair k x ∧ w = pair l y ∧ (below k l ∨ (k = l ∧ Rel M φ z w))) ∨
    (¬ Rel M χ z z ∧ ¬ Rel M χ w w ∧ below z w)

theorem padM_formula {φ χ : FormulaR} (h1 : Arithmetic φ) (h2 : Arithmetic χ) :
    ∃ ψ : FormulaR, Arithmetic ψ ∧ ∀ (M : Str) (z w : Num M), Rel M ψ z w ↔ PadM M φ χ z w := by
  have a := df_formula h2 (n := 2) (.var 0) (.var 0)
  have b := df_formula h2 (n := 2) (.var 1) (.var 1)
  have c := ((df_eq (n := 6) (.var 4) (tpair (.var 3) (.var 2))).and ((df_eq (.var 5) (tpair (.var 1) (.var 0))).and
    ((df_below (.var 3) (.var 1)).or ((df_eq (.var 3) (.var 1)).and (df_formula h1 (.var 4) (.var 5)))))).ex.ex.ex.ex
  obtain ⟨ψ, h, h3⟩ := ((a.and b.not).or ((a.and (b.and c)).or (a.not.and (b.not.and (df_below (.var 0) (.var 1)))))).formula
  exact ⟨ψ, h, fun M z w => (h3 M z w).trans Iff.rfl⟩

/-- **In every model of a fragment**: if the family is well-founded there, so is the sum. -/
theorem mins_pad (hM : Theory.Models M (theory m)) {φ χ ψ : FormulaR} (h2 : Arithmetic χ)
    (hψ : ∀ z w : Num M, Rel M ψ z w ↔ PadM M φ χ z w) (h : Mins M φ) : Mins M ψ := by
  intro P ne
  let o := zero M
  by_cases c : ∃ z, member z P ∧ Rel M χ z z
  · -- the first components of the members of the field
    obtain ⟨K, hK⟩ := (((df_mem (tpair (.var 1) (.var 0))).and
      (df_formula h2 (tpair (.var 1) (.var 0)) (tpair (.var 1) (.var 0)))).ex : Df (n := 4) _).setN hM P o o o
    have hK : ∀ k, member k K ↔ ∃ x, member (pair k x) P ∧ Rel M χ (pair k x) (pair k x) := hK
    by_cases d : ∃ k, member k K
    · obtain ⟨k, k1, k2⟩ := BMSBounds.fragmentLeastNumber hM K d
      obtain ⟨Q, hQ⟩ := ((df_mem (.var 0)).and ((df_formula h2 (.var 0) (.var 0)).and
        (df_eq (.var 1) (tpair (.var 2) (.var 0))).ex) : Df (n := 4) _).setN hM P k o o
      have hQ : ∀ z, member z Q ↔ member z P ∧ Rel M χ z z ∧ ∃ x, z = pair k x := hQ
      obtain ⟨x, x1, x2⟩ := (hK k).1 k1
      obtain ⟨w, w1, w2⟩ := h Q ⟨_, (hQ _).2 ⟨x1, x2, x, rfl⟩⟩
      obtain ⟨w3, w4, y, rfl⟩ := (hQ _).1 w1
      refine ⟨_, w3, fun z hz hzP => ?_⟩
      rcases (hψ _ _).1 hz with ⟨_, n⟩ | ⟨a, _, k', x', l, y', rfl, e, b⟩ | ⟨_, n, _⟩
      · exact n w4
      · obtain ⟨rfl, rfl⟩ := BMSBounds.FragmentPairing.injective hM e
        rcases b with b | ⟨rfl, b⟩
        · exact k2 k' b ((hK _).2 ⟨x', hzP, a⟩)
        · exact w2 _ b ((hQ _).2 ⟨hzP, a, x', rfl⟩)
      · exact n w4
    · -- no member of the field is a pair
      obtain ⟨w, w1, w2⟩ := c
      refine ⟨w, w1, fun z hz hzP => ?_⟩
      rcases (hψ _ _).1 hz with ⟨_, n⟩ | ⟨a, _, k', x', l, y', rfl, _, _⟩ | ⟨_, n, _⟩
      · exact n w2
      · exact d ⟨k', (hK _).2 ⟨x', hzP, a⟩⟩
      · exact n w2
  · obtain ⟨w, w1, w2⟩ := BMSBounds.fragmentLeastNumber hM P ne
    refine ⟨w, w1, fun z hz hzP => ?_⟩
    rcases (hψ _ _).1 hz with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, _, b⟩
    · exact c ⟨z, hzP, a⟩
    · exact c ⟨z, hzP, a⟩
    · exact w2 z b hzP

/-! ### 7. The orders C_k^∞ are not proved to be well-founded -/

theorem pair_full (k x : ℕ) : pair (M := fullModel) k x = pr k x := rfl

theorem padM_full {φ χ : FormulaR} (hφ : ∀ z w : ℕ, Rel fullModel φ z w ↔ Fam R z w) (hχ : ∀ z w : ℕ, Rel fullModel χ z w ↔ FF R z)
    (z w : ℕ) : PadM fullModel φ χ z w ↔ Pad R z w := by
  have h0 : FF R z → FF R w → ((∃ k x l y : ℕ, z = pr k x ∧ w = pr l y ∧ (k < l ∨ (k = l ∧ Fam R z w))) ↔ (dk z < dk w ∨ Fam R z w)) := by
    intro a b
    constructor
    · rintro ⟨k, x, l, y, e, e', h⟩
      rcases h with h | h
      · left; rw [e, e', dk_pr, dk_pr]; exact h
      · exact .inr h.2
    · rintro (h | h)
      · exact ⟨_, _, _, _, a.1.symm, b.1.symm, .inl h⟩
      · exact ⟨_, _, _, _, a.1.symm, b.1.symm, .inr ⟨((fam_iff a b).1 h).1, h⟩⟩
  have h1 : (∃ k x l y : Num fullModel, z = pair k x ∧ w = pair l y ∧ (below k l ∨ (k = l ∧ Rel fullModel φ z w))) ↔
      ∃ k x l y : ℕ, z = pr k x ∧ w = pr l y ∧ (k < l ∨ (k = l ∧ Fam R z w)) :=
    exists_congr fun k => exists_congr fun x => exists_congr fun l => exists_congr fun y =>
      and_congr (Eq.congr_right (pair_full k x)) (and_congr (Eq.congr_right (pair_full l y)) (or_congr below_full (and_congr Iff.rfl (hφ z w))))
  unfold PadM Pad
  refine or_congr (and_congr (hχ z z) (not_congr (hχ w w))) (or_congr ?_ (and_congr (not_congr (hχ z z)) (and_congr (not_congr (hχ w w)) below_full)))
  constructor
  · rintro ⟨a, b, h⟩
    have a := (hχ z z).1 a; have b := (hχ w w).1 b
    exact ⟨a, b, (h0 a b).1 (h1.1 h)⟩
  · rintro ⟨a, b, h⟩
    exact ⟨(hχ z z).2 a, (hχ w w).2 b, h1.2 ((h0 a b).2 h)⟩

/-- **A fragment that proves the family well-founded has an ordinal above all of its members.** -/
theorem family_below (L : Lin R) (hR : ComputablePred fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) {φ : FormulaR} (ar : Arithmetic φ)
    (hφ : ∀ z w : ℕ, Rel fullModel φ z w ↔ Fam R z w) (D : HilbertDerivation (theory m) [] (sentence φ)) :
    ∃ o < pto m, ∀ (k : ℕ) (θ : Ord), HasType (fun x y : {x // R k x x} => R k x.1 y.1 ∧ x ≠ y) θ → θ ≤ o := by
  obtain ⟨χ, arχ, hχ⟩ := form_of_comp (G := fun z _ => FF R z) (comp_comp (ff_comp hR) Computable.fst)
  obtain ⟨ψ, arψ, hψ⟩ := padM_formula ar arχ
  have std : ∀ z w : ℕ, Z2BM4.interprets ψ z w ↔ Pad R z w := fun z w => (hψ fullModel z w).trans (padM_full hφ hχ z w)
  have d : HilbertDerivation (theory m) [] (sentence ψ) := BMSBounds.fragmentDerive fun M hM =>
    (mins_read ψ M).2 (mins_pad hM arχ (hψ M) ((mins_read φ M).1 (D.sound hM Env.empty)))
  obtain ⟨p, rfl⟩ : ∃ p : Z2BM4.Presentation, p.formula = ψ := ⟨
    { formula := ψ
      arithmetic := arψ
      recursive := (pad_comp L hR).of_eq fun q => (std q.1 q.2).symm
      transitive := fun h g => (std _ _).2 (L.pad_trans ((std _ _).1 h) ((std _ _).1 g))
      comparable := fun x y => (L.pad_total x y).imp id (Or.imp (std _ _).2 (std _ _).2)
      derivation := BMSBounds.mapDerivation (BMSBounds.theory_sub_z2 m) d }, rfl⟩
  have three : ¬ FF R 3 := fun h => by
    have : pr (dk 3) (dx 3) = 3 := h.1
    have s : Nat.sqrt 3 = 1 := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
    simp [pr, dk, dx, s] at this
  refine ⟨typein p.lt 3, (typein_lt_type _ _).trans_le (BMSBounds.presentation_le_pto (.ofProof p d)), fun k θ hθ => ?_⟩
  let r := fun x y : {x // R k x x} => R k x.1 y.1 ∧ x ≠ y
  have field : ∀ x : {x // R k x x}, FF R (pr k x.1) := fun x => by unfold FF; simp only [dk_pr, dx_pr]; exact ⟨trivial, x.2⟩
  have f1 : ∀ x y, r x y → p.lt (pr k x.1) (pr k y.1) := fun x y h =>
    (std _ _).2 (.inr (.inl ⟨field x, field y, .inr ⟨k, x.1, y.1, rfl, rfl, h.1, fun e => h.2 (Subtype.ext e)⟩⟩))
  obtain ⟨e⟩ := hθ
  haveI : IsWellOrder _ r := e.toRelEmbedding.isWellOrder
  have t : θ = type r := hasType_unique ⟨e⟩ (hasType_type r)
  rw [t, ← type_subrel]
  exact type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun x => ⟨pr k x.1, (std _ _).2 (.inl ⟨field x, three⟩)⟩) fun x y h => f1 x y h⟩

/-- R is a coding of the orders C_k^∞ (with ≤) by numbers, uniformly in k; the body of the statement `CoreTwo.Recursive`. -/
def Codes (R : ℕ → ℕ → ℕ → Prop) : Prop := ComputablePred (fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧ (∀ k x y, R k x y → R k x x ∧ R k y y) ∧
  ∀ k s, CoreTwo.Generation k s → ∃ e : CoreTwo.Sums s ≃ {x // R k x x}, ∀ l l', l.1 ≤ l'.1 ↔ R k (e l) (e l')

theorem codes_ex : ∃ R, Codes R := CoreTwo.recursive

theorem gen (k : ℕ) : ∃ s, CoreTwo.Generation k s := CoreTwo.gen_ex k

theorem Codes.lin (h : Codes R) : Lin R := by
  obtain ⟨-, fld, cop⟩ := h
  have key : ∀ k, ∃ (s : ℕ → CoreTwo.Stage) (e : CoreTwo.Sums s ≃ {x // R k x x}), ∀ l l', l.1 ≤ l'.1 ↔ R k (e l) (e l') := fun k => by
    obtain ⟨s, hs⟩ := gen k; exact ⟨s, cop k s hs⟩
  refine ⟨fld, fun k x y a b => ?_, fun k x y z a b => ?_, fun k x y a b => ?_⟩ <;> obtain ⟨s, e, he⟩ := key k
  · obtain ⟨l, hl⟩ := e.surjective ⟨x, (fld _ _ _ a).1⟩; obtain ⟨l', hl'⟩ := e.surjective ⟨y, (fld _ _ _ a).2⟩
    have h1 := (he l l').2 (by rw [hl, hl']; exact a); have h2 := (he l' l).2 (by rw [hl, hl']; exact b)
    have q : l = l' := Subtype.ext (le_antisymm h1 h2)
    subst q; exact congrArg Subtype.val (hl.symm.trans hl')
  · obtain ⟨l, hl⟩ := e.surjective ⟨x, (fld _ _ _ a).1⟩; obtain ⟨l', hl'⟩ := e.surjective ⟨y, (fld _ _ _ a).2⟩
    obtain ⟨l'', hl''⟩ := e.surjective ⟨z, (fld _ _ _ b).2⟩
    have h := (he l l'').1 (((he l l').2 (by rw [hl, hl']; exact a)).trans ((he l' l'').2 (by rw [hl', hl'']; exact b)))
    rw [hl, hl''] at h; exact h
  · obtain ⟨l, hl⟩ := e.surjective ⟨x, a⟩; obtain ⟨l', hl'⟩ := e.surjective ⟨y, b⟩
    rcases le_total l.1 l'.1 with h | h
    · left; have := (he _ _).1 h; rw [hl, hl'] at this; exact this
    · right; have := (he _ _).1 h; rw [hl, hl'] at this; exact this

/-- C_k^∞ and its copy, without the diagonal. -/
theorem Codes.type (h : Codes R) {k : ℕ} {s : ℕ → CoreTwo.Stage} (hs : CoreTwo.Generation k s) {θ : Ord} (hθ : HasType (CoreTwo.Lt s) θ) :
    HasType (fun x y : {x // R k x x} => R k x.1 y.1 ∧ x ≠ y) θ := by
  obtain ⟨e, he⟩ := h.2.2 k s hs
  obtain ⟨b⟩ := hθ
  let i : CoreTwo.Lt s ≃r (fun x y : {x // R k x x} => R k x.1 y.1 ∧ x ≠ y) :=
    ⟨e, fun {l l'} => by
      rw [← he, e.injective.ne_iff]
      exact ⟨fun h => lt_of_le_of_ne h.1 fun q => h.2 (Subtype.ext q), fun h => ⟨le_of_lt h, fun q => (ne_of_lt h) (congrArg Subtype.val q)⟩⟩⟩
  exact ⟨i.symm.trans b⟩

/-- **Π¹₂-CA₀ does not derive that all orders C_k^∞ are well-founded**: for each coding of these orders by numbers, uniform in k and computable, and
each arithmetical formula φ for the relation "z = (k, x), w = (k, y), and x is before y in C_k^∞". -/
theorem not_derivable (h : Codes R) {φ : FormulaR} (ar : Arithmetic φ) (hφ : ∀ z w : ℕ, Rel fullModel φ z w ↔ Fam R z w) :
    ¬ Nonempty (HilbertDerivation (theory 2) [] (sentence φ)) := by
  rintro ⟨D⟩
  obtain ⟨o, ho, bd⟩ := family_below h.lin h.1 ar hφ D
  choose s hs using gen
  have w : ∀ k, ∃ θ, HasType (CoreTwo.Lt (s k)) θ := fun k => by
    obtain ⟨θ, h, _⟩ := CoreTwo.wellOrdered k; exact ⟨θ, h _ (hs k)⟩
  choose θ hθ using w
  exact absurd (((pto_two_le_sup hs hθ).trans (Ordinal.iSup_le fun k => bd k _ (h.type (hs k) (hθ k)))).trans_lt ho) (lt_irrefl _)

/-- The sentence is true exactly if each C_k^∞ is well-founded (and this is so, `CoreTwo.wellOrdered`). -/
theorem sentence_true {φ : FormulaR} (hφ : ∀ z w : ℕ, Rel fullModel φ z w ↔ Fam R z w) :
    (sentence φ).TrueIn fullModel ↔ ∀ k, WellFounded fun x y => R k x y ∧ x ≠ y := by
  rw [mins_read, mins_full]
  constructor
  · intro acc k
    refine ⟨fun x => ?_⟩
    have key : ∀ z : ℕ, Acc (Rel fullModel φ) z → ∀ x, z = pr k x → Acc (fun x y => R k x y ∧ x ≠ y) x := fun z a => by
      induction a with
      | intro z _ ih =>
        rintro x rfl
        exact ⟨_, fun y hy => ih (pr k y) ((hφ _ _).2 ⟨k, y, x, rfl, rfl, hy.1, hy.2⟩) y rfl⟩
    exact key _ (acc (pr k x)) x rfl
  · intro wf z
    have key : ∀ k x, Acc (Rel fullModel φ) (pr k x) := fun k x => by
      induction x using (wf k).induction with
      | _ x ih =>
        refine ⟨_, fun y hy => ?_⟩
        obtain ⟨k', a, b, rfl, e, r, ne⟩ := (hφ _ _).1 hy
        have e1 : k = k' := by rw [← dk_pr k x, e, dk_pr]
        have e2 : x = b := by rw [← dx_pr k x, e, dx_pr]
        subst e1 e2
        exact ih a ⟨r, ne⟩
    refine ⟨_, fun y hy => ?_⟩
    obtain ⟨k, a, b, rfl, _⟩ := (hφ _ _).1 hy
    exact key k a

/-- **There is a sentence of second order arithmetic that is true, says that all orders C_k^∞ are well-founded, and has no derivation from
Π¹₂-CA₀.** -/
theorem main_generated : ∃ R, Codes R ∧ ∃ φ : FormulaR, Arithmetic φ ∧ (∀ z w : ℕ, Rel fullModel φ z w ↔ Fam R z w) ∧
    ((sentence φ).TrueIn fullModel ↔ ∀ k, WellFounded fun x y => R k x y ∧ x ≠ y) ∧ (sentence φ).TrueIn fullModel ∧
    ¬ Nonempty (HilbertDerivation (theory 2) [] (sentence φ)) := by
  obtain ⟨R, h⟩ := codes_ex
  obtain ⟨φ, h1, h2⟩ := form_of_comp (fam_comp h.lin h.1)
  refine ⟨R, h, φ, h1, h2, sentence_true h2, (sentence_true h2).2 fun k => ?_, not_derivable h h1 h2⟩
  obtain ⟨s, hs⟩ := gen k
  obtain ⟨θ, hθ, _⟩ := CoreTwo.wellOrdered k
  obtain ⟨e⟩ := h.type hs (hθ s hs)
  have wf : WellFounded (fun x y : {x // R k x x} => R k x.1 y.1 ∧ x ≠ y) := e.toRelEmbedding.isWellOrder.toIsWellFounded.wf
  refine ⟨fun x => ⟨_, fun y hy => ?_⟩⟩
  have key : ∀ x : {x // R k x x}, Acc (fun x y => R k x y ∧ x ≠ y) x.1 := fun x => by
    induction x using wf.induction with
    | _ x ih => exact ⟨_, fun y hy => ih ⟨y, (h.2.1 _ _ _ hy.1).1⟩ ⟨hy.1, fun q => hy.2 (congrArg Subtype.val q)⟩⟩
  exact key ⟨y, (h.2.1 _ _ _ hy.1).1⟩

/-- **Any n**: a computable linear order that is arithmetical and whose order type is larger than that of the core of Rₙ⁺ is not proved to be
well-founded in Π¹ₙ-CA₀. -/
theorem not_derivable_long {n : ℕ} (h1 : 1 ≤ n) (p : Z2BM4.Presentation) {κ : Ord} (hκ : HasType (fun x y : Core n true => x < y) κ)
    (l : κ < type p.lt) : ¬ Nonempty (HilbertDerivation (theory n) [] (sentence p.formula)) := by
  rintro ⟨D⟩
  obtain ⟨κ', h2, h3⟩ := pto_le_core h1
  obtain rfl := hasType_unique hκ h2
  exact absurd ((BMSBounds.presentation_le_pto (.ofProof p D)).trans h3) (not_le.2 l)

/-! ### 8. Orders on a part of the numbers

`pto n` speaks of linear orders on all of ℕ. The usual definition of |T| allows a recursive linear order on a recursive set of numbers. -/

/-- **A computable linear order ≺ on a computable set A of numbers, given by an arithmetical formula, that Π¹ₙ-CA₀ proves to be well-founded has order
type less than `pto n`.** Nothing is asked of the theory about A, linearity or computability. -/
theorem order_lt_pto {A : ℕ → Prop} {lt : ℕ → ℕ → Prop} (hA : ComputablePred A) (hlt : ComputablePred fun p : ℕ × ℕ => lt p.1 p.2)
    (sub : ∀ x y, lt x y → A x ∧ A y) (irr : ∀ x, ¬ lt x x) (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (total : ∀ x y, A x → A y → lt x y ∨ x = y ∨ lt y x) {φ : FormulaR} (ar : Arithmetic φ) (hφ : ∀ x y : ℕ, Rel fullModel φ x y ↔ lt x y)
    (D : HilbertDerivation (theory m) [] (sentence φ)) {θ : Ord} (hθ : HasType (fun x y : {x // A x} => lt x.1 y.1) θ) : θ < pto m := by
  let R : ℕ → ℕ → ℕ → Prop := fun k x y => k = 0 ∧ A x ∧ A y ∧ (x = y ∨ lt x y)
  have L : Lin R := by
    refine ⟨fun k x y h => ⟨⟨h.1, h.2.1, h.2.1, .inl rfl⟩, h.1, h.2.2.1, h.2.2.1, .inl rfl⟩, ?_, ?_, ?_⟩
    · rintro k x y ⟨_, _, _, h | h⟩ ⟨_, _, _, g | g⟩
      · exact h
      · exact h
      · exact g.symm
      · exact absurd (trans _ _ _ h g) (irr _)
    · rintro k x y z ⟨k0, a, _, h⟩ ⟨_, _, c, g⟩
      refine ⟨k0, a, c, ?_⟩
      rcases h with rfl | h
      · exact g
      · rcases g with rfl | g
        · exact .inr h
        · exact .inr (trans _ _ _ h g)
    · rintro k x y ⟨k0, a, _⟩ ⟨_, b, _⟩
      rcases total x y a b with h | h | h
      · exact .inl ⟨k0, a, b, .inr h⟩
      · exact .inl ⟨k0, a, b, .inl h⟩
      · exact .inr ⟨k0, b, a, .inr h⟩
  have p1 : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have p2 : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hR : ComputablePred fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2 :=
    comp_and (PrimrecPred.computablePred (Primrec.eq.comp .fst (.const 0))) (comp_and (comp_comp hA p1.to_comp) (comp_and (comp_comp hA p2.to_comp)
      (comp_or (PrimrecPred.computablePred (Primrec.eq.comp p1 p2)) (comp_comp hlt (f := fun p : ℕ × ℕ × ℕ => (p.2.1, p.2.2)) (p1.pair p2).to_comp))))
  -- the same order on the pairs (0, x)
  obtain ⟨ψ, arψ, hψ⟩ := ((((df_eq (.var 2) (tpair .zero (.var 1))).and ((df_eq (.var 3) (tpair .zero (.var 0))).and
    (df_formula ar (.var 1) (.var 0)))).ex.ex : Df (n := 2) _)).formula
  have hψ : ∀ (M : Str) (z w : Num M), Rel M ψ z w ↔ ∃ x y, z = pair (zero M) x ∧ w = pair (zero M) y ∧ Rel M φ x y := hψ
  have std : ∀ z w : ℕ, Rel fullModel ψ z w ↔ Fam R z w := fun z w => by
    refine (hψ fullModel z w).trans ⟨?_, ?_⟩
    · rintro ⟨x, y, e, e', h⟩
      have h := (hφ x y).1 h
      exact ⟨0, x, y, e, e', ⟨rfl, (sub _ _ h).1, (sub _ _ h).2, .inr h⟩, fun q => irr x (q ▸ h)⟩
    · rintro ⟨k, x, y, e, e', ⟨rfl, _, _, h⟩, ne⟩
      exact ⟨x, y, e, e', (hφ x y).2 (h.resolve_left ne)⟩
  have d : HilbertDerivation (theory m) [] (sentence ψ) := BMSBounds.fragmentDerive fun M hM => by
    have h := (mins_read φ M).1 (D.sound hM Env.empty)
    refine (mins_read ψ M).2 fun P ⟨w, hw⟩ => ?_
    obtain ⟨Q, hQ⟩ := (df_mem (n := 4) (tpair .zero (.var 0))).setN hM P (zero M) (zero M) (zero M)
    have hQ : ∀ x, member x Q ↔ member (pair (zero M) x) P := hQ
    by_cases c : ∃ x, member x Q
    · obtain ⟨x, h1, h2⟩ := h Q c
      refine ⟨_, (hQ x).1 h1, fun z hz hzP => ?_⟩
      obtain ⟨y, x', rfl, e, r⟩ := (hψ M _ _).1 hz
      obtain ⟨_, rfl⟩ := BMSBounds.FragmentPairing.injective hM e
      exact h2 y r ((hQ y).2 hzP)
    · refine ⟨w, hw, fun z hz hzP => ?_⟩
      obtain ⟨y, _, rfl, _⟩ := (hψ M _ _).1 hz
      exact c ⟨y, (hQ y).2 hzP⟩
  obtain ⟨o, ho, bd⟩ := family_below L hR arψ std d
  refine (bd 0 θ ?_).trans_lt ho
  obtain ⟨b⟩ := hθ
  let i : (fun x y : {x // A x} => lt x.1 y.1) ≃r (fun x y : {x // R 0 x x} => R 0 x.1 y.1 ∧ x ≠ y) :=
    ⟨⟨fun x => ⟨x.1, rfl, x.2, x.2, .inl rfl⟩, fun x => ⟨x.1, x.2.2.1⟩, fun _ => rfl, fun _ => rfl⟩, fun {x y} =>
      ⟨fun h => h.1.2.2.2.resolve_left fun q => h.2 (Subtype.ext q),
        fun h => ⟨⟨rfl, x.2, y.2, .inr h⟩, fun q => irr x.1 (by have := congrArg Subtype.val q; exact (show x.1 = y.1 from this) ▸ h)⟩⟩⟩
  exact ⟨i.symm.trans b⟩

end QiOutside

#print axioms QiOutside.order_lt_pto
#print axioms QiOutside.pto_matrices
#print axioms QiOutside.pto_le_core
#print axioms QiOutside.pto_le_value
#print axioms QiOutside.pto_two_le_sup
#print axioms QiOutside.not_derivable
#print axioms QiOutside.main_generated
#print axioms QiOutside.not_derivable_long
