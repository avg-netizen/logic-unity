import Names
import Saturate

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Statements about every well-order, and the ordinal of a theory.**

* `blind`: let A be computable, with rank at least `pto n`. Add to `theory n` any property P that holds in all models in which A is not well-founded. This does not change which computable relations are
  proved well-founded (with true arithmetic and a true Σ¹₁ sentence). `blind_above`: in particular P = "for every well-order X that is at least as long as A, S(X)", for any S whatever.
* `saturation_rel`: the count by saturation relative to a well-order given from outside. A model of `theory (j+1)` proves "if X is well-founded, so is S(X)" for all its sets X, if in models of ACA₀
  a well-founded X is a good start, a round keeps goodness, and k rounds give the minimum property for S(X). -/
namespace QiOutside.Witness

open QiOutside Ordinal
open LogicUnity.OrderThree (Ord)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds (theory pto)
open BMSBounds.RealSubmodel (Family model)
open BMSBounds.ColumnDescent (Bits bits part owns)
open BMSBounds.RelativeChains (Code Next field)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **What the ordinal does not see.** -/
theorem blind {n : ℕ} {A B C : ℕ → ℕ → Prop} (hA : ComputablePred fun p : ℕ × ℕ => A p.1 p.2) (hB : ComputablePred fun p : ℕ × ℕ => B p.1 p.2) (hC : ComputablePred fun p : ℕ × ℕ => C p.1 p.2)
    (nC : ¬ WellFounded C) (big : ¬ ∃ β < pto n, ∀ x, ∃ h : Acc A x, h.rank < β) {P : Str → Prop} (hP : ∀ M : Str, Theory.Models M (theory n) → Tru M → ¬ MinsR M (sr₂ M A) → P M)
    (H : ∀ M : Str, Theory.Models M (theory n) → Tru M → P M → ¬ MinsR M (sr₂ M C) → MinsR M (sr₂ M B)) : Provable n B :=
  (disj hA hB hC nC fun M hM hT c => or_iff_not_imp_left.2 fun a => H M hM hT (hP M hM hT a) c).resolve_left fun h => big ((provable_iff hA).1 h)

/-- The relation that a set codes. -/
def Rl {M : Str} (X : Real M) (a b : Num M) : Prop := member (pair a b) X
/-- F maps A into X, increasingly. -/
def Emb {M : Str} [Tru M] (A : ℕ → ℕ → Prop) (F X : Real M) : Prop := (∀ a, ∃ b, member (pair a b) F) ∧ ∀ a a' b b', sr₂ M A a a' → member (pair a b) F → member (pair a' b') F → Rl X b b'
/-- For every well-founded X into which A can be mapped, S(X). -/
def Above (A : ℕ → ℕ → Prop) (S : ∀ M : Str, Real M → Prop) (M : Str) [Tru M] : Prop := ∀ X : Real M, MinsR M (Rl X) → (∃ F, Emb A F X) → S M X

theorem above_of {A : ℕ → ℕ → Prop} [Ari₂ A] {S : ∀ M : Str, Real M → Prop} {M : Str} [T : Tru M] [H : Th0 M] (h : ¬ MinsR M (sr₂ M A)) : Above A S M := by
  rintro X hX ⟨F, f1, f2⟩
  refine (h fun Q ⟨x, hx⟩ => ?_).elim
  have dp : Dt₂ (M := M) pair := ut_pair.dn ⟨M, T, H, X⟩
  obtain ⟨Z, hZ⟩ := Dn₁.set (M := M) (R := fun b => ∃ a, member a Q ∧ member (pair a b) F) (by dn)
  obtain ⟨y, hy⟩ := f1 x
  obtain ⟨b, hb, m⟩ := hX Z ⟨y, (hZ y).2 ⟨x, hx, hy⟩⟩
  obtain ⟨a, ha, hab⟩ := (hZ b).1 hb
  refine ⟨a, ha, fun a' l hq => ?_⟩
  obtain ⟨b', hb'⟩ := f1 a'
  exact m b' (f2 _ _ _ _ l hb' hab) ((hZ b').2 ⟨a', hq, hb'⟩)

/-- **Any statement S about all well-orders above A leaves the ordinal as it is.** -/
theorem blind_above {n : ℕ} {A B C : ℕ → ℕ → Prop} (hA : ComputablePred fun p : ℕ × ℕ => A p.1 p.2) (hB : ComputablePred fun p : ℕ × ℕ => B p.1 p.2) (hC : ComputablePred fun p : ℕ × ℕ => C p.1 p.2)
    (nC : ¬ WellFounded C) (big : ¬ ∃ β < pto n, ∀ x, ∃ h : Acc A x, h.rank < β) (S : ∀ M : Str, Real M → Prop)
    (H : ∀ (M : Str) (_ : Theory.Models M (theory n)) (_ : Tru M), Above A S M → ¬ MinsR M (sr₂ M C) → MinsR M (sr₂ M B)) : ∃ β < pto n, ∀ x, ∃ h : Acc B x, h.rank < β := by
  haveI : Ari₂ A := ari₂ hA
  refine (provable_iff hB).1 (blind hA hB hC nC big (P := fun M => ∀ _ : Tru M, Above A S M) (fun M hM hT a hT' => ?_) fun M hM hT p c => H M hM hT (p hT) c)
  haveI : Th0 M := Th0.of hM
  exact above_of a

/-! ### Relative to a well-order given from outside -/
theorem fam_mem {M : Str} {A : Family M} [T : Tru (model A)] [H : Th0 (model A)] {J X : Real M} (b : Bool) (hJ : A.belongs J) (h : pj b (member · J) = (member · X)) (ext : ∀ X Y : Real M, (∀ x, member x X ↔ member x Y) → X = Y) :
    A.belongs X := by
  have dp : Dt₂ (M := model A) pair := ut_pair.dn ⟨model A, T, H, ⟨J, hJ⟩⟩
  obtain ⟨Z, hZ⟩ := Dn₁.set (M := model A) (R := fun x => pj b (member · (⟨J, hJ⟩ : Real (model A))) x) (by unfold pj; cases b <;> dn)
  have : Z.1 = X := ext _ _ fun x => (hZ x).trans (Iff.of_eq (congrFun h x))
  exact this ▸ Z.2

/-- **The count relative to X.** -/
theorem saturation_rel {j k : ℕ} {R : ℕ → ∀ P : Pt, Num P.M → Prop} (r : ∀ i, Un₁ (R i)) {W S : ∀ P : Pt, Num P.M → Num P.M → Prop} (hW : Un₂ W) (hS : Un₂ S)
    (Good : ∀ (M : Str) [Tru M] [Th0 M], Real M → ℕ → Real M → Prop)
    (h0 : ∀ (M : Str) [Tru M] [Th0 M] X, MinsR M (W ⟨M, ‹_›, ‹_›, X⟩) → Good M X 0 X)
    (h1 : ∀ (M : Str) [Tru M] [Th0 M] X i Y Y', Good M X i Y → Sq M j (R i) Y Y' → Good M X (i + 1) Y')
    (h2 : ∀ (M : Str) [Tru M] [Th0 M] X Y, Good M X k Y → MinsR M (S ⟨M, ‹_›, ‹_›, X⟩))
    (M : Str) (hM : Theory.Models M (theory (j + 1))) [Tru M] [Th0 M] (X : Real M) (hX : MinsR M (W ⟨M, ‹_›, ‹_›, X⟩)) : MinsR M (S ⟨M, ‹_›, ‹_›, X⟩) := by
  intro Q ne
  obtain ⟨J, j1, j2⟩ := jn_ex X Q
  obtain ⟨f, c1, c2, c3⟩ := Chains.chains (n := j + 1) (by omega) hM J k
  have inn : ∀ i, (f i).sets.belongs J := fun i => by
    have q := BMSBounds.RelativeChains.Code.contains c2 c1 i
    rw [← (f i).coded] at q
    obtain ⟨R, r1, r2⟩ := q
    exact Th0.ext _ _ (fun x => Iff.of_eq (congrFun r2 x)) ▸ r1
  have xm : ∀ i, (f i).sets.belongs X := fun i => fam_mem false (inn i) j1 Th0.ext
  let U := (f (Fin.last (k + 1))).sets
  let X' : Real (model U) := ⟨X, xm _⟩
  have ab : ∀ {V : ∀ P : Pt, Num P.M → Num P.M → Prop}, Un₂ V → ∀ x y : Num M, V ⟨model U, inferInstance, inferInstance, X'⟩ x y ↔ V ⟨M, ‹_›, ‹_›, X⟩ x y := fun {V} hV x y => by
    obtain ⟨p, hp⟩ := hV
    refine (hp ⟨⟨⟨model U, inferInstance, inferInstance, X'⟩, x⟩, y⟩).symm.trans (Iff.trans ?_ (hp ⟨⟨⟨M, ‹_›, ‹_›, X⟩, x⟩, y⟩))
    refine (holds_sub U (member · X) p _).trans (Iff.of_eq ?_)
    rfl
  obtain ⟨Y, hY⟩ := rounds f c2 c3 r (Good := Good (model U) X') ⟨X, xm _⟩ (fun Z e => by
      obtain rfl : Z = X' := Subtype.ext e
      exact h0 _ _ fun Q ne => by
        obtain ⟨x, hx, m⟩ := hX Q.1 ne
        exact ⟨x, hx, fun y hy => m y ((ab hW y x).1 hy)⟩) (fun i _ Y Y' => h1 _ X' i Y Y')
  obtain ⟨x, hx, m⟩ := h2 _ _ Y hY ⟨Q, fam_mem true (inn _) j2 Th0.ext⟩ ne
  exact ⟨x, hx, fun y hy => m y ((ab hS y x).2 hy)⟩

#print axioms saturation_rel
#print axioms blind
#print axioms blind_above
end QiOutside.Witness
