-- Origin: logic-unity, module LogicUnity.CrossRepo.RnSignedCovering313; 179 of 222 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import Alexander313.Wilken.PureRelationsPi2Transfer
import Alexander313.Wilken.PureRelationsReflectionConverse
import Alexander313.Wilken.PureRelationsSeparatedCopies
import LogicUnity.CrossRepo.RnCarlson313
import LogicUnity.CrossRepo.RnWilken313

/-! # RnSignedCovering313

18 of the 18 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnSignedCovering313:
`first`, `second`, `forward`, `CoreConverse`, `signed_comparison`.
-/

namespace LogicUnity.CrossRepo.RnSignedCovering313

open Alexander313.Wilken.PureRelations

open Alexander313.Carlson (FirstCondition SecondCondition LinkedCondition CoveringCopy CoversStructure CofinalCopies CofinalCondition coreBound)

open OriginalProblems.Patterns (Rows presents pattern valueIs)

private abbrev O := Ordinal.{0}

variable {a b : O}

private theorem weaken {F : Finset O} {f : O → O}
    (h : PreservesPattern F f) (lo : ∀ x ∈ F, f x < a)
    (fix : ∀ x ∈ F, x < a → f x = x) : CoveringCopy R1 R2 F f a :=
  ⟨lo,fix,fun x hx y hy => (h.2.1 x hx y hy).mpr,
    fun x hx y hy => (h.2.2.1 x hx y hy).mpr,fun x hx y hy => (h.2.2.2 x hx y hy).mpr⟩

theorem first (h : R1 a b) : FirstCondition R1 R2 a b := by
  intro F hF
  obtain ⟨f,l,e,p⟩ := ((R1_iff_finiteReflection a b).mp h).2 F hF
  exact ⟨f,weaken p l e⟩

theorem linked (h : R2 a b) : LinkedCondition R1 R2 (fun y => R1 y b) (fun y => R1 y a) a b := by
  intro F hF
  rcases (R2_le h).lt_or_eq with hab | rfl
  · let X := F.filter (· < a)
    let Y := F.filter (a ≤ ·)
    have hX : ∀ x ∈ X, x < a := fun _ e => (Finset.mem_filter.mp e).2
    have hY : ∀ y ∈ Y, a ≤ y ∧ y < b :=
      fun y e => ⟨(Finset.mem_filter.mp e).2,hF y (Finset.mem_filter.mp e).1⟩
    have he : X ∪ Y = F := by
      ext x
      simp [X,Y,← and_or_left,lt_or_ge]
    have ha := sigma1_nonzero_lower _ _ _ _ ((R1_actual_iff a b).mp (R2_R1 h)).2
      (lt_of_le_of_lt (show 0 ≤ a from bot_le) hab)
    obtain ⟨f,p,fix,lo,_,links⟩ :=
      SeparatedCopies.finite_separated_copy a b h hab X Y hX hY 0 ha
    rw [he] at p
    refine ⟨f,weaken p ?_ (fun x hx l => fix x (Finset.mem_filter.mpr ⟨hx,l⟩)),
      fun x hx l => links x (Finset.mem_filter.mpr ⟨hx,l⟩)⟩
    intro x hx
    rcases lt_or_ge x a with l | l
    · exact (fix x (Finset.mem_filter.mpr ⟨hx,l⟩)).trans_lt l
    · exact (lo x (Finset.mem_filter.mpr ⟨hx,l⟩)).2
  · exact ⟨id,⟨hF,fun _ _ _ => rfl,fun _ _ _ _ e => e,fun _ _ _ _ e => e,
      fun _ _ _ _ e => e⟩,fun _ _ _ e => e⟩

noncomputable section

variable {p n k : ℕ}

private def allF (f : Fin n → Matrix k) := Matrix.finiteConjunction (List.ofFn f)

private def anyF (f : Fin n → Matrix k) := Matrix.neg (allF fun i => .neg (f i))

private def whenF (P : Prop) (φ : Matrix k) :=
  @ite _ P (Classical.propDecidable P) φ (Matrix.neg .falsum)

private theorem allF_iff (f : Fin n → Matrix k) (v : Fin k → O) :
    (allF f).realize R1 R2 v ↔ ∀ i, (f i).realize R1 R2 v :=
  finiteConjunction_ofFn_realize _ _ _ _

private theorem anyF_iff (f : Fin n → Matrix k) (v : Fin k → O) :
    (anyF f).realize R1 R2 v ↔ ∃ i, (f i).realize R1 R2 v := by
  simp [anyF, Matrix.realize, allF_iff]

private theorem whenF_iff (P : Prop) (φ : Matrix k) (v : Fin k → O) :
    (whenF P φ).realize R1 R2 v ↔ (P → φ.realize R1 R2 v) := by
  by_cases h : P <;> simp [whenF,h,Matrix.realize]

/-- The witnesses enumerate the entire union. Membership in the fixed part
is a finite disjunction, so no placement of the parameters is assumed. -/
private def sentence (p : ℕ) (P Q : Fin n → Fin n → Prop) : Matrix ((p+1)+n) :=
  let x := fun i : Fin p => Fin.castAdd n (Fin.castAdd 1 i)
  let y := fun j : Fin n => Fin.natAdd (p+1) j
  let cut := Fin.castAdd n (Fin.natAdd p (0 : Fin 1))
  .conj (allF fun i => anyF fun j => .equal (y j) (x i))
    (.conj (allF fun j => .disj (anyF fun i => .equal (y j) (x i))
      (.neg (.lessEqual (y j) cut)))
      (allF fun i => allF fun j => .conj (whenF (i < j) (.neg (.lessEqual (y j) (y i))))
        (.conj (whenF (P i j) (.first (y i) (y j))) (whenF (Q i j) (.second (y i) (y j))))))

private theorem sentence_iff (P Q : Fin n → Fin n → Prop)
    (x : Fin p → O) (w : Fin 1 → O) (y : Fin n → O) :
    (sentence p P Q).realize R1 R2 (Fin.append (Fin.append x w) y) ↔
      (∀ i, ∃ j, y j = x i) ∧ (∀ j, (∃ i, y j = x i) ∨ w 0 < y j) ∧
      ∀ i j, (i < j → y i < y j) ∧ (P i j → R1 (y i) (y j)) ∧ (Q i j → R2 (y i) (y j)) := by
  simp only [sentence, Matrix.realize, allF_iff, anyF_iff, whenF_iff, Fin.append_left,
    Fin.append_right, not_le]

/-- Transfer cofinal copies of arbitrary finite pair relations, even when
their instances have different negative facts at different cuts. -/
theorem cofinal (h : R2 a b) : CofinalCondition R1 R2 a b := by
  intro X hX n P Q hcof ξ hξ
  let x := X.orderEmbOfFin rfl
  have xv (i) : x i ∈ X := X.orderEmbOfFin_mem rfl i
  have xr (z) (hz : z ∈ X) : ∃ i, x i = z := by
    change z ∈ Set.range ⇑(X.orderEmbOfFin rfl)
    rwa [Finset.range_orderEmbOfFin]
  have hlo : pi2Truth R1 R2 a X.card 1 n (sentence X.card P Q) x := by
    intro w hw
    obtain ⟨Y,hY,d,e⟩ := hcof (w 0) (hw 0)
    let y := (X ∪ Y).orderEmbOfFin d
    have yv (j) : y j ∈ X ∪ Y := (X ∪ Y).orderEmbOfFin_mem d j
    refine ⟨y,?_,(sentence_iff P Q x w y).mpr ⟨?_,?_,fun i j => ⟨fun l => y.strictMono l,e i j⟩⟩⟩
    · intro j
      exact (Finset.mem_union.mp (yv j)).elim (hX _) (fun t => (hY _ t).2)
    · intro i
      change x i ∈ Set.range ⇑((X ∪ Y).orderEmbOfFin d)
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_union_left _ (xv i)
    · intro j
      rcases Finset.mem_union.mp (yv j) with t | t
      · obtain ⟨i,hi⟩ := xr _ t
        exact Or.inl ⟨i,hi.symm⟩
      · exact Or.inr (hY _ t).1
  have hhi := (R2_pi2Truth_iff a b h _ _ _ _ x (fun i => hX _ (xv i))).mp hlo
  obtain ⟨y,hy,hs⟩ := hhi (fun _ => ξ) (fun _ => hξ)
  obtain ⟨inc,cut,rel⟩ := (sentence_iff P Q x _ y).mp hs
  let S := Finset.univ.image y
  let Y := S.filter (ξ < ·)
  have memS (z) : z ∈ S ↔ ∃ i, y i = z := by simp [S]
  have eq : X ∪ Y = S := by
    ext z
    rw [Finset.mem_union]
    constructor
    · rintro (t|t)
      · obtain ⟨i,rfl⟩ := xr _ t
        exact (memS _).mpr (inc i)
      · exact (Finset.mem_filter.mp t).1
    · intro t
      obtain ⟨j,rfl⟩ := (memS _).mp t
      rcases cut j with ⟨i,e⟩ | l
      · exact Or.inl (e.symm ▸ xv i)
      · exact Or.inr (Finset.mem_filter.mpr ⟨t,l⟩)
  refine ⟨Y,?_,?_⟩
  · intro z hz
    obtain ⟨t,l⟩ := Finset.mem_filter.mp hz
    obtain ⟨i,rfl⟩ := (memS _).mp t
    exact ⟨l,hy i⟩
  · rw [eq]
    have mono : StrictMono y := fun i j => (rel i j).1
    have card : S.card = n := by
      simp [S, Finset.card_image_of_injective _ mono.injective]
    have ey := Finset.orderEmbOfFin_unique card (f := y)
      (fun i => (memS _).mpr ⟨i,rfl⟩) mono
    refine ⟨card,fun i j => ?_⟩
    rw [← ey]
    exact (rel i j).2

end

theorem second (h : R2 a b) : SecondCondition R1 R2 a b :=
  ⟨R2_le h,linked h,cofinal h⟩

/-- Both forward implications in the original pure two-row language. -/
theorem forward {R : Rows} (hp : presents (· ≤ 2) false R) (a b : O) :
    (R 1 a b → a ≤ b ∧ FirstCondition (R 1) (R 2) a b) ∧
    (R 2 a b → SecondCondition (R 1) (R 2) a b) := by
  rw [(RnWilken313.agree hp).1,(RnWilken313.agree hp).2]
  exact ⟨fun h => ⟨R1_le h,first h⟩,second⟩

/-- Only the converse implications with upper endpoint inside the core remain
for this route. All clauses are read in the given signed structure. -/
def CoreConverse (R : Rows) : Prop :=
  ∀ a b, b < coreBound →
    (a ≤ b → FirstCondition (R 1) (R 2) a b → R 1 a b) ∧
    (SecondCondition (R 1) (R 2) a b → R 2 a b)

open Alexander313.Carlson (firstCondition_congr_below linkedCondition_congr_below cofinalCondition_congr_below R1_iff_firstCondition R2_iff_secondCondition)

/-- Local version of Carlson semantic uniqueness. The linked condition
reads the current first column, so that column must be established first. -/
theorem core_agreement {R : Rows} (hp : presents (· ≤ 2) false R) (hc : CoreConverse R) :
    RnCarlson313.CoreAgreement R := by
  have cols : ∀ b : O, b < coreBound → ∀ a : O,
      (R 1 a b ↔ Alexander313.Carlson.R1 a b) ∧ (R 2 a b ↔ Alexander313.Carlson.R2 a b) := by
    intro b
    apply Ordinal.lt_wf.induction b
    intro b ih hb
    have e₁ := fun (x y : O) (hy : y < b) => (ih y hy (hy.trans hb) x).1
    have e₂ := fun (x y : O) (hy : y < b) => (ih y hy (hy.trans hb) x).2
    have e (a) : R 1 a b ↔ Alexander313.Carlson.R1 a b := by
      rw [R1_iff_firstCondition]
      exact (show R 1 a b ↔ a ≤ b ∧ FirstCondition (R 1) (R 2) a b from
        ⟨(forward hp a b).1,fun h => (hc a b hb).1 h.1 h.2⟩).trans
        (and_congr_right fun hab => firstCondition_congr_below hab e₁ e₂)
    intro a
    refine ⟨e a,?_⟩
    rw [R2_iff_secondCondition]
    refine (show R 2 a b ↔ SecondCondition (R 1) (R 2) a b from
      ⟨(forward hp a b).2,(hc a b hb).2⟩).trans ?_
    unfold SecondCondition
    apply and_congr_right
    intro hab
    have ea (x) : R 1 x a ↔ Alexander313.Carlson.R1 x a := by
      rcases hab.lt_or_eq with l|rfl
      · exact e₁ x a l
      · exact e x
    exact and_congr (linkedCondition_congr_below hab e₁ e₂ (fun x _ => e x) (fun x _ => ea x))
      (cofinalCondition_congr_below hab e₁ e₂)
  intro k hk x y _ hy
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · exact hp.1 x y
  · exact (cols y hy x).1
  · exact (cols y hy x).2

theorem signed_comparison {R : Rows} (hp : presents (· ≤ 2) false R) (hc : CoreConverse R) :
    (∀ c, pattern 2 c → valueIs R 2 c (RnCarlson313.value c)) ∧
    Computable RnCarlson313.test ∧ ∀ c d, RnCarlson313.test (c,d) = true ↔
      RnCarlson313.value c ≤ RnCarlson313.value d :=
  ⟨fun _ => RnCarlson313.transfer (core_agreement hp hc),
    RnCarlson313.test_computable, RnCarlson313.test_correct⟩

end LogicUnity.CrossRepo.RnSignedCovering313
