import LogicUnity.CrossRepo.ReflectionDiagramInterpolation

/-! Isolate the pure-order input to the first nonempty fact of the
full diagram construction. The elementary equivalence calculation
for the particular ordinal ρ = ω^ω is supplied by the paper note. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramLanguage

open FirstOrder FirstOrder.Language

abbrev EmptyRows (X : Type*) : List X → ℕ → Prop := fun _ _ => False

def erase {α : Type*} : ∀ {n}, language.BoundedFormula α n → language.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal u v => .equal u v
  | _, .rel .lt ts => .rel .lt ts
  | _, .rel (.row _ _) _ => .falsum
  | _, .imp φ ψ => .imp (erase φ) (erase ψ)
  | _, .all φ => .all (erase φ)

private theorem term_realize_irrel {X α : Type*} [LT X]
    (R Q : List X → ℕ → Prop) (v : α → X) (τ : language.Term α) :
    @Term.realize language X (structureOf R) α v τ =
      @Term.realize language X (structureOf Q) α v τ := by
  cases τ with
  | var x => rfl
  | func f => exact Empty.elim f

private theorem realized_erase {X α : Type*} [LT X] (R : List X → ℕ → Prop)
    {n : ℕ} (φ : language.BoundedFormula α n) (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize language X (structureOf R) α n (erase φ) v xs ↔
      @BoundedFormula.Realize language X (structureOf (EmptyRows X)) α n φ v xs := by
  induction φ with
  | falsum => rfl
  | equal u w =>
    change _ = _ ↔ _ = _
    rw [term_realize_irrel R (EmptyRows X) _ u,term_realize_irrel R (EmptyRows X) _ w]
  | rel sym ts =>
    cases sym with
    | lt =>
      change @Term.realize language X (structureOf R) _ (Sum.elim v xs) (ts 0) <
          @Term.realize language X (structureOf R) _ (Sum.elim v xs) (ts 1) ↔
        @Term.realize language X (structureOf (EmptyRows X)) _ (Sum.elim v xs) (ts 0) <
          @Term.realize language X (structureOf (EmptyRows X)) _ (Sum.elim v xs) (ts 1)
      rw [term_realize_irrel R (EmptyRows X) _ (ts 0),term_realize_irrel R (EmptyRows X) _ (ts 1)]
    | row _ _ =>
      simp only [erase,BoundedFormula.Realize,false_iff]
      exact not_false
  | imp φ ψ hp hq =>
    simp only [erase,BoundedFormula.realize_imp,hp,hq]
  | all φ ih =>
    simp only [erase,BoundedFormula.realize_all,ih]

/-- The ordinary order reduct of a diagram map; its function is unchanged. -/
noncomputable def forgetFacts {M N : Type*} [LT M] [LT N]
    {R₀ : List M → ℕ → Prop} {R₁ : List N → ℕ → Prop}
    (e : @ElementaryEmbedding language M N (structureOf R₀) (structureOf R₁)) :
    @ElementaryEmbedding language M N (structureOf (EmptyRows M)) (structureOf (EmptyRows N)) := by
  let f := @ElementaryEmbedding.toFun language M N (structureOf R₀) (structureOf R₁) e
  refine @ElementaryEmbedding.mk language M N (structureOf (EmptyRows M))
    (structureOf (EmptyRows N)) f ?_
  intro k φ v
  have h := @ElementaryEmbedding.map_formula language M N
    (structureOf R₀) (structureOf R₁) e _ (erase φ) v
  have pre := realized_erase R₀ φ v (default : Fin 0 → M)
  have post := realized_erase R₁ φ (f ∘ v) (default : Fin 0 → N)
  exact post.symm.trans (h.trans pre)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramLanguage

namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open FirstOrder FirstOrder.Language DiagramLanguage ReflectionCompletion.ShapedFacts

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

abbrev Bare (e c : Ω) :=
  @ElementaryEmbedding language (Point e) (Point c)
    (structureOf (EmptyRows (Point e))) (structureOf (EmptyRows (Point c)))

def bareFn {e c : Ω} (f : Bare e c) : Point e → Point c :=
  @ElementaryEmbedding.toFun language (Point e) (Point c)
    (structureOf (EmptyRows (Point e))) (structureOf (EmptyRows (Point c))) f

/-- The only order-theoretic exclusion used at the beginning of the
construction: a moved image in a capped elementary map cannot be
below the specified first jump target. -/
def NoEarlyJump (top : Ω) : Prop :=
  ∀ (e c : Ω), e < c → c ≤ top → ∀ (f : Bare e c) (x : Point e),
    x.val < (bareFn f x).val → top ≤ (bareFn f x).val

theorem no_fact_before {top c : Ω} (barrier : NoEarlyJump top)
    {xs : List Ω} {l : ℕ} (last : xs.getLast? = some c)
    (smaller : c < top ∨ c = top ∧ l = 1) : ¬ Fact xs l := by
  intro h
  obtain ⟨⟨inc,lp,fit⟩,enough,a,e,ha,he,ec,f,pins⟩ :=
    (fact_iff_candidate last).1 h
  let u := xs.length - 1 - l
  have iu : u < xs.length := by dsimp [u]; omega
  have xu : xs[u] = e := Option.some.inj ((List.getElem?_eq_getElem iu).symm.trans he)
  have az : xs[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have aa := (List.getElem?_eq_some_iff.mp az).2
  have ae : a ≤ e := by
    rcases Nat.eq_zero_or_pos u with zero | positive
    · simpa [zero,aa] using xu.le
    · rw [← aa,← xu]
      exact (List.pairwise_iff_getElem.mp inc 0 u (by omega) iu positive).le
  let p : Point e := ⟨a,ae⟩
  have moved : (@ElementaryEmbedding.toFun language (Point e) (Point c)
      (structureOf (view Fact e (l != 1))) (structureOf (view Fact c (l != 1))) f p).val = xs[l] :=
    pins.row 0 _ _ az (by simp [List.getElem?_eq_getElem fit])
  have ap : a < xs[l] := by
    rw [← aa]
    exact List.pairwise_iff_getElem.mp inc 0 l (by omega) fit lp
  let b : Bare e c := forgetFacts f
  have lim : top ≤ xs[l] := by
    have hc : c ≤ top := smaller.elim le_of_lt (fun eq => eq.1.le)
    have value : (bareFn b p).val = xs[l] := moved
    have move : p.val < (bareFn b p).val := by rw [value]; exact ap
    rw [← value]
    exact barrier e c ec hc b p move
  have all_le : ∀ (i : ℕ) (h : i < xs.length), xs[i]'h ≤ c := by
    intro i hi
    have hc : xs[xs.length-1]'(by omega) = c := by
      have lastAt := last
      rw [List.getLast?_eq_getElem?] at lastAt
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega : xs.length-1 < xs.length)).symm.trans lastAt)
    rcases lt_or_eq_of_le (show i ≤ xs.length - 1 by omega) with lt | rfl
    · rw [← hc]
      exact (List.pairwise_iff_getElem.mp inc _ _ hi (by omega) lt).le
    · exact hc.le
  rcases smaller with lt | ⟨eq,rfl⟩
  · exact not_lt_of_ge lim ((all_le l fit).trans_lt lt)
  · have iLt : 1 < xs.length-1 := by omega
    have hc : xs[xs.length-1]'(by omega) = c := by
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega : xs.length-1 < xs.length)).symm.trans
        (by simpa only [← List.getLast?_eq_getElem?] using last))
    have lt := (List.pairwise_iff_getElem.mp inc 1 (xs.length-1) fit (by omega) iLt)
    rw [hc, eq] at lt
    exact not_lt_of_ge lim lt

/-- Once the pure order jump at the first cap is supplied, the explicit
first step-two fact follows in the actual full recursive system. -/
theorem first_step_two {r m c : Ω} (rm : r < m) (mc : m < c) (barrier : NoEarlyJump c)
    (f : Bare r c) (fixed : ∀ x : Point r, x.val < r → (bareFn f x).val = x.val)
    (cap : (bareFn f ⟨r,le_rfl⟩).val = c) :
    Fact [r,m,c] 2 := by
  have mask {d : Ω} (dc : d ≤ c) : view Fact d true = EmptyRows (Point d) := by
    funext xs l
    apply propext
    constructor
    · intro h
      obtain ⟨fact,screen⟩ := h
      cases last : (xs.map Subtype.val).getLast? with
      | none => unfold Fact at fact; rw [last] at fact; exact fact
      | some t =>
        have inXs : t ∈ xs.map Subtype.val := List.mem_of_getLast? last
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inXs
        rcases screen with strict | ⟨_,one⟩
        · exact no_fact_before barrier last (Or.inl ((strict x hx).trans_le dc)) fact
        · rcases lt_or_eq_of_le (x.prop.trans dc) with lt | eq
          · exact no_fact_before barrier last (Or.inl lt) fact
          · exact no_fact_before barrier last (Or.inr ⟨eq,one⟩) fact
    · exact False.elim
  apply (fact_iff_candidate (by rfl : [r,m,c].getLast? = some c)).2
  change candidate Fact c [r,m,c] 2 true
  refine ⟨⟨by simp [rm,mc,rm.trans mc],by decide,by simp⟩, by simp,
    r,r,rfl,rfl,rm.trans mc,?_⟩
  unfold Witness
  rw [mask ((rm.trans mc).le),mask le_rfl]
  refine ⟨f,fixed,?_,cap⟩
  intro i x y sx sy
  have hi := (List.getElem?_eq_some_iff.mp sy).1
  have i0 : i = 0 := by simp only [List.length_cons,List.length_nil] at hi; omega
  subst i
  have xe : x = ⟨r,le_rfl⟩ := Subtype.ext (Option.some.inj sx).symm
  have ye : y = c := (Option.some.inj sy).symm
  rw [xe,ye]
  exact cap

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.first_step_two
