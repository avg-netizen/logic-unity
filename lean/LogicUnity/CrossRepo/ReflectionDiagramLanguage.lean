import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Data.List.OfFn
import LogicUnity.CrossRepo.ReflectionShapedFacts

/-! A first-order language for ordinal diagrams. The finite positive
diagram used in reflection can be moved all at once by elementarity,
with arbitrary previously designated pins. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramLanguage

open FirstOrder FirstOrder.Language

inductive Symbol : ℕ → Type
  | lt : Symbol 2
  | row (n l : ℕ) : Symbol n

abbrev language : Language :=
  ⟨fun _ => Empty, Symbol⟩

/-- Both views use the same language; only the relation at the
distinguished cap changes. -/
@[reducible] def structureOf {X : Type*} [LT X] (R : List X → ℕ → Prop) : language.Structure X where
  funMap f _ := Empty.elim f
  RelMap s x := match s with
    | .lt => x 0 < x 1
    | .row _ l => R (List.ofFn x) l

def orderFormula {α : Type*} (x y : α) : language.Formula α :=
  Relations.formula₂ Symbol.lt (.var x) (.var y)

def rowFormula {α : Type*} (xs : List α) (l : ℕ) : language.Formula α :=
  Relations.formula (Symbol.row xs.length l) (fun i => .var (xs.get i))

theorem realize_order {X α : Type*} [LT X] (R : List X → ℕ → Prop)
    (v : α → X) (x y : α) :
    letI := structureOf R
    (orderFormula x y).Realize v ↔ v x < v y := by
  letI := structureOf R
  unfold orderFormula
  rw [Formula.realize_rel₂]
  rfl

theorem realize_row {X α : Type*} [LT X] (R : List X → ℕ → Prop)
    (v : α → X) (xs : List α) (l : ℕ) :
    letI := structureOf R
    (rowFormula xs l).Realize v ↔ R (xs.map v) l := by
  letI := structureOf R
  unfold rowFormula
  rw [Formula.realize_rel]
  change R (List.ofFn (v ∘ xs.get)) l ↔ R (xs.map v) l
  rw [← List.map_ofFn, List.ofFn_get]

private theorem realize_finite_conj {L : Language} {X α : Type*} [L.Structure X]
    (fs : List (L.Formula α)) (v : α → X) :
    (fs.foldr (· ⊓ ·) ⊤).Realize v ↔ ∀ p ∈ fs, p.Realize v :=
  BoundedFormula.realize_foldr_inf fs v default

/-- The elementary pullback of one finite conjunction, all pins treated
as free parameters rather than by separate one-point tests. -/
theorem pullback {L : Language} {M N α β : Type*}
    [L.Structure M] [L.Structure N] [Finite β]
    (e : M ↪ₑ[L] N) (fs : List (L.Formula (α ⊕ β))) (s : α → M) (t : β → N)
    (ht : ∀ p ∈ fs, p.Realize (Sum.elim (e ∘ s) t)) :
    ∃ u : β → M, ∀ p ∈ fs, p.Realize (Sum.elim s u) := by
  let diag : L.Formula (α ⊕ β) := fs.foldr (· ⊓ ·) ⊤
  have t₀ : (diag.iExs β).Realize (e ∘ s) :=
    Formula.realize_iExs.2 ⟨t,(realize_finite_conj fs _).2 ht⟩
  obtain ⟨u,hu⟩ := Formula.realize_iExs.1 ((e.map_formula (diag.iExs β) s).1 t₀)
  exact ⟨u,(realize_finite_conj fs _).1 hu⟩

/-- Reflect a finite family of row facts, the full order of the marked
points, and a partial pin map in one elementary pullback. -/
theorem reflect_diagram {M N β : Type*} [LT M] [LT N] [Finite β]
    (R₀ : List M → ℕ → Prop) (R₁ : List N → ℕ → Prop)
    (e : @ElementaryEmbedding language M N (structureOf R₀) (structureOf R₁))
    (v : β → N) (pin : β → Option M) (rows : List (List β × ℕ))
    (pins_ok : ∀ i p, pin i = some p → v i = (@ElementaryEmbedding.toFun language M N (structureOf R₀) (structureOf R₁) e) p)
    (rows_ok : ∀ r ∈ rows, R₁ (r.1.map v) r.2) :
    ∃ h : β → M, (∀ i j, v i < v j → h i < h j) ∧
      (∀ i p, pin i = some p → h i = p) ∧
      ∀ r ∈ rows, R₀ (r.1.map h) r.2 := by
  classical
  letI : language.Structure M := structureOf R₀
  letI : language.Structure N := structureOf R₁
  letI : Fintype β := Fintype.ofFinite β
  let src (m : M) : M := m
  let witnessVar : β → M ⊕ β := Sum.inr
  let pinForm (i : β) (p : M) : language.Formula (M ⊕ β) :=
    Term.equal (.var (witnessVar i)) (.var (Sum.inl p))
  let pins := (Finset.univ.toList : List β).filterMap (fun i => (pin i).map (pinForm i))
  let orderRel : Finset (β × β) := Finset.univ.filter (fun ij => v ij.1 < v ij.2)
  let order := orderRel.toList.map (fun ij => orderFormula (witnessVar ij.1) (witnessVar ij.2))
  let rr := rows.map (fun r => rowFormula (r.1.map witnessVar) r.2)
  have good : ∀ f ∈ pins ++ order ++ rr, f.Realize (Sum.elim (e ∘ src) v) := by
    intro f hf
    simp only [List.mem_append] at hf
    rcases hf with (hp | ho) | hr
    · obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hp
      cases eq : pin i with
      | none => simp [eq] at hi
      | some p =>
        simp only [eq, Option.map_some, Option.some.injEq] at hi
        rw [← hi]
        exact pins_ok i p eq
    · obtain ⟨ij,ok,rfl⟩ := List.mem_map.mp ho
      have lt : v ij.1 < v ij.2 := (Finset.mem_filter.mp (Finset.mem_toList.mp ok)).2
      exact (realize_order R₁ _ _ _).2 lt
    · change f ∈ rows.map _ at hr
      obtain ⟨r,hr₀,rfl⟩ := List.mem_map.mp hr
      apply (realize_row R₁ _ _ _).2
      simpa only [List.map_map, Function.comp_def, witnessVar, Sum.elim_inr] using rows_ok r hr₀
  obtain ⟨u,keep⟩ := pullback e (pins ++ order ++ rr) src v good
  refine ⟨u,?_,?_,?_⟩
  · intro i j lt
    have hit : (i,j) ∈ orderRel := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩
    have inList : orderFormula (witnessVar i) (witnessVar j) ∈ order :=
      List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr hit,rfl⟩
    exact (realize_order R₀ _ _ _).1 (keep (orderFormula (witnessVar i) (witnessVar j)) (by simp [inList]))
  · intro i p eq
    have hit : pinForm i p ∈ pins := List.mem_filterMap.mpr ⟨i,by simp,by simp [eq]⟩
    exact keep (pinForm i p) (by simp [hit])
  · intro r hr
    have hit : rowFormula (r.1.map witnessVar) r.2 ∈ rr := List.mem_map.mpr ⟨r,hr,rfl⟩
    have out := (realize_row R₀ _ _ _).1 (keep (rowFormula (r.1.map witnessVar) r.2) (by simp [hit]))
    simpa only [List.map_map, Function.comp_def, witnessVar, Sum.elim_inr] using out

/-- Every word of the requested finite length, including repeated letters. -/
private noncomputable def words (β : Type*) [Fintype β] : ℕ → List (List β)
  | 0 => [] :: []
  | n + 1 => Finset.univ.toList.flatMap (fun b => (words β n).map (b :: ·))

private theorem word_mem {β : Type*} [Fintype β] (p : List β) : p ∈ words β p.length := by
  induction p with
  | nil => simp [words]
  | cons x xs ih =>
    exact List.mem_flatMap.mpr ⟨x,by simp,List.mem_map.mpr ⟨xs,ih,rfl⟩⟩

/-- Strict shape makes the set of positive constraints on a finite
test itself finite. The pullback fixes every tested point already in
the range of the elementary map, not just a supplied list of pins. -/
theorem reflect_shaped_diagram {M N β : Type*} [LT M] [LinearOrder N] [Finite β]
    (R₀ : List M → ℕ → Prop) (R₁ : List N → ℕ → Prop)
    (e : @ElementaryEmbedding language M N (structureOf R₀) (structureOf R₁))
    (v : β → N)
    (shape : ∀ zs l, R₁ zs l → (zs.Pairwise (· < ·) ∧ l < zs.length)) :
    ∃ h : β → M, (∀ i j, v i < v j → h i < h j) ∧
      (∀ i p, v i = (@ElementaryEmbedding.toFun language M N (structureOf R₀) (structureOf R₁) e) p →
        h i = p) ∧
      ∀ (zs : List β) l, R₁ (zs.map v) l → R₀ (zs.map h) l := by
  classical
  letI : language.Structure M := structureOf R₀
  letI : language.Structure N := structureOf R₁
  letI : Fintype β := Fintype.ofFinite β
  let allRows : List (List β × ℕ) := (List.range (Fintype.card β + 1)).flatMap
    (fun n => (words β n).flatMap (fun zs => (List.range n).map (fun l => (zs,l))))
  let rightRows := allRows.filter (fun r => decide (R₁ (r.1.map v) r.2))
  let pin (x : β) : Option M :=
    if exists_p : ∃ p : M, v x = e p then some (Classical.choose exists_p) else none
  have pin_sound (i : β) (p : M) (eq : pin i = some p) : v i = e p := by
    unfold pin at eq
    split_ifs at eq with has
    · rw [← Option.some.inj eq]
      exact Classical.choose_spec has
  have pin_complete (i : β) (p : M) (eq : v i = e p) : pin i = some p := by
    unfold pin
    rw [dif_pos ⟨p,eq⟩]
    congr 1
    apply e.injective
    exact (Classical.choose_spec (⟨p,eq⟩ : ∃ p : M, v i = e p)).symm.trans eq
  obtain ⟨h,ho,hp,hr⟩ := reflect_diagram R₀ R₁ e v pin rightRows pin_sound (by
    intro r hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2)
  refine ⟨h,ho,fun i p eq => hp i p (pin_complete i p eq),?_⟩
  intro zs l hz
  obtain ⟨hs,hl⟩ := shape _ _ hz
  have nodup := List.Nodup.of_map v hs.nodup
  have card : zs.length ≤ Fintype.card β := by
    rw [← List.toFinset_card_of_nodup nodup]
    exact Finset.card_le_univ _
  have fit : l < zs.length := by simpa only [List.length_map] using hl
  have inAll : (zs,l) ∈ allRows :=
    List.mem_flatMap.mpr ⟨zs.length,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨zs,word_mem zs,List.mem_map.mpr ⟨l,List.mem_range.mpr fit,rfl⟩⟩⟩
  exact hr (zs,l) (List.mem_filter.mpr ⟨inAll,decide_eq_true hz⟩)

/-- Forward transport of a row in the same first-order language. -/
theorem map_row_iff {M N : Type*} [LT M] [LT N]
    (R₀ : List M → ℕ → Prop) (R₁ : List N → ℕ → Prop)
    (e : @ElementaryEmbedding language M N (structureOf R₀) (structureOf R₁))
    (xs : List M) (l : ℕ) :
    R₁ (xs.map (@ElementaryEmbedding.toFun language M N (structureOf R₀) (structureOf R₁) e)) l
      ↔ R₀ xs l := by
  letI : language.Structure M := structureOf R₀
  letI : language.Structure N := structureOf R₁
  have transfer := e.map_formula (rowFormula xs l) id
  rw [realize_row R₁,realize_row R₀,List.map_id] at transfer
  exact transfer

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramLanguage

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramLanguage.reflect_diagram

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramLanguage.reflect_shaped_diagram
