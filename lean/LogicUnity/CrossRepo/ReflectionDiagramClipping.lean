import LogicUnity.CrossRepo.ReflectionDiagramRecursion

/-! Syntactic restriction of the high view to an earlier named cap.
The extra parameter is used both to restrict universal quantifiers
and to suppress high-step facts ending at the new cap. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.Clipping

open FirstOrder FirstOrder.Language
open DiagramLanguage

variable {Ω : Type*} [LinearOrder Ω]

private abbrev Arg (α : Type*) (n : ℕ) := α ⊕ Fin n
private abbrev Wide (α : Type*) (n : ℕ) := (α ⊕ Unit) ⊕ Fin n

def widened {α : Type*} {n : ℕ} (τ : language.Term (Arg α n)) : language.Term (Wide α n) :=
  τ.relabel (Sum.map Sum.inl id)

private abbrev capTerm {α : Type*} {n : ℕ} : language.Term (Wide α n) :=
  .var (.inl (.inr ()))

private def capGuard {α : Type*} {n k : ℕ} (ts : Fin k → language.Term (Arg α n)) :
    language.BoundedFormula (α ⊕ Unit) n :=
  (List.ofFn (fun i => Relations.boundedFormula₂ Symbol.lt
    (widened (ts i)) capTerm)).foldr (· ⊓ ·) ⊤

/-- Relativize quantifiers to the smaller initial segment and encode
its high-view mask for every higher-step relation. -/
def translate {α : Type*} (high : Bool) :
    ∀ {n}, language.BoundedFormula α n → language.BoundedFormula (α ⊕ Unit) n
  | _, .falsum => .falsum
  | _, .equal u v => .equal (widened u) (widened v)
  | _, .rel (.lt) ts => .rel Symbol.lt (widened ∘ ts)
  | _, .rel (.row k l) ts =>
    if high = true ∧ l = 1 then .rel (.row k l) (widened ∘ ts)
    else .rel (.row k l) (widened ∘ ts) ⊓ capGuard ts
  | _, .imp φ ψ => (translate high φ).imp (translate high ψ)
  | n, .all φ =>
    ((Relations.boundedFormula₂ Symbol.lt capTerm (.var (.inr (Fin.last n)))).not.imp
      (translate high φ)).all

def liftPoint {e : Ω} (t : Point e) (x : Point t.val) : Point e :=
  ⟨x.val,x.prop.trans t.prop⟩

private theorem realize_widened {α : Type*} {n : ℕ}
    (R : Data Ω) (ambient high : Bool) {e : Ω} (t : Point e) (v : α → Point t.val) (xs : Fin n → Point t.val)
    (τ : language.Term (Arg α n)) :
    letI := structureOf (view R e ambient)
    letI := structureOf (view R t.val high)
    (widened τ).realize
      (Sum.elim (Sum.elim (liftPoint t ∘ v) (fun _ => t)) (liftPoint t ∘ xs)) =
      liftPoint t (τ.realize (Sum.elim v xs)) := by
  letI := structureOf (view R e ambient)
  letI := structureOf (view R t.val high)
  cases τ with
  | var a => cases a <;> rfl
  | func f => exact Empty.elim f

private theorem realizes_capGuard {α : Type*} {n k : ℕ}
    (R : Data Ω) (ambient high : Bool) {e : Ω} (t : Point e) (v : α → Point t.val) (xs : Fin n → Point t.val)
    (ts : Fin k → language.Term (Arg α n)) :
    letI := structureOf (view R e ambient)
    letI := structureOf (view R t.val high)
    (capGuard ts).Realize (Sum.elim (liftPoint t ∘ v) (fun _ => t)) (liftPoint t ∘ xs) ↔
      ∀ i, ((ts i).realize (Sum.elim v xs)).val < t.val := by
  letI := structureOf (view R e ambient)
  letI := structureOf (view R t.val high)
  rw [capGuard, BoundedFormula.realize_foldr_inf]
  constructor
  · intro h i
    have mem : Relations.boundedFormula₂ Symbol.lt (widened (ts i)) capTerm ∈
        List.ofFn (fun j => Relations.boundedFormula₂ Symbol.lt (widened (ts j)) capTerm) :=
      List.mem_ofFn.mpr ⟨i,rfl⟩
    have fact := h _ mem
    rw [BoundedFormula.realize_rel₂, realize_widened R ambient high t v xs (ts i)] at fact
    exact fact
  · intro h p mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    rw [BoundedFormula.realize_rel₂, realize_widened R ambient high t v xs (ts i)]
    exact h i

/-- An interior cap can see its new step-one facts even in the old low view. -/
theorem realize_translate_of_room {α : Type*} (R : Data Ω) (ambient high : Bool) {e : Ω} (t : Point e)
    (room : t.val < e ∨ ambient = true) {n : ℕ} (φ : language.BoundedFormula α n)
    (v : α → Point t.val) (xs : Fin n → Point t.val) :
    letI := structureOf (view R e ambient)
    letI := structureOf (view R t.val high)
    (translate high φ).Realize (Sum.elim (liftPoint t ∘ v) (fun _ => t)) (liftPoint t ∘ xs) ↔
      φ.Realize v xs := by
  letI := structureOf (view R e ambient)
  letI := structureOf (view R t.val high)
  induction φ with
  | falsum => rfl
  | equal u w =>
    change _ = _ ↔ _ = _
    rw [realize_widened R ambient high t v xs u,realize_widened R ambient high t v xs w]
    exact ⟨fun h => Subtype.ext (congrArg (fun x : Point e => x.val) h),congrArg (liftPoint t)⟩
  | rel sym ts =>
    cases sym with
    | lt =>
      simp only [translate]
      change (widened (ts 0)).realize _ < (widened (ts 1)).realize _ ↔
        (ts 0).realize _ < (ts 1).realize _
      rw [realize_widened R ambient high t v xs (ts 0),realize_widened R ambient high t v xs (ts 1)]
      rfl
    | row k l =>
      let a i : Point t.val := (ts i).realize (Sum.elim v xs)
      have values i : (widened (ts i)).realize
          (Sum.elim (Sum.elim (liftPoint t ∘ v) (fun _ => t)) (liftPoint t ∘ xs)) =
          liftPoint t (a i) := realize_widened R ambient high t v xs _
      have oldAtom :
          (BoundedFormula.rel (Symbol.row _ l) (widened ∘ ts)).Realize
              (Sum.elim (liftPoint t ∘ v) (fun _ => t)) (liftPoint t ∘ xs) ↔
            R (List.ofFn (Subtype.val ∘ a)) l ∧ ((∀ i, (a i).val < e) ∨ (ambient = true ∧ l = 1)) := by
        change view R e ambient (List.ofFn _) l ↔ _
        have eq : (fun i => (widened (ts i)).realize
            (Sum.elim (Sum.elim (liftPoint t ∘ v) (fun _ => t)) (liftPoint t ∘ xs))) =
            liftPoint t ∘ a := funext values
        simp only [Function.comp_apply]
        rw [eq]
        unfold view
        simp [Function.comp_def,liftPoint,List.map_ofFn, List.mem_ofFn, forall_exists_index]
      have newAtom :
          (BoundedFormula.rel (Symbol.row _ l) ts).Realize v xs ↔
            R (List.ofFn (Subtype.val ∘ a)) l ∧
              ((∀ i, (a i).val < t.val) ∨ (high = true ∧ l = 1)) := by
        change view R t.val high (List.ofFn a) l ↔ _
        unfold view
        simp [List.map_ofFn, List.mem_ofFn, forall_exists_index]
      by_cases one : high = true ∧ l = 1
      · rw [translate, if_pos one, oldAtom,newAtom]
        have oldMask : (∀ i, (a i).val < e) ∨ (ambient = true ∧ l = 1) := by
          rcases room with cut | high
          · exact Or.inl (fun i => (a i).prop.trans_lt cut)
          · exact Or.inr ⟨high,one.2⟩
        exact and_congr_right (fun _ => iff_of_true oldMask (Or.inr one))
      · rw [translate, if_neg one, BoundedFormula.realize_inf,oldAtom,newAtom,
          realizes_capGuard R ambient high]
        simp only [one,or_false]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
          ⟨⟨h.1,Or.inl (fun i => (h.2 i).trans_le t.prop)⟩,h.2⟩⟩
  | imp φ ψ iφ iψ =>
    simp only [translate, BoundedFormula.realize_imp, iφ, iψ]
  | all φ ih =>
    simp only [translate,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,BoundedFormula.realize_rel₂,Term.realize_var,
      Sum.elim_inl,Sum.elim_inr,Fin.snoc_last]
    constructor
    · intro h x
      have good := h (liftPoint t x) (not_lt_of_ge x.prop)
      apply (ih _).1
      rw [Fin.comp_snoc]
      exact good
    · intro h x allowed
      let w : Point t.val := ⟨x.val,le_of_not_gt allowed⟩
      have eq : liftPoint t w = x := Subtype.ext rfl
      have good := (ih (Fin.snoc xs w)).2 (h w)
      simpa only [Fin.comp_snoc,eq] using good

/-- Both the interval cut and the interpretation cut are first-order
definable in the older high view. -/
theorem realize_translate {α : Type*} (R : Data Ω) (high : Bool) {e : Ω} (t : Point e)
    {n : ℕ} (φ : language.BoundedFormula α n)
    (v : α → Point t.val) (xs : Fin n → Point t.val) :
    letI := structureOf (view R e true)
    letI := structureOf (view R t.val high)
    (translate high φ).Realize (Sum.elim (liftPoint t ∘ v) (fun _ => t)) (liftPoint t ∘ xs) ↔
      φ.Realize v xs :=
  realize_translate_of_room R true high t (Or.inr rfl) φ v xs

/-- Elementary maps of diagrams preserve the actual carrier order. -/
theorem map_lt {R : Data Ω} {e c : Ω} {high : Bool} (f : Map R e c high)
    (x y : Point e) : (f.fn x).val < (f.fn y).val ↔ x.val < y.val := by
  letI : language.Structure (Point e) := structureOf (view R e high)
  letI : language.Structure (Point c) := structureOf (view R c high)
  let v (q : Bool) := if q then y else x
  have h := f.map_formula (orderFormula false true) v
  rw [realize_order (view R c high), realize_order (view R e high)] at h
  exact h

def cutFn {R : Data Ω} {e c : Ω} {ambient : Bool} (f : Map R e c ambient) (t : Point e)
    (x : Point t.val) : Point (f.fn t).val :=
  ⟨(f.fn (liftPoint t x)).val, by
    rcases lt_or_eq_of_le x.prop with left | right
    · exact ((map_lt f (liftPoint t x) t).2 left).le
    · have eq : liftPoint t x = t := Subtype.ext right
      rw [eq]
      exact le_rfl⟩

/-- Either old view restricts to either new view at interior points.
At the old cap the high mode is required. -/
noncomputable def restrictView_of_room {R : Data Ω} {e c : Ω} {ambient : Bool}
    (f : Map R e c ambient) (t : Point e) (room : t.val < e ∨ ambient = true) (high : Bool) : Map R t.val (f.fn t).val high := by
  letI : language.Structure (Point e) := structureOf (view R e ambient)
  letI : language.Structure (Point c) := structureOf (view R c ambient)
  letI : language.Structure (Point t.val) := structureOf (view R t.val high)
  letI : language.Structure (Point (f.fn t).val) := structureOf (view R (f.fn t).val high)
  refine ⟨cutFn f t,?_⟩
  intro n φ xs
  let src := Sum.elim (liftPoint t ∘ xs) (fun _ : Unit => t)
  let dst := Sum.elim (liftPoint (f.fn t) ∘ (cutFn f t ∘ xs)) (fun _ : Unit => f.fn t)
  have assn : f.fn ∘ src = dst := by
    funext i
    cases i <;> rfl
  have transport := f.map_formula (translate high φ) src
  change Formula.Realize (translate high φ) (f.fn ∘ src) ↔
    Formula.Realize (translate high φ) src at transport
  rw [assn] at transport
  have src_result : Formula.Realize (translate high φ) src ↔ φ.Realize xs := by
    have eq : liftPoint t ∘ (default : Fin 0 → Point t.val) = default := Unique.eq_default _
    simpa only [Formula.Realize,src,eq] using
      (realize_translate_of_room R ambient high t room φ xs (default : Fin 0 → Point t.val))
  have roomDst : (f.fn t).val < c ∨ ambient = true := by
    rcases room with ht | mode
    · exact Or.inl (((map_lt f t ⟨e,le_rfl⟩).2 ht).trans_le (f.fn ⟨e,le_rfl⟩).prop)
    · exact Or.inr mode
  have dst_result : Formula.Realize (translate high φ) dst ↔ φ.Realize (cutFn f t ∘ xs) := by
    have eq : liftPoint (f.fn t) ∘ (default : Fin 0 → Point (f.fn t).val) = default :=
      Unique.eq_default _
    simpa only [Formula.Realize,dst,eq,Function.comp_assoc] using
      (realize_translate_of_room R ambient high (f.fn t) roomDst φ (cutFn f t ∘ xs) (default : Fin 0 → Point (f.fn t).val))
  exact dst_result.symm.trans (transport.trans src_result)

/-- An old high view can be restricted also at its own cap. -/
noncomputable def restrictView {R : Data Ω} {e c : Ω} (f : Map R e c true)
    (t : Point e) (high : Bool) : Map R t.val (f.fn t).val high :=
  restrictView_of_room f t (Or.inr rfl) high

@[simp] theorem restrictView_apply {R : Data Ω} {e c : Ω} (f : Map R e c true)
    (t : Point e) (high : Bool) (x : Point t.val) :
    (Map.fn (restrictView f t high) x).val = (f.fn (liftPoint t x)).val := rfl

/-- The strict high-to-high clip used in a completion request. -/
noncomputable abbrev restrictHigh {R : Data Ω} {e c : Ω} (f : Map R e c true)
    (t : Point e) (_ : t.val < e) (_ : (f.fn t).val < c) :
    Map R t.val (f.fn t).val true := restrictView f t true

@[simp] theorem restrictHigh_apply {R : Data Ω} {e c : Ω} (f : Map R e c true)
    (t : Point e) (te : t.val < e) (tc : (f.fn t).val < c) (x : Point t.val) :
    (Map.fn (restrictHigh f t te tc) x).val = (f.fn (liftPoint t x)).val := rfl

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.Clipping

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.Clipping.realize_translate

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.Clipping.restrictHigh

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.Clipping.restrictView
