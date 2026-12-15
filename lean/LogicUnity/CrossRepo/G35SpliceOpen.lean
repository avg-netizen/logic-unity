import LogicUnity.CrossRepo.G35SpliceRegion
import LogicUnity.CrossRepo.ReflectionDiagramClipping

/-! G35 limit splices, open form.

The union of a coherent family at a new limit cap is a map between the
*open* canonical diagrams on `Iio e` and `Iio c`. Such a map, if
elementary in the plain row-and-order language (a fortiori in the
language expanded by the step-one cap colours), restricts at every
point `t<e` to an elementary map of closed clips in either mask. With
`G35SpliceRegion` this excludes every open splice whose first moved
image lies below `edge`. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.G35SpliceOpen

open FirstOrder FirstOrder.Language
open DiagramLanguage

section General

variable {Ω : Type*} [LinearOrder Ω]

abbrev OPoint (e : Ω) := Set.Iio e

/-- The open diagram: every row below the cap, no mask. -/
def openView (R : Data Ω) (e : Ω) : Data (OPoint e) :=
  fun xs l => R (xs.map Subtype.val) l

abbrev OpenMap (R : Data Ω) (e c : Ω) :=
  @FirstOrder.Language.ElementaryEmbedding DiagramLanguage.language
    (OPoint e) (OPoint c) (DiagramLanguage.structureOf (openView R e))
    (DiagramLanguage.structureOf (openView R c))

def OpenMap.fn {R : Data Ω} {e c : Ω} (f : OpenMap R e c) : OPoint e → OPoint c :=
  @FirstOrder.Language.ElementaryEmbedding.toFun DiagramLanguage.language (OPoint e) (OPoint c)
    (DiagramLanguage.structureOf (openView R e)) (DiagramLanguage.structureOf (openView R c)) f

abbrev Arg (α : Type*) (n : ℕ) := α ⊕ Fin n
abbrev Wide (α : Type*) (n : ℕ) := (α ⊕ Unit) ⊕ Fin n

def widened {α : Type*} {n : ℕ} (τ : language.Term (Arg α n)) : language.Term (Wide α n) :=
  τ.relabel (Sum.map Sum.inl id)

abbrev capTerm {α : Type*} {n : ℕ} : language.Term (Wide α n) :=
  .var (.inl (.inr ()))

def capGuard {α : Type*} {n k : ℕ} (ts : Fin k → language.Term (Arg α n)) :
    language.BoundedFormula (α ⊕ Unit) n :=
  (List.ofFn (fun i => Relations.boundedFormula₂ Symbol.lt
    (widened (ts i)) capTerm)).foldr (· ⊓ ·) ⊤

/-- Relativize quantifiers to the closed clip below the named point and
encode the clip's mask for every row. -/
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

def liftOpen {e : Ω} (t : OPoint e) (x : Point t.val) : OPoint e :=
  ⟨x.val,lt_of_le_of_lt x.prop t.prop⟩

theorem realize_widened {α : Type*} {n : ℕ}
    (R : Data Ω) (high : Bool) {e : Ω} (t : OPoint e) (v : α → Point t.val)
    (xs : Fin n → Point t.val) (τ : language.Term (Arg α n)) :
    letI := structureOf (openView R e)
    letI := structureOf (view R t.val high)
    (widened τ).realize
      (Sum.elim (Sum.elim (liftOpen t ∘ v) (fun _ => t)) (liftOpen t ∘ xs)) =
      liftOpen t (τ.realize (Sum.elim v xs)) := by
  letI := structureOf (openView R e)
  letI := structureOf (view R t.val high)
  cases τ with
  | var a => cases a <;> rfl
  | func f => exact Empty.elim f

theorem realizes_capGuard {α : Type*} {n k : ℕ}
    (R : Data Ω) (high : Bool) {e : Ω} (t : OPoint e) (v : α → Point t.val)
    (xs : Fin n → Point t.val) (ts : Fin k → language.Term (Arg α n)) :
    letI := structureOf (openView R e)
    letI := structureOf (view R t.val high)
    (capGuard ts).Realize (Sum.elim (liftOpen t ∘ v) (fun _ => t)) (liftOpen t ∘ xs) ↔
      ∀ i, ((ts i).realize (Sum.elim v xs)).val < t.val := by
  letI := structureOf (openView R e)
  letI := structureOf (view R t.val high)
  rw [capGuard, BoundedFormula.realize_foldr_inf]
  constructor
  · intro h i
    have mem : Relations.boundedFormula₂ Symbol.lt (widened (ts i)) capTerm ∈
        List.ofFn (fun j => Relations.boundedFormula₂ Symbol.lt (widened (ts j)) capTerm) :=
      List.mem_ofFn.mpr ⟨i,rfl⟩
    have fact := h _ mem
    rw [BoundedFormula.realize_rel₂, realize_widened R high t v xs (ts i)] at fact
    exact fact
  · intro h p mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    rw [BoundedFormula.realize_rel₂, realize_widened R high t v xs (ts i)]
    exact h i

/-- Each closed clip, in either mask, is first-order definable in the
open diagram from its cap as a parameter. -/
theorem realize_translate {α : Type*} (R : Data Ω) (high : Bool) {e : Ω} (t : OPoint e)
    {n : ℕ} (φ : language.BoundedFormula α n)
    (v : α → Point t.val) (xs : Fin n → Point t.val) :
    letI := structureOf (openView R e)
    letI := structureOf (view R t.val high)
    (translate high φ).Realize (Sum.elim (liftOpen t ∘ v) (fun _ => t)) (liftOpen t ∘ xs) ↔
      φ.Realize v xs := by
  letI := structureOf (openView R e)
  letI := structureOf (view R t.val high)
  induction φ with
  | falsum => rfl
  | equal u w =>
    change _ = _ ↔ _ = _
    rw [realize_widened R high t v xs u,realize_widened R high t v xs w]
    exact ⟨fun h => Subtype.ext (congrArg (fun x : OPoint e => x.val) h),congrArg (liftOpen t)⟩
  | rel sym ts =>
    cases sym with
    | lt =>
      simp only [translate]
      change (widened (ts 0)).realize _ < (widened (ts 1)).realize _ ↔
        (ts 0).realize _ < (ts 1).realize _
      rw [realize_widened R high t v xs (ts 0),realize_widened R high t v xs (ts 1)]
      rfl
    | row k l =>
      let a i : Point t.val := (ts i).realize (Sum.elim v xs)
      have values i : (widened (ts i)).realize
          (Sum.elim (Sum.elim (liftOpen t ∘ v) (fun _ => t)) (liftOpen t ∘ xs)) =
          liftOpen t (a i) := realize_widened R high t v xs _
      have oldAtom :
          (BoundedFormula.rel (Symbol.row _ l) (widened ∘ ts)).Realize
              (Sum.elim (liftOpen t ∘ v) (fun _ => t)) (liftOpen t ∘ xs) ↔
            R (List.ofFn (Subtype.val ∘ a)) l := by
        change openView R e (List.ofFn _) l ↔ _
        have eq : (fun i => (widened (ts i)).realize
            (Sum.elim (Sum.elim (liftOpen t ∘ v) (fun _ => t)) (liftOpen t ∘ xs))) =
            liftOpen t ∘ a := funext values
        simp only [Function.comp_apply]
        rw [eq]
        unfold openView
        simp [Function.comp_def,liftOpen,List.map_ofFn]
      have newAtom :
          (BoundedFormula.rel (Symbol.row _ l) ts).Realize v xs ↔
            R (List.ofFn (Subtype.val ∘ a)) l ∧
              ((∀ i, (a i).val < t.val) ∨ (high = true ∧ l = 1)) := by
        change view R t.val high (List.ofFn a) l ↔ _
        unfold view
        simp [List.map_ofFn, List.mem_ofFn, forall_exists_index]
      by_cases one : high = true ∧ l = 1
      · rw [translate, if_pos one, oldAtom,newAtom]
        exact ⟨fun h => ⟨h,Or.inr one⟩,fun h => h.1⟩
      · rw [translate, if_neg one, BoundedFormula.realize_inf,oldAtom,newAtom,
          realizes_capGuard R high]
        exact ⟨fun h => ⟨h.1,Or.inl h.2⟩,fun h => ⟨h.1,h.2.resolve_right one⟩⟩
  | imp φ ψ iφ iψ =>
    simp only [translate, BoundedFormula.realize_imp, iφ, iψ]
  | all φ ih =>
    simp only [translate,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,BoundedFormula.realize_rel₂,Term.realize_var,
      Sum.elim_inl,Sum.elim_inr,Fin.snoc_last]
    constructor
    · intro h x
      have good := h (liftOpen t x) (not_lt_of_ge x.prop)
      apply (ih _).1
      rw [Fin.comp_snoc]
      exact good
    · intro h x allowed
      let w : Point t.val := ⟨x.val,le_of_not_gt allowed⟩
      have eq : liftOpen t w = x := Subtype.ext rfl
      have good := (ih (Fin.snoc xs w)).2 (h w)
      simpa only [Fin.comp_snoc,eq] using good

/-- Elementary maps of open diagrams preserve the carrier order. -/
theorem open_map_lt {R : Data Ω} {e c : Ω} (f : OpenMap R e c)
    (x y : OPoint e) : (f.fn x).val < (f.fn y).val ↔ x.val < y.val := by
  letI : language.Structure (OPoint e) := structureOf (openView R e)
  letI : language.Structure (OPoint c) := structureOf (openView R c)
  let v (q : Bool) := if q then y else x
  have h := f.map_formula (orderFormula false true) v
  rw [realize_order (openView R c), realize_order (openView R e)] at h
  exact h

def cutOpen {R : Data Ω} {e c : Ω} (f : OpenMap R e c) (t : OPoint e)
    (x : Point t.val) : Point (f.fn t).val :=
  ⟨(f.fn (liftOpen t x)).val, by
    rcases lt_or_eq_of_le x.prop with left | right
    · exact ((open_map_lt f (liftOpen t x) t).2 left).le
    · have eq : liftOpen t x = t := Subtype.ext right
      rw [eq]
      exact le_rfl⟩

/-- An elementary map of open diagrams restricts, at every point of its
source, to an elementary map of closed clips in either mask. -/
noncomputable def restrictOpen {R : Data Ω} {e c : Ω} (f : OpenMap R e c) (t : OPoint e)
    (high : Bool) : Map R t.val (f.fn t).val high := by
  letI : language.Structure (OPoint e) := structureOf (openView R e)
  letI : language.Structure (OPoint c) := structureOf (openView R c)
  letI : language.Structure (Point t.val) := structureOf (view R t.val high)
  letI : language.Structure (Point (f.fn t).val) := structureOf (view R (f.fn t).val high)
  refine ⟨cutOpen f t,?_⟩
  intro n φ xs
  let src := Sum.elim (liftOpen t ∘ xs) (fun _ : Unit => t)
  let dst := Sum.elim (liftOpen (f.fn t) ∘ (cutOpen f t ∘ xs)) (fun _ : Unit => f.fn t)
  have assn : f.fn ∘ src = dst := by
    funext i
    cases i <;> rfl
  have transport := f.map_formula (translate high φ) src
  change Formula.Realize (translate high φ) (f.fn ∘ src) ↔
    Formula.Realize (translate high φ) src at transport
  rw [assn] at transport
  have src_result : Formula.Realize (translate high φ) src ↔ φ.Realize xs := by
    have eq : liftOpen t ∘ (default : Fin 0 → Point t.val) = default := Unique.eq_default _
    simpa only [Formula.Realize,src,eq] using
      (realize_translate R high t φ xs (default : Fin 0 → Point t.val))
  have dst_result : Formula.Realize (translate high φ) dst ↔ φ.Realize (cutOpen f t ∘ xs) := by
    have eq : liftOpen (f.fn t) ∘ (default : Fin 0 → Point (f.fn t).val) = default :=
      Unique.eq_default _
    simpa only [Formula.Realize,dst,eq,Function.comp_assoc] using
      (realize_translate R high (f.fn t) φ (cutOpen f t ∘ xs)
        (default : Fin 0 → Point (f.fn t).val))
  exact dst_result.symm.trans (transport.trans src_result)

@[simp] theorem restrictOpen_apply {R : Data Ω} {e c : Ω} (f : OpenMap R e c)
    (t : OPoint e) (high : Bool) (x : Point t.val) :
    (Map.fn (restrictOpen f t high) x).val = (f.fn (liftOpen t x)).val := rfl

end General

open G35SpliceRegion (edge)

abbrev O := Ordinal.{0}

/-- Open no-go. An elementary map between open canonical diagrams that
fixes below `a` and moves `a`, with `a+1` still in the source, sends `a`
at or beyond `edge`. No hypothesis on the target cap. -/
theorem open_moving_first_image_above {e c a : O} (f : OpenMap Fact e c) (a1 : a+1<e)
    (fixed : ∀ x : OPoint e, x.val<a → (f.fn x).val=x.val)
    (move : a<(f.fn ⟨a,(lt_add_one a).trans a1⟩).val) :
    edge ≤ (f.fn ⟨a,(lt_add_one a).trans a1⟩).val := by
  let t : OPoint e := ⟨a+1,a1⟩
  let g : Map Fact (a+1) (f.fn t).val true := restrictOpen f t true
  have fx : ∀ x : Point (a+1), x.val<a → (g.fn x).val=x.val :=
    fun x h => fixed (liftOpen t x) h
  have mv : a<(g.fn ⟨a,(lt_add_one a).le⟩).val := move
  exact G35SpliceRegion.moving_first_image_above rfl (lt_add_one a) g fx mv

/-- Region-free form. Every moving elementary map of open diagrams
carries the balanced four-pin nonterminal row at its first image, so
its first image `b` has `b+1` a moving roof. -/
theorem open_balanced_clip {e c a : O} (f : OpenMap Fact e c) (a1 : a+1<e)
    (fixed : ∀ x : OPoint e, x.val<a → (f.fn x).val=x.val)
    (move : a<(f.fn ⟨a,(lt_add_one a).trans a1⟩).val) :
    ∃ b, b=(f.fn ⟨a,(lt_add_one a).trans a1⟩).val ∧ a+1<b ∧ Fact [a,a+1,b,b+1] 2 := by
  let t : OPoint e := ⟨a+1,a1⟩
  let g : Map Fact (a+1) (f.fn t).val true := restrictOpen f t true
  have fx : ∀ x : Point (a+1), x.val<a → (g.fn x).val=x.val :=
    fun x h => fixed (liftOpen t x) h
  have mv : a<(g.fn ⟨a,(lt_add_one a).le⟩).val := move
  exact CriticalClip.balanced_clip (lt_add_one a) g fx mv

/-- No coherent limit splice below `edge`: if the union map of open
diagrams fixes below `a` and sends `a` to the new source cap `e` (the
shared pin), then `edge ≤ e`. -/
theorem open_splice_cap_above {e c a : O} (f : OpenMap Fact e c) (a1 : a+1<e)
    (fixed : ∀ x : OPoint e, x.val<a → (f.fn x).val=x.val)
    (hit : (f.fn ⟨a,(lt_add_one a).trans a1⟩).val=e) : edge ≤ e := by
  have h := open_moving_first_image_above f a1 fixed
    (hit.symm ▸ (lt_add_one a).trans a1)
  rwa [hit] at h

/-- Limit-cap form: at a limit cap the side condition `a+1<e` is free. -/
theorem open_splice_limit_cap_above {e c a : O} (lim : Order.IsSuccLimit e) (ae : a<e)
    (f : OpenMap Fact e c)
    (fixed : ∀ x : OPoint e, x.val<a → (f.fn x).val=x.val)
    (hit : (f.fn ⟨a,ae⟩).val=e) : edge ≤ e := by
  have a1 : a+1<e := by
    simpa only [Order.succ_eq_add_one] using lim.isSuccPrelimit.succ_lt ae
  exact open_splice_cap_above f a1 fixed hit

#print axioms realize_translate
#print axioms restrictOpen
#print axioms open_moving_first_image_above
#print axioms open_balanced_clip
#print axioms open_splice_cap_above
#print axioms open_splice_limit_cap_above

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.G35SpliceOpen
