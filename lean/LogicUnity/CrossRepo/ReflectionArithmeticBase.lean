import LogicUnity.CrossRepo.ReflectionDiagramFirstCore
import Mathlib.SetTheory.Ordinal.Principal

/-! Adding ordinal addition is a genuine change of base structure,
not an extra archive guard. Use the otherwise unused step-zero
ternary symbol for the addition graph. It is never capped/masked. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ArithmeticBase

open FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType Ordinal

def expand {c : Ordinal.{0}} (R : Data (Point c)) : Data (Point c)
  | [x,y,z], 0 => x.val + y.val = z.val
  | xs, l => R xs l

abbrev ArithMap {e c : Ordinal.{0}} (R : Data (Point e)) (S : Data (Point c)) :=
  @ElementaryEmbedding language (Point e) (Point c)
    (structureOf (expand R)) (structureOf (expand S))

def ArithMap.fn {e c : Ordinal.{0}} {R : Data (Point e)} {S : Data (Point c)}
    (f : ArithMap R S) : Point e → Point c :=
  @ElementaryEmbedding.toFun language (Point e) (Point c)
    (structureOf (expand R)) (structureOf (expand S)) f

private abbrev decomposition : language.BoundedFormula Empty 1 :=
  (((BoundedFormula.rel Symbol.lt ![.var (.inr 1),.var (.inr 0)]) ⊓
    (BoundedFormula.rel Symbol.lt ![.var (.inr 2),.var (.inr 0)])) ⊓
    (BoundedFormula.rel (Symbol.row 3 0) ![.var (.inr 1),.var (.inr 2),.var (.inr 0)])).ex.ex

private theorem decomposition_iff {c : Ordinal.{0}} (R : Data (Point c)) (u : Point c) :
    @Holds language Empty (Point c) (structureOf (expand R)) decomposition Empty.elim u ↔
      ¬ IsPrincipal (· + ·) u.val := by
  letI : language.Structure (Point c) := structureOf (expand R)
  unfold Holds
  simp only [BoundedFormula.realize_ex]
  constructor
  · rintro ⟨x,y,h⟩ H
    simp only [BoundedFormula.realize_inf] at h
    change (x.val < u.val ∧ y.val < u.val) ∧ x.val+y.val=u.val at h
    exact (H h.1.1 h.1.2).ne h.2
  · intro h
    obtain ⟨x,hx,y,hy,eq⟩ := exists_lt_add_of_not_isPrincipal_add h
    let X : Point c := ⟨x,hx.le.trans u.prop⟩
    let Y : Point c := ⟨y,hy.le.trans u.prop⟩
    refine ⟨X,Y,?_⟩
    simp only [BoundedFormula.realize_inf]
    change (x<u.val ∧ y<u.val) ∧ x+y=u.val
    exact ⟨⟨hx,hy⟩,eq⟩

/-- Additively principal points are invariant under elementary maps,
regardless of what the other row predicates say. -/
theorem principal_iff {e c : Ordinal.{0}} {R : Data (Point e)} {S : Data (Point c)}
    (f : ArithMap R S) (u : Point e) :
    IsPrincipal (· + ·) (f.fn u).val ↔ IsPrincipal (· + ·) u.val := by
  letI : language.Structure (Point e) := structureOf (expand R)
  letI : language.Structure (Point c) := structureOf (expand S)
  have he : f ∘ (Empty.elim : Empty → Point e) = (Empty.elim : Empty → Point c) :=
    funext (fun x => nomatch x)
  have H := @ElementaryEmbedding.map_boundedFormula language _ _ (structureOf (expand R))
    (structureOf (expand S)) f _ _ decomposition Empty.elim (fun _ => u)
  change Holds decomposition (f ∘ Empty.elim) (f.fn u) ↔ Holds decomposition Empty.elim u at H
  rw [he] at H
  exact not_iff_not.mp ((decomposition_iff S _).symm.trans (H.trans (decomposition_iff R _)))

private theorem maps_sum {e c : Ordinal.{0}} {R : Data (Point e)} {S : Data (Point c)}
    (f : ArithMap R S) (x y z : Point e) (sum : x.val+y.val=z.val) :
    (f.fn x).val+(f.fn y).val=(f.fn z).val := by
  let v : Fin 3 → Point e := ![x,y,z]
  let p : language.Formula (Fin 3) := rowFormula [0,1,2] 0
  have h : @Formula.Realize language (Point e) (structureOf (expand R)) (Fin 3) p v := by
    apply (realize_row (expand R) v [0,1,2] 0).2
    exact sum
  have out := (@ElementaryEmbedding.map_formula language _ _ (structureOf (expand R))
    (structureOf (expand S)) f _ p v).2 h
  exact (realize_row (expand S) (f ∘ v) [0,1,2] 0).1 out

/-- At a first move the source itself must be additively principal:
a decomposition into two earlier fixed points would fix its sum. -/
theorem critical_principal {e c : Ordinal.{0}} {R : Data (Point e)} {S : Data (Point c)}
    (f : ArithMap R S) (a : Point e) (move : a.val < (f.fn a).val)
    (fixed : ∀ p : Point e, p.val < a.val → (f.fn p).val = p.val) :
    IsPrincipal (· + ·) a.val ∧ IsPrincipal (· + ·) (f.fn a).val := by
  have ha : IsPrincipal (· + ·) a.val := by
    by_contra h
    obtain ⟨x,hx,y,hy,eq⟩ := exists_lt_add_of_not_isPrincipal_add h
    let X : Point e := ⟨x,hx.le.trans a.prop⟩
    let Y : Point e := ⟨y,hy.le.trans a.prop⟩
    have add := maps_sum f X Y a eq
    rw [fixed X hx,fixed Y hy] at add
    exact move.ne (eq.symm.trans add)
  exact ⟨ha,(principal_iff f a).2 ha⟩

/-- In particular the first cap jump of the pure-order diagram is
impossible over the arithmetic base, with any extra row predicates. -/
theorem no_first_pure_order_jump
    (R : Data (Point ((ω : Ordinal.{0})^ω)))
    (S : Data (Point (((ω : Ordinal.{0})^ω)+ω^ω)))
    (f : ArithMap R S)
    (cap : (f.fn ⟨(ω : Ordinal.{0})^ω,show (ω : Ordinal.{0})^ω ≤ (ω : Ordinal.{0})^ω from le_rfl⟩).val = ((ω : Ordinal.{0})^ω)+ω^ω) :
    False := by
  let ρ := (ω : Ordinal.{0})^ω
  have g : IsPrincipal (· + ·) ρ := isPrincipal_add_omega0_opow _
  have out : IsPrincipal (· + ·) (ρ+ρ) := cap ▸ (principal_iff f ⟨ρ,show ρ≤ρ from le_rfl⟩).2 g
  have lt : ρ < ρ+ρ := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  exact (lt_irrefl _) (out lt lt)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ArithmeticBase

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ArithmeticBase.principal_iff
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ArithmeticBase.critical_principal
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ArithmeticBase.no_first_pure_order_jump
