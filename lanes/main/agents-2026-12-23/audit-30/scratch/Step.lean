import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepIter

/-!
# Checks for audit 30, part A: the definitions of ultrapower and iteration

* `large_iff`: in the universe of sets, `Large K R` says that {x ∈ K : R x} is in V. `eq_iff`, `mem_iff`, `big_iff`: so the conditions of
  `IsUlt` are the usual ones, {x : f(x) = g(x)} ∈ V, {x : f(x) ∈ g(x)} ∈ V, {x : f(x) ∈ V} ∈ V.
* `iter_zero`: the iterated ultrapower along the empty order is S₀. `iter_one`: along an order with one point it is an ultrapower of a copy
  of S₀, with the copy of K₀ as the domain.
* `earlier_wf`: if the iterate along J is well-founded, so are the iterates along all suborders, so all earlier stages.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Audit30
open Set Ordinal Cardinal
open MainCoitPart Rel Str

set_option autoImplicit false

universe u v

section
variable {V : Set ZFSet.{u}} {K f g : ZFSet.{u}}

theorem large_iff {R : ZFSet.{u} → Prop} : (ZV V).Large K R ↔ ZFSet.sep R K ∈ V := by
  constructor
  · rintro ⟨u, h1, h2⟩
    have : @Eq ZFSet.{u} u (ZFSet.sep R K) := by ext x; rw [ZFSet.mem_sep]; exact h1 x
    exact this ▸ h2
  · exact fun h => ⟨ZFSet.sep R K, fun x => ZFSet.mem_sep, h⟩

theorem eq_iff : (ZV V).Large K (fun x => ∃ y, (ZV V).Vl f x y ∧ (ZV V).Vl g x y) ↔
    ZFSet.sep (fun x => ∃ y, ZFSet.pair x y ∈ f ∧ ZFSet.pair x y ∈ g) K ∈ V := by
  simp only [vlZ]; exact large_iff

theorem mem_iff : (ZV V).Large K (fun x => ∃ y, (ZV V).Vl f x y ∧ ∃ z, (ZV V).Vl g x z ∧ (ZV V).E y z) ↔
    ZFSet.sep (fun x => ∃ y, ZFSet.pair x y ∈ f ∧ ∃ z, ZFSet.pair x z ∈ g ∧ y ∈ z) K ∈ V := by
  simp only [vlZ]; exact large_iff

theorem big_iff : (ZV V).Large K (fun x => ∃ y, (ZV V).Vl f x y ∧ (ZV V).P y) ↔ ZFSet.sep (fun x => ∃ y, ZFSet.pair x y ∈ f ∧ y ∈ V) K ∈ V := by
  simp only [vlZ]; exact large_iff

end

section
variable {S₀ N : Str.{v}} {K₀ : S₀.M}

theorem iter_zero (h : IterOf K₀ PEmpty.{1} N) : Nonempty (Iso S₀ N) := by
  obtain ⟨D, h, ⟨i⟩⟩ := h
  have mn : IsMin (⊤ : WithTop PEmpty.{1}) := fun b _ => by
    induction b using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe b => exact b.elim
  obtain ⟨b, m, p⟩ := h.zero ⊤ mn
  exact ⟨(⟨Equiv.ofBijective _ b, m, p⟩ : Iso S₀ (D.S ⊤)).trans i⟩

theorem iter_one (h : IterOf K₀ PUnit.{1} N) : ∃ (S T : Str.{v}) (i : Iso S₀ S) (_ : Iso T N) (j : S.M → T.M) (κ : T.M)
    (ev : {f : S.M // S.Fn f (i.e K₀)} → T.M), S.IsUlt (i.e K₀) T j κ ev := by
  obtain ⟨D, h, ⟨i⟩⟩ := h
  let a : WithTop PUnit.{1} := ((PUnit.unit : PUnit.{1}) : WithTop PUnit.{1})
  have mn : IsMin a := fun b _ => by
    induction b using WithTop.recTopCoe with
    | top => exact le_top
    | coe b => exact le_rfl
  have cov : a ⋖ ⊤ := ⟨WithTop.coe_lt_top _, fun b l l' => by
    induction b using WithTop.recTopCoe with
    | top => exact lt_irrefl _ l'
    | coe b => exact lt_irrefl _ l⟩
  obtain ⟨b, m, p⟩ := h.zero a mn
  obtain ⟨ev, hev⟩ := h.succ cov
  exact ⟨D.S a, D.S ⊤, ⟨Equiv.ofBijective _ b, m, p⟩, i, _, _, ev, hev⟩

end

theorem earlier_wf {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A))
    (H : NormalAt V (place c) (typeLT A)) {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)
    (wf : WellFounded (SIter.mem hE H J)) : WellFounded (SIter.mem hE H I) :=
  Subrelation.wf (fun {x y} k => (map_mem hE H hσ x y).mpr k) (InvImage.wf (SIter.map hE H hσ) wf)

end LogicUnity.CrossRepo.MainCoitPart.Audit30

#print axioms LogicUnity.CrossRepo.MainCoitPart.Audit30.big_iff
#print axioms LogicUnity.CrossRepo.MainCoitPart.Audit30.iter_zero
#print axioms LogicUnity.CrossRepo.MainCoitPart.Audit30.iter_one
#print axioms LogicUnity.CrossRepo.MainCoitPart.Audit30.earlier_wf
