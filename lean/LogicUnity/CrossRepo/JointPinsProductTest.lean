import LogicUnity.CrossRepo.JointPinsProductAxis

/-!
# Finite recognition of every product that remains in the family
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Products
universe u v
variable {X : Type u} [LinearOrder X] {s : ℕ → X} {f : Name → X → X}
  {a b c : Name}


open PairSlots (LawsAt)

def family (J R : ℕ → X → X) : Name → X → X
  | .j i => J i
  | .r i => R i

structure Complete (s : ℕ → X) (f : Name → X → X) : Prop extends Axis s f where
  squares : ∀ a b c, a.prod b = some c → ∀ x, Square f a b c x

theorem complete {J R : ℕ → X → X} (w : Axis s (family J R))
    (t : ∀ x, LawsAt J R x) (d : ∀ n x, R n (R n x) = J (n+2) (R n x)) :
    Complete s (family J R) := by
  refine ⟨w,?_⟩
  intro a b c e x
  have y := t x
  cases a with
  | j i =>
    cases b with
    | j n =>
      rw [Name.prod] at e
      split_ifs at e with l h
      · cases e;exact y.jj l
      · subst i;cases e;exact y.own n
    | r n =>
      rw [Name.prod] at e
      split at e
      · cases e;exact y.early ‹_›
      contradiction
  | r i =>
    cases b with
    | j n =>
      rw [Name.prod] at e
      split at e
      · cases e;exact (y.late ‹_›).symm
      contradiction
    | r n =>
      rw [Name.prod] at e
      split_ifs at e with l h
      · cases e;exact y.far l
      · subst i;cases e;exact (d _ _).symm

def Fits (s : ℕ → X) (f : Name → X → X) (a b c : Name) :=
  f a (s b.cut) = s c.cut ∧ ∀ x, Square f a b c x

namespace Complete
variable (v : Complete s f)
include v

theorem fits : a.prod b = some c ↔ Fits s f a b c := by
  constructor
  · intro h
    exact ⟨(v.read _ _ _).mpr (Name.hit h),v.squares a b c h⟩
  exact fun h => Probe.recognized v.toAxis ⟨h.1,h.2 _,h.2 _⟩

theorem finite : Probe s f a b c ↔ Fits s f a b c :=
  ⟨fun h => v.fits.mp (h.recognized v.toAxis),fun h => ⟨h.1,h.2 _,h.2 _⟩⟩

theorem negative : a.prod b = none ↔ ∀ c, ¬ Probe s f a b c := by
  constructor
  · intro h c t
    have e := t.recognized v.toAxis
    rw [h] at e
    contradiction
  intro h
  cases e : a.prod b with
  | none => rfl
  | some c => exact (h c (v.finite.mpr (v.fits.mp e))).elim

theorem unique (u : Probe s f a b c) {d : Name} (w : Probe s f a b d) : c = d :=
  Option.some.inj ((u.recognized v.toAxis).symm.trans (w.recognized v.toAxis))

theorem restricted {A : Set X} (g : ∀ i, s i ∈ A) :
    a.prod b = some c ↔ f a (s b.cut) = s c.cut ∧ ∀ x ∈ A, Square f a b c x := by
  refine ⟨fun h => ⟨(v.fits.mp h).1,fun x _ => v.squares _ _ _ h x⟩,?_⟩
  exact fun h => Probe.recognized v.toAxis ⟨h.1,h.2 _ (g _),h.2 _ (g _)⟩

end Complete


end Products

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.complete
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Complete.fits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Complete.finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Complete.negative
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Complete.unique
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Complete.restricted
