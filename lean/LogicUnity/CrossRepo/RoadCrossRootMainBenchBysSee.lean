import LogicUnity.CrossRepo.RoadCrossRootMainBenchBysIts

/-!
# Where the measure is seen on the points, and where not

Found in the second reading of `BysIts`. By `def_dep` a bounded formula with parameters from L_δ[V] does not separate two tuples of points of the same order. But which formulas hold depends on V:

* `pt_mem_cst`, `param_all`, `param_none`: for A ⊆ κ in L_δ[V] the relation "κ_x is in the image of A" holds for all x if A ∈ V, and for no x otherwise.
* `param_differ`: so if V and V' disagree on a set A of both levels, this one formula with the parameter A holds at all points for V and at no point for V'.

So the formulas with parameters that hold at the points give back V ∩ L_δ[V]; the points add nothing to this list.
-/

namespace LogicUnity.CrossRepo.MainBenchBys
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainCoitPart.Dir
open LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open LogicUnity.CrossRepo.MainCoitPart.Rel

set_option autoImplicit false
universe u

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- **The point κ_i is in the image of B iff B is in V**, for B ⊆ κ in L_δ[V]. -/
theorem pt_mem_cst {I : Type u} [LinearOrder I] (i : I) (B : Lev V (typeLT A)) (sub : B.1 ⊆ (place c).toZFSet) : mem hE H I (pt hE H i) (cst hE H I B) ↔ B.1 ∈ V := by
  let X : Set (Iio c) := {x | (place x.1).toZFSet ∈ B.1}
  have e : zs c X = B.1 := ZFSet.ext fun z => mem_zs.trans ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun h => by
    obtain ⟨x, rfl⟩ := mem_kap.mp (sub h)
    exact ⟨x, h, rfl⟩⟩
  have hX : ZL V X := by change zs c X ∈ _; rw [e]; exact B.2
  have up {Y : Set (Iio c)} (h : Y ∈ (dm hE H).D) : (dm hE H).ae {s : I → Iio c | s i ∈ Y} :=
    (dm hE H).ae_snoc (n := 0) (a := Fin.elim0) (i := i) (fun k => k.elim0) (fun _ => Y) (ae_of_forall _ fun _ => h)
  constructor
  · intro h
    have h : (dm hE H).ae {s : I → Iio c | s i ∈ X} := h
    by_contra k
    have hc : Xᶜ ∈ (dm hE H).D := (mem_dfil hE H (ZL.compl hE hX)).mpr ((NormalAt.dich H hX).resolve_left (by rw [e]; exact k))
    obtain ⟨s, h1, h2⟩ := lg_ne hE H (AE.inter h (up hc))
    exact h2 h1
  · intro h
    exact up ((mem_dfil hE H hX).mpr (by rw [e]; exact h))

/-- The arguments of "κ_x is in the image of B". -/
def inArg (B : Lev V (typeLT A)) : Fin 2 → Lev V (typeLT A) ⊕ Fin 1 := ![.inr 0, .inl B]

theorem param_iff (B : Lev V (typeLT A)) (sub : B.1 ⊆ (place c).toZFSet) (ρ : Fin 1 → Ordinal.{u}) : DefRel hE H (.mem 0 1) (inArg B) ρ ↔ B.1 ∈ V := by
  obtain ⟨α, h⟩ : ∃ α, ∀ i, ρ i < α := ⟨Order.succ (ρ 0), fun i => by rw [Subsingleton.elim i 0]; exact Order.lt_succ _⟩
  rw [defRel_iff hE H _ _ h]
  exact pt_mem_cst hE H _ B sub

/-- **It holds for all points if B ∈ V**, … -/
theorem param_all (B : Lev V (typeLT A)) (sub : B.1 ⊆ (place c).toZFSet) (h : B.1 ∈ V) (ρ : Fin 1 → Ordinal.{u}) : DefRel hE H (.mem 0 1) (inArg B) ρ := (param_iff hE H B sub ρ).mpr h
/-- … **and for none otherwise.** -/
theorem param_none (B : Lev V (typeLT A)) (sub : B.1 ⊆ (place c).toZFSet) (h : B.1 ∉ V) (ρ : Fin 1 → Ordinal.{u}) : ¬ DefRel hE H (.mem 0 1) (inArg B) ρ := fun k => h ((param_iff hE H B sub ρ).mp k)

/-- **One formula with one parameter tells two measures apart** that disagree on a set of both levels. -/
theorem param_differ {V' : Set ZFSet.{u}} (H' : NormalAt V' (place c) (typeLT A)) {y : ZFSet.{u}} (m : y ∈ Lev V (typeLT A)) (m' : y ∈ Lev V' (typeLT A)) (sub : y ⊆ (place c).toZFSet)
    (h : y ∈ V) (h' : y ∉ V') : (∀ ρ, DefRel hE H (.mem 0 1) (inArg ⟨y, m⟩) ρ) ∧ ∀ ρ, ¬ DefRel hE H' (.mem 0 1) (inArg ⟨y, m'⟩) ρ :=
  ⟨param_all hE H ⟨y, m⟩ sub h, param_none hE H' ⟨y, m'⟩ sub h'⟩

end

end LogicUnity.CrossRepo.MainBenchBys
