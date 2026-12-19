import LogicUnity.CrossRepo.JointPinsProductConcrete
import LogicUnity.CrossRepo.ImageInvarianceInitial

/-!
# Preservation of both kinds of mover under order isomorphisms

The pullback clause for joint pins needs the entire finite diagram.
For the image system with completion it follows from elementarity.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins FactLogic ImageMover
namespace Products
universe u v
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
  {j : X → X} {k : Y → Y} {p : X}


theorem iso_rows (e : X ≃o Y) (n : ℕ) (x y : ℕ → X) :
    E n x y ↔ E n (e ∘ x) (e ∘ y) :=
  E_initial e.strictMono (fun _ z _ => e.surjective z) _ _ _

theorem iso_elementary (e : X ≃o Y) (u : ∀ a : X, ∃ b, a < b) : Elementary e := by
  intro φ
  induction φ with
  | lt => exact fun _ => e.strictMono.lt_iff_lt
  | eq => exact fun _ => e.injective.eq_iff
  | fact L l =>
    intro v
    rw [Sat,Sat,←List.map_map]
    exact (ImageInvariance.fact_initial e.strictMono (fun _ z _ => e.surjective z) u _ _).symm
  | neg φ ih => exact fun v => not_congr (ih v)
  | and φ ψ a b => exact fun v => and_congr (a v) (b v)
  | ex φ ih =>
    intro v
    have p (x : X) : e ∘ push x v = push (e x) (e ∘ v) := by
      funext i
      cases i <;> rfl
    rw [Sat,Sat]
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨x,(ih _).mp ((p x).symm ▸ h)⟩
    rintro ⟨x,h⟩
    exact ⟨e x,(p x) ▸ ((ih _).mpr h)⟩

theorem move_under (e : X ≃o Y) (J : Mover j p) (w : ∀ a, k (e a) = e (j a)) :
    Mover k (e p) := by
  classical
  have inv (x : Y) : e.symm (k x) = j (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply,←w,e.apply_symm_apply]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y h
    exact e.symm.strictMono.lt_iff_lt.mp (by rw [inv,inv]; exact J.mono (e.symm.strictMono h))
  · intro x h
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [w,J.fix a (e.strictMono.lt_iff_lt.mp h)]
  · rw [w]
    exact e.strictMono J.moves
  · intro n x y h
    apply (iso_rows e.symm _ _ _).mpr
    have t := J.keep n _ _ ((iso_rows e.symm _ _ _).mp h)
    simpa only [Function.comp_def,inv] using t
  intro c F g
  obtain ⟨r,a,b,d,q⟩ := J.back (e.symm c) (F.image e.symm) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (e.symm.strictMono (g y hy)).trans_eq (inv c))
  have mem := fun {x} (u : x ∈ F) => Finset.mem_image_of_mem e.symm u
  refine ⟨e ∘ r ∘ e.symm,?_,?_,?_,?_⟩
  · exact fun _ x _ y l => e.strictMono (a _ (mem x) _ (mem y) (e.symm.strictMono l))
  · intro x hx
    have m := mem hx
    rw [inv] at m
    simp only [Function.comp_apply,inv,b _ m,e.apply_symm_apply]
  · exact fun _ x => (e.strictMono (d _ (mem x))).trans_eq (e.apply_symm_apply _)
  intro n x y l t
  exact (iso_rows e _ _ _).mp (q _ _ _ ((iso_rows e.symm _ _ _).mp l)
    fun i h => ⟨mem (t i h).1,mem (t i h).2⟩)

theorem elementary_under (e : X ≃o Y) (u : ∀ a : X, ∃ b, a < b)
    (h : Elementary j) (w : ∀ a, k (e a) = e (j a)) : Elementary k := by
  have g : ∀ a : Y, ∃ b, a < b := by
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨z,l⟩ := u x
    exact ⟨_,e.strictMono l⟩
  have l : k = e ∘ (j ∘ e.symm) := by
    funext y
    simp only [Function.comp_apply,←w,e.apply_symm_apply]
  rw [l]
  exact (iso_elementary e u).comp (h.comp (iso_elementary e.symm g))

end Products

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.iso_rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.iso_elementary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.move_under
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.elementary_under
