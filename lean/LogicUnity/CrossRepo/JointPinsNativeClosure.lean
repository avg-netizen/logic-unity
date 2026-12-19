import LogicUnity.CrossRepo.JointPinsNativeHull

/-!
# Building native hulls with arbitrary extra operations

As a special case countably many extra operations on a countable input
give a countable native domain. The base need not carry a measure.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega FactLogic Cardinal
universe u v
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {B : Set X}

abbrev Need := (ℕ × ℕ) ⊕ ℕ ⊕ Fm ⊕ Unit

noncomputable def witness (d : X) (q : Need) (L K N : List X) : List X :=
  match q with
  | .inl i => ImageInvariance.op i L K N
  | .inr (.inl n) => pinsOp d n L K N
  | .inr (.inr (.inl φ)) => [formulaOp d φ L]
  | .inr (.inr (.inr _)) => copyOp L K N

theorem native_of_witness (d : X)
    (v : ∀ q L K N, (∀ x ∈ L, x ∈ B) → (∀ x ∈ K, x ∈ B) → (∀ x ∈ N, x ∈ B) →
      ∀ x ∈ witness d q L K N, x ∈ B) : Native B := by
  have h : ImageInvariance.ClosedI (Subtype.val : B → X) :=
    (ImageInvariance.closed_of_ops (fun i => v (.inl i))).1
  refine ⟨pins_of_stable d (fun n => v (.inr (.inl n))),h,
    elementary_of_skolem h (skolem_of_stable d ?_),copy_of_stable (v (.inr (.inr (.inr ()))))⟩
  intro φ L l
  exact v (.inr (.inr (.inl φ))) L [] [] l (by simp) (by simp) _ List.mem_cons_self

theorem native_hull [Countable Fm] {κ : Cardinal.{u}} {ι : Type u}
    (d : X) (inf : ℵ₀ ≤ κ) (tag : #ι ≤ κ)
    (op : ι → List X → List X → List X → List X) (a : #B ≤ κ) :
    ∃ H : Set X, B ⊆ H ∧ #H ≤ κ ∧ Native H ∧ Stable op H := by
  let full := Sum.elim op (fun i : ULift.{u} Need => witness d i.down)
  have l : #(ι ⊕ ULift.{u} Need) ≤ κ := by
    rw [mk_sum,lift_id,lift_id]
    exact add_le_of_le inf tag (mk_le_aleph0.trans inf)
  obtain ⟨H,m,b,w⟩ := small_hull inf l full a
  exact ⟨H,m,b,native_of_witness d (fun q => w (.inr ⟨q⟩)),fun i => w (.inl i)⟩

namespace Native
variable (v : Native B)
include v

theorem rows (n : ℕ) (x y : ℕ → B) :
    E n x y ↔ E n (Subtype.val ∘ x) (Subtype.val ∘ y) :=
  E_closed (f:=(Subtype.val : B → X)) (fun _ _ h => h) v.pins n x y

theorem elementary {f : X → X} (h : Elementary f) (w : Set.MapsTo f B B) :
    Elementary (w.restrict f B B) := by
  intro φ x
  exact (v.incl φ _).symm.trans ((h φ (Subtype.val ∘ x)).trans (v.incl φ x))

theorem signs {f : X → X} (h : ∀ n x y, E n x y ↔ E n (f ∘ x) (f ∘ y))
    (w : Set.MapsTo f B B) (n : ℕ) (x y : ℕ → B) :
    E n x y ↔ E n (w.restrict f B B ∘ x) (w.restrict f B B ∘ y) :=
  (v.rows n x y).trans ((h n (Subtype.val ∘ x) (Subtype.val ∘ y)).trans (v.rows n (w.restrict f B B ∘ x) (w.restrict f B B ∘ y)).symm)

end Native


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.native_of_witness
#print axioms LogicUnity.CrossRepo.JointPinsRoom.native_hull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Native.rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Native.elementary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Native.signs
