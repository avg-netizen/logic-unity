import LogicUnity.CrossRepo.JointPinsWellorderProducts
import LogicUnity.CrossRepo.JointPinsWellorderChains

/-!
# Unrestricted Laver–Steel in a generated root model

In a generated model with the four Laver laws, arbitrary right
applications (allowing all composition codes) pass the Laver–Steel
test exactly when the products from the single empty root by nested
roots do. The result applies to the actual critical limit.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)

open RealizeLaverLists
variable {J : ComposeLaws B}

/-- The actual right products in the model. -/
def RightProduct (B : EmbeddingAlgebra α) (b : α) (x y : B.A) :=
  B.crit y < b ∧ ∃ z, x = B.app y z

def SteelProducts (B : EmbeddingAlgebra α) :=
  ∀ b, WellFounded (RightProduct B b)

omit [LinearOrder X] in
theorem escape_of_steel (h : SteelProducts B) : Escapes B r :=
  fun b => Subrelation.wf (fun {x _} e => ⟨e.2.2.1,r x.1,e.2.2.2⟩)
    (InvImage.wf Prod.snd (h b))

theorem products_iff_cofinal :
    SteelProducts B ↔ ∀ f : ℕ → B.A, (∀ i, ∃ z, f (i+1) = B.app (f i) z) →
      ∀ b, ∃ i, b ≤ B.crit (f i) := by
  constructor
  · intro h f u b
    by_contra! d
    exact (not_acc_iff_exists_descending_chain.mpr
      ⟨f,rfl,fun i => ⟨d i,u i⟩⟩) ((h b).apply (f 0))
  intro h b
  refine ⟨fun a => ?_⟩
  by_contra no
  obtain ⟨f,_,d⟩ := not_acc_iff_exists_descending_chain.mp no
  obtain ⟨i,w⟩ := h f (fun i => (d i).2) b
  exact (d i).1.not_ge w

variable (v : Roots B r) (law : Laver B J) (g : Generated J r)
include L v law g

theorem generated_cofinal : ∀ x, ∃ i, x < gamma B (r ∅) i := by
  intro x
  obtain ⟨t,e⟩ := g.points x
  change B.crit (Word.value J r t) = x at e
  rw [← e,Word.critical L law (v.window t.scope) (Finset.Subset.refl _)]
  let i := Word.number L t.scope t + 1
  refine ⟨i,?_⟩
  have h := v.read_grow L (∅,i) t.scope
  rw [support] at h
  simp only [Finset.union_empty] at h
  rw [← h]
  apply strict
  exact (Nat.lt_succ_self _).trans_le ((Limit.mono (D:=initial L) (root L) ∅ t.scope).le_apply)

theorem products_from_entries (h : WellFounded (Less (X:=X) (D:=Dₛ) zₛ)) :
    SteelProducts B := by
  intro b
  obtain ⟨n,u⟩ := generated_cofinal L v law g b
  have main (p : State X) :
      ∀ a, CodeReading J r p a (gamma B (r ∅) n) → Acc (RightProduct B b) a := by
    induction p using h.induction with
    | h p ih =>
      intro a f
      constructor
      rintro _ ⟨k,z,rfl⟩
      obtain ⟨t,rfl⟩ := g.arrows z
      obtain ⟨q,l,d⟩ := CodeReading.product L v law f (k.trans u) t
      exact ih _ l _ d
  refine ⟨fun a => ?_⟩
  obtain ⟨t,rfl⟩ := g.arrows a
  obtain ⟨p,f⟩ := code_reading L v law t n
  exact main _ _ f

theorem entries_iff_products :
    WellFounded (Less (X:=X) (D:=Dₛ) zₛ) ↔ SteelProducts B :=
  ⟨products_from_entries L v law g,fun h => entries_from_escape L v (escape_of_steel h)⟩

theorem chains_iff_products :
    RootChains B r ↔ SteelProducts B :=
  (entries_iff_chains L v (generated_cofinal L v law g)).symm.trans
    (entries_iff_products L v law g)

omit v law g in
theorem critical_products [WellFoundedLT (Position (D:=initial L) (root L) X)] :
    WellFounded (Less (X:=X) (D:=Dₛ) zₛ) ↔
      SteelProducts (algebra X (D:=initial L) (root L)) :=
  entries_iff_products L (factors _) (calculus_laws L) (generated L)

omit L v law g in
theorem tables_iff_products :
    Tables ↔ Critical ∧
      ∀ (L : Leveled) (X : Type) [LinearOrder X] [WellFoundedLT X] [Countable X]
        [WellFoundedLT (Position (D:=initial L) (root L) X)],
          SteelProducts (algebra X (D:=initial L) (root L)) := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨lower ⟨L,h⟩,fun L' X _ _ _ _ => (critical_products L').mp (h X)⟩
  rintro ⟨⟨L,h⟩,t⟩
  refine ⟨L,fun X _ _ _ => ?_⟩
  letI := (precise (D:=initial L) (root L)).mpr (h X)
  exact (critical_products L).mpr (t L X)

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.products_iff_cofinal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.entries_iff_products
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.chains_iff_products
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.critical_products
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.tables_iff_products
