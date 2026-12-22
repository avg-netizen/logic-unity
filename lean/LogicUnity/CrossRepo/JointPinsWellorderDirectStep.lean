import LogicUnity.CrossRepo.JointPinsWellorderDirectCofinal

/-!
# The two elementary maps associated with one step
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)

/-- A new last point has no effect on the insertion positions of earlier points. -/
theorem defer {P : Type*} (s : Insertion P) (h : ∀ y ∈ G, y < a) (p : P) :
    (s.diagram X).send (insert a F) (insert a G) p = (s.diagram X).send F G p := by
  rw [s.action_eq,if_pos (Finset.mem_union_right _ (Finset.mem_insert_self a F))]
  induction G using Finset.induction_on with
  | empty => simp [Insertion.diagram]
  | insert b G _ ih =>
    have l : b < a := h b (Finset.mem_insert_self ..)
    rw [s.action_eq,s.action_eq,ih (fun _ u => h _ (Finset.mem_insert_of_mem u)),
      Finset.union_insert,pos_left l.le]
    simp only [Finset.mem_insert,l.ne,false_or]

def inclusion (a : X) : Set.Iio a ↪o X := OrderEmbedding.subtype (· < a)
def scope (a : X) (F : Finset (Set.Iio a)) : Finset X := F.map (inclusion a).toEmbedding

theorem scope_small (a : X) (F : Finset (Set.Iio a)) : ∀ b ∈ scope a F, b < a := by
  intro b l
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp l
  exact y.prop

theorem scope_full (h : ∀ y ∈ F, y < a) : ∃ S, scope a S = F :=
  ⟨F.subtype (· < a),Finset.subtype_map_of_mem h⟩

noncomputable def pre (a : X) : Stage z (Set.Iio a) ↪ₑ[membership] Stage z X := push z (inclusion a)

theorem pre_place (a : X) (F : Finset (Set.Iio a)) (x : Space o) :
    pre z a (place z F x) = place z (scope a F) x := push_place z _ _ _

theorem after_move (a : X) (F G : Finset (Set.Iio a)) (h : F ⊆ G) (x : Space o) :
    place z (insert a (scope a G)) (send z F G x) = place z (insert a (scope a F)) x := by
  have u : insert a (scope a F) ⊆ insert a (scope a G) :=
    Finset.insert_subset_insert a (Finset.map_subset_map.mpr h)
  have e : send z (insert a (scope a F)) (insert a (scope a G)) x = send z F G x :=
    (defer (objects z) (scope_small a G) x).trans ((objects z).send_map (inclusion a) F G x)
  exact e ▸ place_move z u x

noncomputable def post (a : X) : Stage z (Set.Iio a) ↪ₑ[membership] Stage z X :=
  lift z (fun F => place z (insert a (scope a F))) (after_move z a)

theorem post_place (a : X) (F : Finset (Set.Iio a)) (x : Space o) :
    post z a (place z F x) = place z (insert a (scope a F)) x :=
  lift_place z _ (after_move z a) F x

theorem later (h : a < b) : Set.range (post z a) ⊆ Set.range (pre z b) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨F,u,rfl⟩ := place_full z x
  have t : ∀ y ∈ insert a (scope a F), y < b := by
    intro y p
    rcases Finset.mem_insert.mp p with rfl|p
    · exact h
    exact (scope_small _ _ _ p).trans h
  obtain ⟨G,v⟩ := scope_full t
  exact ⟨place z G u,by rw [pre_place,post_place,v]⟩

theorem fresh_send (h : a ∉ F) (x : Space o) :
    send z F (insert a F) x = (D (pos F a)).val.val x := by
  change ((objects z).diagram X).send F (insert a F) x = _
  rw [Insertion.action_eq,Finset.union_idempotent,if_neg h,Diagram.self]
  rfl

theorem place_last (a : X) (F : Finset (Set.Iio a)) (x : Space o) :
    post z a (place z F ((D F.card).val.val x)) = pre z a (place z F x) := by
  have t := scope_small a F
  have e := place_move z (Finset.subset_insert a (scope a F)) x
  rw [fresh_send z (max_fresh t),max_pos t,show (scope a F).card = F.card from Finset.card_map _] at e
  rw [post_place,pre_place,e]

#print axioms defer
#print axioms scope_full
#print axioms pre_place
#print axioms after_move
#print axioms post_place
#print axioms later
#print axioms fresh_send
#print axioms place_last

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
