import LogicUnity.CrossRepo.JointPinsWellorderStart
import LogicUnity.CrossRepo.JointPinsFullLimitStageModel
import LogicUnity.CrossRepo.RealizeObserverTest

/-!
# Right application by arbitrary mixed words

The computed table entry for a code is transported by the same
omission that acts on critical levels. Thus the footprint of each
arrow at a fixed cut strictly decreases on actual right products
whenever the input is active. Both operands may involve composition.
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

open RealizeLaverLists RealizeQiComparison
open RealizeObservers (codePoint read_point bounds)
open RealizeLaverLimit (regular_word image_word render_word word)
open RealizeDirect (address_render address_lt address_eq)
variable {J : ComposeLaws B}
variable (v : Roots B r) (law : Laver B J)


def CodeReading (J : ComposeLaws B) (r : Finset X → B.A) (p : State X)
    (a : B.A) (b : α) : Prop :=
  ∃ (n : ℕ) (t : Code), p.2 = RealizeDirect.address n (codePoint t) ∧
    a = eval J (r p.1) t ∧ b = gamma B (r p.1) n

theorem pure_point (t : LTerm) : codePoint (RealizeQiComparison.pure t) = RealizeLaverLimit.word t :=
  RealizeLaverLimit.ext _ _ (fun n => (read_point _ n).trans (residue_pure n t))

include L v law

theorem CodeReading.add (h : CodeReading J r p a b) (x : X) :
    CodeReading J r (Limit.add (D:=Dₛ) zₛ p x) a b := by
  rcases p with ⟨F,i⟩
  by_cases u : x ∈ F
  · rwa [present _ u]
  obtain ⟨n,t,e,m,c⟩ := h
  change i = RealizeDirect.address n (codePoint t) at e
  change a = eval J (r F) t at m
  change b = gamma B (r F) n at c
  subst i
  rw [fresh _ u,read_slot,←render_word,address_render,image_word]
  refine ⟨action L (uL (pos F x)) n,.app (RealizeQiComparison.pure (uL (pos F x))) t,
    ?_,?_,?_⟩
  · rw [codePoint,pure_point]
  · rw [m,v F x u,eval_left law,eval,RealizeQiUniversality.eval_pure,u_eval]
  · rw [c,v.fresh_gamma L u,read_critical]

theorem CodeReading.grow (h : CodeReading J r p a b) (G : Finset X) :
    CodeReading J r (Limit.grow (D:=Dₛ) zₛ G p) a b := by
  induction G using Finset.induction_on with
  | empty => rwa [empty]
  | insert x G _ ih =>
    rw [insert_any]
    exact CodeReading.add L v law ih _

omit v [LinearOrder X] in
theorem CodeReading.right (h : CodeReading J r p a b) (l : B.crit a < b) (t : Code) :
    ∃ i < p.2, CodeReading J r (p.1,i) (B.app a (eval J (r p.1) t)) b := by
  obtain ⟨n,u,e,m,c⟩ := h
  rw [m,c,RealizeQiUniversality.critical L _ law,(strict B _).lt_iff_lt] at l
  have e₀ := mt (zero_iff L n u).mp l.not_ge
  have w := Proofs.III25.value_range (bounds n u).1 (bounds n u).2 (bounds n t).1 (bounds n t).2
  refine ⟨RealizeDirect.address n (codePoint (.app u t)),?_,n,.app u t,rfl,?_,c⟩
  · rw [e,address_lt,read_point,read_point,residue]
    exact .inr ⟨rfl,w.2.2 (lt_of_le_of_ne (bounds n u).2 e₀)⟩
  · rw [m]
    rfl

theorem CodeReading.product (h : CodeReading J r p a b) (l : B.crit a < b)
    (t : Word X) :
    ∃ q, Less (D:=Dₛ) zₛ q p ∧ CodeReading J r q (B.app a (Word.value J r t)) b := by
  let K := t.scope ∪ p.1
  have e : (Limit.grow (D:=Dₛ) zₛ K p).1 = K := by
    rw [support,Finset.union_eq_left.mpr (show p.1 ⊆ K from Finset.subset_union_right)]
  have u : t.scope ⊆ (Limit.grow (D:=Dₛ) zₛ K p).1 := by rw [e]; exact Finset.subset_union_left
  obtain ⟨i,d,k⟩ := CodeReading.right L law (CodeReading.grow L v law h K) l
    (Word.emit (Limit.grow (D:=Dₛ) zₛ K p).1 t)
  rw [Word.read law (v.window _) u] at k
  exact ⟨_,(Limit.right _ K _ _).mp ((fiber _ _ _ _).mpr d),k⟩

theorem code_reading (t : Word X) (n : ℕ) :
    ∃ p, CodeReading J r p (Word.value J r t) (gamma B (r ∅) n) := by
  obtain ⟨_,j,_,_,_,e⟩ := reading_ladder L v t.scope .gen n
  let w := t.emit t.scope
  exact ⟨(t.scope,RealizeDirect.address j (codePoint w)),j,w,rfl,
    (Word.read law (v.window _) (Finset.Subset.refl _)).symm,e⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.CodeReading.product
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.code_reading
