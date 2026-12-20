import LogicUnity.CrossRepo.JointPinsWellorderWalk

/-!
# Padding turns arbitrary positions into bounded ones

This order embedding requires no well-foundedness on either side.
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


local notation "D₀" => (initial L)
local notation "j₀" => (root L)
local notation "CP" => (Position (D:=D₀) j₀ X)
local notation "SP" => (Position (D:=Dₛ) zₛ X)
local notation "CPut" => (Diagram.put (levels (D:=D₀) j₀ X))
local notation "SPut" => (Diagram.put (levels (D:=Dₛ) zₛ X))
variable {i n : ℕ} {t : LTerm} {x : X}

noncomputable def staged (p : State X) (n : ℕ) : Position (D:=Dₛ) zₛ (X ⊕ₗ ℕ) :=
  (levels (D:=Dₛ) zₛ (X ⊕ₗ ℕ)).put (endSupport p.1 n) p.2

theorem staged_add (p : State X) (n : ℕ) (a : X) :
    staged L (add (D:=Dₛ) zₛ p a) n = staged L p n := by
  rcases p with ⟨F,i⟩
  by_cases h : a ∈ F
  · rw [present _ h]
  rw [fresh _ h]
  dsimp only [staged]
  rw [end_insert,← end_pos_left F n a]
  exact jump_put (points (D:=Dₛ) zₛ) (end_fresh h n) _

theorem staged_grow (p : State X) (n : ℕ) (G : Finset X) :
    staged L (grow (D:=Dₛ) zₛ G p) n = staged L p n := by
  induction G using Finset.induction_on with
  | empty => rw [empty]
  | insert x G _ ih => rw [insert_any,staged_add,ih]

theorem staged_strict (n : ℕ) (h : Less (D:=Dₛ) zₛ p q) : staged L p n < staged L q n := by
  let K := p.1 ∪ q.1
  let a := grow (D:=Dₛ) zₛ K p
  let b := grow (D:=Dₛ) zₛ K q
  have e : a.1 = b.1 := by
    dsimp only [a,b]
    rw [support,support,Finset.union_eq_left.mpr (show p.1 ⊆ K from Finset.subset_union_left),
      Finset.union_eq_left.mpr (show q.1 ⊆ K from Finset.subset_union_right)]
  rw [← staged_grow L p n K,← staged_grow L q n K]
  change staged L a n < staged L b n
  rw [staged,staged,e]
  exact level_strict _ _ (show a.2 < b.2 from h)

theorem staged_below (p : State X) :
    staged L p (p.2+1) < roof L (X ⊕ₗ ℕ) := by
  have u : p.2 < kappa Dₛ zₛ (endSupport p.1 (p.2+1)).card := by
    rw [end_card]
    exact (enough _ _).trans_le ((kappa_strictMono _ _).monotone (Nat.le_add_left _ _))
  rw [staged,below_roof,←address_nat,dyadic_base]
  exact u

theorem staged_extend (p : State X) (h : p.2+1 ≤ n) :
    staged L p n = staged L p (p.2+1) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    have u : staged L p n < roof L (X ⊕ₗ ℕ) := ih.trans_lt (staged_below L p)
    exact (append_slot L (tip_high p.1 n) u).trans ih

theorem stage_rep (y : SP) : ∃ p : State X, SPut p.1 p.2 = y := by
  obtain ⟨F,j,e⟩ := (levels (D:=Dₛ) zₛ X).full y
  exact ⟨(F,j),e⟩

noncomputable def into_interior (X : Type) [LinearOrder X] :
    Position (D:=Dₛ) zₛ X ↪o Interior L (X ⊕ₗ ℕ) := by
  choose r h using stage_rep (X:=X) L
  refine OrderEmbedding.ofStrictMono
    (fun y => ⟨staged L (r y) ((r y).2+1),staged_below L (r y)⟩) ?_
  intro a b d
  have e : Less (D:=Dₛ) zₛ (r a) (r b) := by
    rw [←h a,←h b,level_lt] at d
    exact d
  let k := max ((r a).2+1) ((r b).2+1)
  have w := staged_strict L k e
  rw [staged_extend L (r a) (show _ ≤ k from le_max_left ..),
    staged_extend L (r b) (show _ ≤ k from le_max_right ..)] at w
  exact w

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.staged_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.staged_extend
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.into_interior
