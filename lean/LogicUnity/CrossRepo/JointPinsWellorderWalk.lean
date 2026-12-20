import LogicUnity.CrossRepo.JointPinsWellorderBand

/-!
# Strict descent inside the second critical band

Every bounded entry of an order without a last point has an address
in the second critical band. Starting from any such address, any
smaller entry gets a strictly smaller address. This uses no prior
well-foundedness.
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

def CanAppend (X : Type) [LinearOrder X] :=
  ∀ F : Finset X, ∃ d, ∀ x ∈ F, x < d

theorem append_tail (X : Type) [LinearOrder X] : CanAppend (X ⊕ₗ ℕ) := by
  intro F
  let G := insert (tip X 0) F
  have h : G.Nonempty := Finset.insert_nonempty _ _
  obtain ⟨d,u⟩ : ∃ d, G.max' h < tip X d := by
    generalize G.max' h = z
    rcases z with a|n
    · exact ⟨0,Sum.Lex.inl_lt_inr _ _⟩
    exact ⟨n+1,Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self n)⟩
  exact ⟨_,fun x hx => (Finset.le_max' G x (Finset.mem_insert_of_mem hx)).trans_lt u⟩

/-- Adding a final coordinate leaves a smaller name undisturbed. -/
theorem append_slot (w : ∀ a ∈ F, a < x) (u : SPut F i < roof L X) :
    SPut (insert x F) i = SPut F i := by
  have e := jump_put (points (D:=Dₛ) zₛ) (max_fresh w) i
  change SPut _ (step (D:=Dₛ) zₛ (pos F x) i) = SPut _ i at e
  rw [max_pos w,fixed _ (show i < kappa Dₛ zₛ F.card from by
    rw [←dyadic_base,address_nat];exact (below_roof L _ _).mp u)] at e
  exact e

def Labelled (y : SP) (c : CP) :=
  ∃ (p : State X) (t : LTerm), SPut p.1 p.2 = y ∧ Displays L p t ∧
    addressOf L p.1 t = c ∧ c < gate L X 2

theorem Labelled.inside {y : SP} {c : CP} (h : Labelled L y c) :
    c ∈ SecondBand L X := by
  obtain ⟨p,t,_,g,rfl,h⟩ := h
  exact ⟨address_above L (Nat.zero_lt_of_lt (Packed.lt g)),h⟩

variable (room : CanAppend X)
include room

theorem reach_slot {d : ℕ} (h : depthAt (sig L (uL F.card)) t = d)
    (u : addressOf L F t < gate L X 2) (l : i < d) :
    ∃ c, Labelled L (SPut F i) c ∧ c ≤ addressOf L F t ∧
      (i+1 < d → c < addressOf L F t) := by
  induction d generalizing F t with
  | zero => omega
  | succ d ih =>
    rcases (Nat.le_of_lt_succ l).eq_or_lt with e|e
    · subst d
      refine ⟨_,⟨(F,i),t,rfl,packed_exact h,rfl,u⟩,le_rfl,fun q => (lt_irrefl _ q).elim⟩
    obtain ⟨a,w⟩ := room F
    have q : SPut F i < roof L X := by
      rw [below_roof,start]
      have r := depth_lt (sig L (uL F.card)) t
      omega
    have m := address_tick L w (show 0 < depthAt (sig L (uL F.card)) t from h.symm ▸ Nat.succ_pos _)
    have y : depthAt (sig L (uL (insert a F).card)) (advance F.card t) = d := by
      rw [Finset.card_insert_of_notMem (max_fresh w)]
      exact depth_advance L h
    obtain ⟨c,z,b,_⟩ := ih y (m.trans u) e
    rw [append_slot L w q] at z
    exact ⟨c,z,b.trans m.le,fun _ => b.trans_lt m⟩

theorem label_exists {y : SP} (h : y < roof L X) : ∃ c, Labelled L y c := by
  obtain ⟨F,i,rfl⟩ := (levels (D:=Dₛ) zₛ X).full y
  have l := (below_roof L F i).mp h
  obtain ⟨c,t,_⟩ := reach_slot L room rfl (address_below L F)
    (show i < depthAt (sig L (uL F.card)) .gen from l)
  exact ⟨c,t⟩

theorem label_smaller {y z : SP} {c : CP} (h : Labelled L y c) (l : z < y) :
    ∃ b, Labelled L z b ∧ b < c := by
  obtain ⟨p,t,rfl,g,rfl,h⟩ := h
  obtain ⟨F,i,rfl⟩ := (levels (D:=Dₛ) zₛ X).full z
  rw [level_lt] at l
  let K := F ∪ p.1
  let a := grow (D:=Dₛ) zₛ K (F,i)
  let b := grow (D:=Dₛ) zₛ K p
  have e : a.1 = b.1 := by
    dsimp only [a,b]
    rw [support,support,Finset.union_eq_left.mpr (show F ⊆ K from Finset.subset_union_left),
      Finset.union_eq_left.mpr (show p.1 ⊆ K from Finset.subset_union_right)]
  obtain ⟨r,m,v⟩ := g.grow L K
  have d : a.2+1 < depthAt (sig L (uL b.1.card)) r :=
    lt_of_le_of_lt (Nat.succ_le_of_lt (show a.2 < b.2 from l)) (Packed.lt m)
  obtain ⟨c,u,_,z⟩ := reach_slot L room rfl (v.trans_lt h)
    (show a.2 < depthAt (sig L (uL b.1.card)) r from by omega)
  have t : SPut b.1 a.2 = SPut F i := by
    rw [←e]
    exact (level_eq _ _ _ _ _).mpr (twin_grow _ K (F,i))
  rw [t] at u
  exact ⟨c,u,(z d).trans_eq v⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.reach_slot
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.label_smaller
