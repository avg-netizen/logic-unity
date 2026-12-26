import LogicUnity.CrossRepo.CodexRecoverRules

/-!
# A weak-order test with a single disequality for all finite observations

At any n it suffices to pick any subset of live left powers, ask for weak
comparisons among these, and require just one pair there to differ.
No letter is required dead. The projection supplies a weak solution with
exactly the original live set. Joining one witness for each strict pair
completes the signature without changing this set.
-/

namespace LogicUnity.CrossRepo.CodexRecoverWeak

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverTwo CodexRecoverJoin
open CodexRecoverProjection CodexRecoverRules DotRecoverFullOreActual
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
local notation "Cmp'" => universeComp ho'
local notation "O'" => Set.Iio o'
local notation "γ" => gamma Alg
local notation "γ'" => gamma (universeAlgebra ho')

variable {n : ℕ}
local notation "I" => Letters n
variable {A : Set (Letters n)} {R : Letters n → Letters n → Prop}

theorem live_join (z : Self ho) (n : ℕ) (x y : O) :
    join z x y < γ z n ↔ x < γ z n ∧ y < γ z n := by
  rw [← guard_fix,join_act,join_inj,guard_fix,guard_fix]

theorem live_proj (z : Self ho) (z' : Self ho') (n : ℕ) (x : O) :
    proj z z' x < γ' z' n ↔ x < γ z n := by
  rw [← guard_fix,← guard_fix,RoadRecover.fixed_iff,RoadRecover.fixed_iff]
  exact not_le.symm.trans (((proj_crit z z' (guard n) x).not).trans not_le)

theorem output_join (z : Self ho) (i : I) (x y : O) :
    output z n i (join z x y) = join z (output z n i x) (output z n i y) := by
  rw [← letter_act,← letter_act,← letter_act,join_act]

theorem output_proj (z : Self ho) (z' : Self ho') (i : I) (x : O) :
    output z' n i (proj z z' x) = proj z z' (output z n i x) := by
  rw [← letter_act,← letter_act,proj_act]

def Weak (z : Self ho) (A : Set I) (R : I → I → Prop) (x : O) : Prop :=
  (∀ i ∈ A, output z n i x < γ z n) ∧
    ∀ i ∈ A, ∀ j ∈ A, R i j → output z n i x ≤ output z n j x

def Gap (z : Self ho) (A : Set I) (R : I → I → Prop) (i j : I) : Prop :=
  ∃ x : O, Weak z A R x ∧ output z n i x ≠ output z n j x

def Transfer (z : Self ho) (z' : Self ho') (n : ℕ) : Prop :=
  ∀ (A : Set (Letters n)) (R : Letters n → Letters n → Prop),
    ∀ i ∈ A, ∀ j ∈ A, Gap z A R i j → Gap z' A R i j

theorem transfer_of_atlas (z : Self ho) (z' : Self ho')
    (incl : Atlas z n ⊆ Atlas z' n) : Transfer z z' n := by
  rintro A R i hi j hj ⟨x,h,diff⟩
  obtain ⟨y,hy⟩ := incl (Set.mem_range_self x)
  have comp k (hk : k ∈ A) l (hl : l ∈ A) :=
    sigCompare z hy.symm k l (h.1 _ hk) (h.1 _ hl)
  refine ⟨y,⟨fun k hk => (sigBelow z hy.symm k).mp (h.1 _ hk),?_⟩,?_⟩
  · exact fun k hk l hl r => le_of_not_gt fun bad =>
      (h.2 _ hk _ hl r).not_gt ((comp l hl k hk).mpr bad)
  · rcases diff.lt_or_gt with p|p
    · exact ((comp i hi j hj).mp p).ne
    · exact ((comp j hj i hi).mp p).ne'

/-- Adjoin any finite list of desired distinctions while retaining
the exact live set of the starting weak solution. -/
theorem extend (z : Self ho) {x : O} (h : Weak z A R x)
    (exactLive : ∀ i : I, output z n i x < γ z n → i ∈ A)
    (S : Set (I × I)) (fin : S.Finite)
    (steps : ∀ p ∈ S, Gap z A R p.1 p.2) :
    ∃ y : O, Weak z A R y ∧ (∀ i : I, output z n i y < γ z n → i ∈ A) ∧
      ∀ p ∈ S, output z n p.1 y ≠ output z n p.2 y := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨x,h,exactLive,by simp⟩
  | @insert p S _ _ ih =>
    obtain ⟨y,hy,sy,dy⟩ := ih (fun q hq => steps q (Set.mem_insert_of_mem p hq))
    obtain ⟨t,ht,dt⟩ := steps p (Set.mem_insert _ _)
    refine ⟨join z y t,⟨fun i hi => ?_,fun i hi j hj r => ?_⟩,fun i => ?_,fun q hq => ?_⟩
    · rw [output_join,live_join]
      exact ⟨hy.1 _ hi,ht.1 _ hi⟩
    · rw [output_join,output_join]
      exact join_mono z (hy.2 i hi j hj r) (ht.2 i hi j hj r)
    · rw [output_join,live_join]
      exact fun l => sy i l.1
    · intro e
      rw [output_join,output_join,join_inj] at e
      rcases Set.mem_insert_iff.mp hq with rfl|mem
      · exact dt e.2
      · exact dy _ mem e.1

#print axioms transfer_of_atlas
#print axioms extend

def support (z : Self ho) (n : ℕ) (x : O) : Set (Letters n) :=
  {i | output z n i x < γ z n}

def relation (z : Self ho) (n : ℕ) (x : O) (i j : Letters n) : Prop :=
  output z n i x ≤ output z n j x

theorem proj_weak (z : Self ho) (z' : Self ho') (n : ℕ) (x : O) :
    Weak z' (support z n x) (relation z n x) (proj z z' x) ∧
      ∀ i, output z' n i (proj z z' x) < γ' z' n → i ∈ support z n x := by
  refine ⟨⟨fun i h => ?_,fun i _ j _ h => ?_⟩,fun i => ?_⟩
  · rw [output_proj,live_proj]
    exact h
  · rw [output_proj,output_proj]
    exact proj_mono z z' h
  · rw [output_proj,live_proj]
    exact id

theorem atlas_of_transfer (z : Self ho) (z' : Self ho') (tr : Transfer z z' n) :
    Atlas z n ⊆ Atlas z' n := by
  rintro _ ⟨x,rfl⟩
  let A := support z n x
  let R := relation z n x
  let S := {p : I × I | p.1 ∈ A ∧ p.2 ∈ A ∧ output z n p.1 x ≠ output z n p.2 x}
  have steps (p : I × I) (h : p ∈ S) : Gap z' A R p.1 p.2 :=
    tr A R _ h.1 _ h.2.1 ⟨x,⟨fun _ h => h,fun _ _ _ _ h => h⟩,h.2.2⟩
  obtain ⟨sol,live⟩ := proj_weak z z' n x
  obtain ⟨y,hy,ly,dy⟩ := extend z' sol live S (Set.toFinite _) steps
  have below i : output z' n i y < γ' z' n ↔ output z n i x < γ z n :=
    ⟨ly i,hy.1 i⟩
  refine ⟨y,Prod.ext ?_ ?_⟩
  · exact funext (fun i => decide_eq_decide.mpr (below i))
  · funext i j
    apply decide_eq_decide.mpr
    rw [below i,below j]
    apply and_congr_left
    rintro ⟨hi,hj⟩
    refine ⟨fun t => lt_of_not_ge fun k => t.not_ge (hy.2 j hj i hi k),fun t => ?_⟩
    exact lt_of_le_of_ne (hy.2 i hi j hj t.le) (dy (i,j) ⟨hi,hj,t.ne⟩)

/-- Exact inclusion for a *single* clipped table at every level. -/
theorem atlas_iff_transfer (z : Self ho) (z' : Self ho') (n : ℕ) :
    Atlas z n ⊆ Atlas z' n ↔ Transfer z z' n :=
  ⟨transfer_of_atlas z z',atlas_of_transfer z z'⟩

/-- Full signed RECOVER is equivalent to the weak-order test. -/
theorem recover_iff_transfer (z : Self ho) (z' : Self ho') :
    (∀ (J : Type) [Finite J] (W : Set Code), W.Finite → ∀ P : Pattern J,
      Observes Cmp z W P → Observes Cmp' z' W P) ↔ ∀ n, Transfer z z' n := by
  rw [recover_iff,← actual_orbit_iff,atlas_iff]
  exact forall_congr' (atlas_iff_transfer z z')

#print axioms proj_weak
#print axioms atlas_iff_transfer
#print axioms recover_iff_transfer

end LogicUnity.CrossRepo.CodexRecoverWeak
