import LogicUnity.CrossRepo.JointPinsWellorderFresh
import LogicUnity.CrossRepo.JointPinsFullLimitExt

/-!
# Padding by a finite initial segment of a final copy of ω

Using the same padding at every support again gives roots over X.
The k-th point of the empty root of this family stays fixed once the
padding has length greater than k. Further padding preserves the
roots through that point.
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


open RealizeAbstractRestriction

def tip (X : Type) (n : ℕ) : X ⊕ₗ ℕ := toLex (Sum.inr n)

def endSupport (F : Finset X) : ℕ → Finset (X ⊕ₗ ℕ)
  | 0 => F.map (leftEmb X).toEmbedding
  | n+1 => insert (tip X n) (endSupport F n)

theorem tip_high (F : Finset X) (n : ℕ) :
    ∀ x ∈ endSupport F n, x < tip X n := by
  induction n with
  | zero =>
    intro x h
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h
    exact Sum.Lex.inl_lt_inr _ _
  | succ n ih =>
    intro x h
    have l : tip X n < tip X (n+1) := Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self _)
    rcases Finset.mem_insert.mp h with e|e
    · exact e.trans_lt l
    exact (ih x e).trans l

theorem end_card (F : Finset X) (n : ℕ) : (endSupport F n).card = F.card + n := by
  induction n with
  | zero => exact Finset.card_map _
  | succ n ih => rw [endSupport,Finset.card_insert_of_notMem (max_fresh (tip_high F n)),ih];rfl

theorem end_mono (h : F ⊆ G) (n : ℕ) : endSupport F n ⊆ endSupport G n := by
  induction n with
  | zero => exact Finset.map_subset_map.mpr h
  | succ n ih => exact Finset.insert_subset_insert _ ih

theorem end_insert (F : Finset X) (n : ℕ) (a : X) :
    endSupport (insert a F) n = insert (leftEmb X a) (endSupport F n) := by
  induction n with
  | zero => exact Finset.map_insert ..
  | succ n ih => rw [endSupport,endSupport,ih,Finset.insert_comm]

theorem end_pos_left (F : Finset X) (n : ℕ) (a : X) :
    pos (endSupport F n) (leftEmb X a) = pos F a := by
  induction n with
  | zero => exact pos_map _ _ _
  | succ n ih =>
    exact (pos_left (F:=endSupport F n) (show leftEmb X a ≤ tip X n from
      (Sum.Lex.inl_lt_inr _ _).le)).trans ih

theorem end_fresh {a : X} (h : a ∉ F) (n : ℕ) : leftEmb X a ∉ endSupport F n := by
  induction n with
  | zero =>
    have e : leftEmb X a ∈ F.map (leftEmb X).toEmbedding ↔ a ∈ F := by
      simp [Finset.mem_map]
    exact mt e.mp h
  | succ n ih =>
    have e : leftEmb X a < tip X n := Sum.Lex.inl_lt_inr _ _
    intro u
    exact (Finset.mem_insert.mp u).elim e.ne ih

variable {s : Finset (X ⊕ₗ ℕ) → B.A} (v : Roots B s)

def padded (s : Finset (X ⊕ₗ ℕ) → B.A) (n : ℕ) (F : Finset X) :=
  s (endSupport F n)

def bound (B : EmbeddingAlgebra α) (s : Finset (X ⊕ₗ ℕ) → B.A) (n j : ℕ) :=
  kappa B (padded s n ∅) j

include v

theorem Roots.padded (n : ℕ) : Roots B (Stages.padded s n) := by
  intro F a h
  simpa only [Stages.padded,end_pos_left,end_insert] using!
    v (endSupport F n) (leftEmb X a) (end_fresh h n)

theorem Roots.end_step (F : Finset X) (n : ℕ) :
    Stages.padded s n F =
      B.app (uWord B (Stages.padded s (n+1) F) (F.card+n)) (Stages.padded s (n+1) F) := by
  have e := v (endSupport F n) (tip X n) (max_fresh (tip_high F n))
  rw [max_pos (tip_high F n),end_card] at e
  exact e

theorem Roots.local_bound (F : Finset X) (n j : ℕ) :
    bound B s n j = kappa B (Stages.padded s n F) (F.card+j) := by
  rw [bound,←crit_uWord,(v.padded n).orbit,crit_uWord]

theorem Roots.below {n j : ℕ} (h : j < n) :
    bound B s n j < B.crit (s ∅) := by
  rw [bound,v.ceiling (endSupport ∅ n),end_card,Finset.card_empty,Nat.zero_add]
  exact kappa_strictMono _ _ h

theorem Roots.stable {n j : ℕ} (h : j < n) :
    bound B s n j = bound B s (n+1) j := by
  rw [bound,bound,v.end_step ∅ n,kappa_app]
  exact B.crit_fix _ _ (by rw [crit_uWord,Finset.card_empty,Nat.zero_add]
                           exact kappa_strictMono _ _ h)

theorem Roots.stable_le {n j m : ℕ} (h : j < n) (l : n ≤ m) :
    bound B s n j = bound B s m j := by
  induction m, l using Nat.le_induction with
  | base => rfl
  | succ k e ih => exact ih.trans (v.stable (by omega))

theorem Roots.padded_agree (F : Finset X) {n j m : ℕ} (h : j < n) (l : n ≤ m) :
    Agree B (bound B s n j) (Stages.padded s m F) (Stages.padded s n F) := by
  induction m, l using Nat.le_induction with
  | base => exact .refl _ _
  | succ k e ih =>
    have t : bound B s n j < B.crit (uWord B (Stages.padded s (k+1) F) (F.card+k)) := by
      rw [v.stable_le h (e.trans (Nat.le_succ _)),v.local_bound F,crit_uWord]
      exact kappa_strictMono _ _ (by omega)
    have q := RealizeAbstractRestriction.drop t (Stages.padded s (k+1) F)
    rw [←v.end_step] at q
    exact q.symm.trans ih

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.padded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.stable_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.padded_agree
