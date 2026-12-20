import LogicUnity.CrossRepo.StableCeilingWrite

namespace LogicUnity.CrossRepo.StableCeiling

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open RawNumericLeaves RawStablePrefixAccess RawPersistentPrefix
open RawCompletionConfluence RawNormalizationReduction
open BOPath.Projection
open JointPinsFullDemandReduction (allRankSup)
open scoped Ordinal
open Relation
private abbrev O := Ordinal.{0}

variable {P Q R U V D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {w : ℕ → Pat} {f : ℕ → O}

open RawCompletionPrefix RawCompletionNormal RawStableSweep RawStableCopy RawOrderedCopy
open RawAffineTransient RawCompletionLocality RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two (index_map)
variable {Z B X : Pat} {t s r : Row × ℕ} {p d h : ℕ}

open RawReplicaCompletion
variable {u v w z c l b q : ℕ} {S T : Row} {Y C A : Pat}

/-!
# Reading paired lists of names and rows
-/
section Lists
variable {α β : Type} {L L' : List α} {K K' : List β} {F G : α → β → Prop}

theorem pair_append (g : List.Forall₂ F L K) (e : List.Forall₂ F L' K') :
    List.Forall₂ F (L++L') (K++K') := by
  induction g with
  | nil => exact e
  | cons h _ ih => exact .cons h ih

theorem pair_dropLast (g : List.Forall₂ F L K) : List.Forall₂ F L.dropLast K.dropLast := by
  rw [List.dropLast_eq_take,List.dropLast_eq_take,g.length_eq]
  exact List.forall₂_take _ g

theorem pair_imp (g : List.Forall₂ F L K) (h : ∀ x ∈ L, ∀ y, F x y → G x y) :
    List.Forall₂ G L K := by
  induction g with
  | nil => exact .nil
  | cons e _ ih =>
    exact .cons (h _ (List.mem_cons_self ..) _ e) (ih fun x m => h x (List.mem_cons_of_mem _ m))

theorem pair_opt {f : α → Option β} (g : List.Forall₂ (fun x y => f x=some y) L K) :
    optMap f L=some K := by
  induction g with
  | nil => rfl
  | cons e _ ih => simp only [optMap,e,ih]

end Lists

def Reads (t s r : Row × ℕ) : Prop := s.2 = r.2 ∧ List.Forall₂ (Writes t) s.1 r.1

theorem Reads.of_remap (e : remap t s=some r) : Reads t s r := by
  unfold remap at e
  obtain ⟨R,h,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨rfl,ap_rel h⟩

theorem Reads.to_remap (g : Reads t s r) (tag : RowAt n t) (pos : 0 < cutLo t) :
    remap t s=some r := by
  have sz := tag.step_fits
  unfold cutLo at pos
  rw [remap,ap,if_neg (by omega),pair_opt g.2,g.1]
  rfl

theorem read_iff (tag : RowAt n t) (pos : 0 < cutLo t) :
    optMap (remap t) B = some D ↔ List.Forall₂ (Reads t) B D :=
  ⟨fun g => List.Forall₂.imp (fun _ _ h => Reads.of_remap h) (optMap_rel _ g),
   fun g => pair_opt (List.Forall₂.imp (fun _ _ e => e.to_remap tag pos) g)⟩

theorem Reads.suitable_iff (g : Reads t s r) : suitable r.1 = suitable s.1 := by
  simp only [suitable,g.2.length_eq]

theorem Reads.gaps (g : Reads t s r) (u : RowAt i s) :
    Writes t (gapLo s) (gapLo r) ∧ Writes t (gapHi s) (gapHi r) := by
  have b := u.step_fits
  have e := g.2.length_eq
  unfold gapLo gapHi
  rw [←g.1,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
  exact ⟨g.2.get _ _,g.2.get _ _⟩

theorem Reads.pred (g : Reads t s r) (u : RowAt i s) :
    Writes t (fromEnd s.1 3) (fromEnd r.1 3) := by
  have sz := u.nontrivial
  have e := g.2.length_eq
  unfold fromEnd
  rw [←e,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
  exact g.2.get _ _

theorem reads_early (g : List.Forall₂ (Writes t) S T) (tag : RowAt n t)
    (low : cutLo t < p) (high : p ≤ cutHi t) (bound : ∀ x∈S, x < p) (d : ℕ) :
    List.Forall₂ (Writes (mapRow (sh p d) t)) S (T.map (sh p d)) :=
  List.forall₂_map_right_iff.mpr (pair_imp g (fun x mem _ e => e.early tag low high (bound x mem) d))

theorem Reads.early (g : Reads t s r) (tag : RowAt n t) (low : cutLo t < p) (high : p ≤ cutHi t)
    (bound : ∀ x∈s.1, x < p) (d : ℕ) :
    Reads (mapRow (sh p d) t) s (mapRow (sh p d) r) :=
  ⟨g.1,reads_early g.2 tag low high bound d⟩

theorem Reads.late (g : Reads t s r) (tag : RowAt n t) (low : cutLo t < p)
    (high : p ≤ cutHi t) (d : ℕ) :
    Reads (mapRow (sh p d) t) (mapRow (sh p d) s)
      (mapRow (sh p d) (mapRow (sh (n+p-cutLo t) d) r)) := by
  refine ⟨g.1,?_⟩
  simp only [mapRow,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  exact List.Forall₂.imp (fun _ _ e => e.inside tag low high d) g.2

theorem Reads.core (g : Reads t s r) (e : List.Forall₂ (Writes t) S T) :
    List.Forall₂ (Writes t) (completedCore s S) (completedCore r T) := by
  rw [completedCore,completedCore,g.1]
  exact pair_append (pair_append (List.forall₂_take _ g.2) e)
    (pair_dropLast (List.forall₂_drop _ g.2))

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.read_iff
#print axioms LogicUnity.CrossRepo.StableCeiling.Reads.gaps
#print axioms LogicUnity.CrossRepo.StableCeiling.Reads.pred
#print axioms LogicUnity.CrossRepo.StableCeiling.Reads.late
#print axioms LogicUnity.CrossRepo.StableCeiling.Reads.core

