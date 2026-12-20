import LogicUnity.CrossRepo.JointPinsFullLimitWidth

/-!
Moving a single inessential point

At equal rank in the common remainder, the two extensions differ by
comparing consecutive omissions of the same input.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type v} [LinearOrder X] {Y : Type*} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}

theorem swap_silent (h : a ∉ F) (k : b ∉ F) (l : a < b)
    (r : pos F a = pos F b) (u : ¬Care z n (pos F a)) :
    Twin z (insert a F,n) (insert b F,n) := by
  have v : b ∉ insert a F := by simp [l.ne',k]
  have w : a ∉ insert b F := by simp [l.ne,h]
  have x : grow z (insert b (insert a F)) (insert a F,n) =
      (insert b (insert a F),step z (pos F a+1) n) := by
    rw [insert_any,included z (t:=(insert a F,n)) (Finset.Subset.refl _),
      fresh z v,pos_right h l,r]
  have y : grow z (insert a (insert b F)) (insert b F,n) =
      (insert a (insert b F),step z (pos F a) n) := by
    rw [insert_any,included z (t:=(insert b F,n)) (Finset.Subset.refl _),
      fresh z w,pos_left l.le]
  rw [Finset.insert_comm] at x
  have c : insert a F ⊆ insert a (insert b F) :=
    Finset.insert_subset_insert a (Finset.subset_insert _ _)
  have d := Finset.subset_insert a (insert b F)
  exact (twin_common z c d).mpr (by rw [x,y,of_not_not u])

theorem image_eq (h : ∀ b ∈ F, e b = d b) : F.map e.toEmbedding = F.map d.toEmbedding := by
  rw [Finset.map_eq_image,Finset.map_eq_image]
  exact Finset.image_congr fun x m => h x m

theorem at_new (e : X ↪o Y) (l : a ∈ F) :
    F.map e.toEmbedding = insert (e a) ((F.erase a).map e.toEmbedding) := by
  conv_lhs => rw [←Finset.insert_erase l]
  rw [Finset.map_insert]
  rfl

theorem before_new (e : X ↪o Y) (l : a ∈ F) :
    pos ((F.erase a).map e.toEmbedding) (e a) = pos F a := by
  rw [pos_map,←pos_left (b:=a) le_rfl,Finset.insert_erase l]

theorem replace_one (l : a ∈ F) (o : e a < d a)
    (h : ∀ b ∈ F, b ≠ a → e b = d b) (u : ¬Care z n (pos F a)) :
    Twin z (map e (F,n)) (map d (F,n)) := by
  let G := (F.erase a).map e.toEmbedding
  have g : G = (F.erase a).map d.toEmbedding :=
    image_eq fun b m => h b (Finset.mem_erase.mp m).2 (Finset.mem_erase.mp m).1
  have p : e a ∉ G := by
    change e.toEmbedding a ∉ (F.erase a).map e.toEmbedding
    simp
  have q : d a ∉ G := by
    rw [g]
    change d.toEmbedding a ∉ (F.erase a).map d.toEmbedding
    simp
  have i : pos G (e a) = pos F a := before_new e l
  have j : pos G (d a) = pos F a := by rw [g,before_new d l]
  have t := swap_silent z p q o (i.trans j.symm) (n:=n) (i.symm ▸ u)
  change Twin z (F.map e.toEmbedding,n) (F.map d.toEmbedding,n)
  rw [at_new e l,at_new d l,←g]
  exact t

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.swap_silent
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.image_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.before_new
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.replace_one
