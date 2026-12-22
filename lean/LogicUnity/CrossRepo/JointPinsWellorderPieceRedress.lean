import LogicUnity.CrossRepo.JointPinsWellorderPieceAll

/-!
# Every natural-number name reaches an original point by a finite omission word
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {i n k : ℕ} {w : List ℕ}

open Reindex (route)
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb finsetEmb)
variable {B : EmbeddingAlgebra.{0,v} ℕ} (b : B.A)
local notation "names" => Limit.Obj («D»:=B) b
local notation "reindex" => Limit.relabel («D»:=B) b
local notation "baseName" => Limit.anchor («D»:=B) b
local notation "omit₁" => Limit.step («D»:=B) b
local notation "functor₀" => @Limit.pred B b

def routing (w : List ℕ) : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono _ (Reindex.strict w)

theorem fill (p : ℕ ↪o X) (h : ∀ i < n, p i ∈ F) :
    ∃ w, ∀ i < n, route w i = pos F (p i) := by
  let f := fun i => if i < n then pos F (p i) else F.card + i
  have m : StrictMono f := by
    intro i j l
    unfold f
    split
    · rename_i t
      split
      · exact pos_less (h i t) (p.strictMono l)
      exact (pos_lt (h i t)).trans_le (Nat.le_add_right ..)
    split <;> omega
  obtain ⟨w,q⟩ := Reindex.approximate m n
  exact ⟨w,fun i l => (q i l.le).trans (if_pos l)⟩

theorem reroute (p : ℕ ↪o X) (x : names ℕ) (l : Limit.supp x ⊆ Finset.range n)
    (h : ∀ i < n, p i ∈ F) :
    ∃ u : names F, ∃ w, reindex p x = reindex (finsetEmb F) u ∧
      reindex (routing w) x = reindex (enumerate F) u := by
  obtain ⟨y,rfl⟩ := Limit.supp_cond (finsetEmb (Finset.range n)) x
    (fun i t => ⟨⟨_,l t⟩,rfl⟩)
  let f : (Finset.range n) ↪o F := OrderEmbedding.ofStrictMono
    (fun a => (⟨p a.val,h _ (Finset.mem_range.mp a.prop)⟩ : F))
    (fun _ _ t => p.strictMono t)
  obtain ⟨w,g⟩ := fill p h
  refine ⟨reindex f y,w,?_,?_⟩
  · rw [← Limit.relabel_comp,← Limit.relabel_comp]
    rfl
  rw [← Limit.relabel_comp,← Limit.relabel_comp]
  apply (Limit.map_essential functor₀ y _ _).mpr
  exact fun a _ => g a.val (Finset.mem_range.mp a.prop)

theorem common_words (p q : ℕ ↪o X) {x y : names ℕ}
    (h : reindex p x = reindex q y) :
    ∃ w v, reindex (routing w) x = reindex (routing v) y := by
  obtain ⟨n,t⟩ := Limit.covers_range 0 (Limit.supp x ∪ Limit.supp y)
  let F := (Finset.range n).image p ∪ (Finset.range n).image q
  obtain ⟨u,w,e,f⟩ := reroute b (n:=n) (F:=F) p x (Finset.subset_union_left.trans t)
    (fun i l => Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_range.mpr l)))
  obtain ⟨a,v,r,s⟩ := reroute b (n:=n) (F:=F) q y (Finset.subset_union_right.trans t)
    (fun i l => Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_range.mpr l)))
  have d := (reindex (finsetEmb F)).injective (e.symm.trans (h.trans r))
  exact ⟨w,v,by rw [f,s,d]⟩

theorem original_word (w : List ℕ) (n : ℕ) :
    ∃ i, reindex (routing w) (baseName n) = baseName i := by
  induction w with
  | nil => exact ⟨n,Limit.relabel_id _⟩
  | cons k w ih =>
    obtain ⟨i,e⟩ := ih
    refine ⟨omit₁ k i,?_⟩
    change reindex (compEmb (skipEmb k) (routing w)) _ = _
    rw [Limit.relabel_comp,e,Limit.anchor_step]

theorem reaches_point (x : names ℕ) :
    ∃ w i, reindex (routing w) x = baseName i := by
  obtain ⟨n,p,g⟩ := Limit.generated x
  obtain ⟨w,v,h⟩ := common_words b _ _ g
  obtain ⟨i,e⟩ := original_word b v n
  exact ⟨w,i,h.trans e⟩

#print axioms fill
#print axioms reroute
#print axioms common_words
#print axioms original_word
#print axioms reaches_point

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
