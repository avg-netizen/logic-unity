import LogicUnity.CrossRepo.JointPinsWellorderPieceEffective

/-!
# The insertion functor preserves intersections and pullbacks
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

open scoped Classical
open Bounds Windows
variable {P₀ : Type w} (s : Insertion P₀) {j : ℕ} {a₁ : P₀}
local notation "DX" => s.diagram X
local notation "DY" => s.diagram Y
variable {s}
variable (h : Effective s)

theorem footprint_map (p : X ↪o Y) (F : Finset X) (a : P₀) :
    footprint s (F.map p.toEmbedding) a = (footprint s F a).map p.toEmbedding := by
  rw [footprint,footprint,Finset.filter_map]
  congr 1
  exact Finset.filter_congr (fun x _ => by
    change Uses s a (pos (F.map p.toEmbedding) (p x)) ↔ Uses s a (pos F x)
    rw [pos_map])

theorem Effective.supp_push (p : X ↪o Y) (x : (DX).Total) :
    h.supp (s.push p x) = (h.supp x).map p.toEmbedding := by
  obtain ⟨F,a,rfl⟩ := (DX).full x
  rw [Insertion.push_put,h.supp_put,h.supp_put,footprint_map]

theorem Effective.in_range (p : X ↪o Y) (y : (DY).Total) :
    y ∈ Set.range (s.push p) ↔ ∀ i ∈ h.supp y, i ∈ Set.range p := by
  constructor
  · rintro ⟨x,rfl⟩ i
    rw [h.supp_push]
    intro m
    obtain ⟨j,_,e⟩ := Finset.mem_map.mp m
    exact ⟨j,e⟩
  intro m
  obtain ⟨⟨F,n⟩,g⟩ := Limit.in_image p (h.supp y,0) m
  obtain ⟨a,d⟩ := h.on_supp y
  have l : F.map p.toEmbedding = h.supp y := congrArg Prod.fst g
  exact ⟨(DX).put F a,by rw [Insertion.push_put,l,d]⟩

theorem Effective.agree (p q : X ↪o Y) (x : (DX).Total) :
    s.push p x = s.push q x ↔ ∀ i ∈ h.supp x, p i = q i := by
  constructor
  · intro t
    have e := congrArg (Effective.supp h) t
    rw [h.supp_push,h.supp_push] at e
    exact fun _ m => Limit.map_eq_at e m
  intro t
  obtain ⟨a,d⟩ := h.on_supp x
  have r := congrArg (s.push p) d
  have m := congrArg (s.push q) d
  rw [Insertion.push_put,Limit.image_eq t] at r
  rw [Insertion.push_put] at m
  exact r.symm.trans m

theorem Effective.unique_label (x : (DX).Total) : ∃! a, (DX).put (h.supp x) a = x := by
  obtain ⟨a,t⟩ := h.on_supp x
  exact ⟨a,t,fun _ l => (DX).injective (s.cancel h.inj) _ (l.trans t.symm)⟩

variable {W₀ : Type} [LinearOrder W₀]

include h in
theorem Effective.pullback (p : X ↪o Z) (q : Y ↪o Z) (l : W₀ ↪o X) (r : W₀ ↪o Y)
    (c : ∀ a, p (l a) = q (r a)) (d : ∀ i j, p i = q j → ∃ a, l a = i ∧ r a = j)
    {x : (DX).Total} {y : (DY).Total} (t : s.push p x = s.push q y) :
    ∃! a, s.push l a = x ∧ s.push r a = y := by
  have u := congrArg (Effective.supp h) t
  rw [h.supp_push,h.supp_push] at u
  have m : x ∈ Set.range (s.push l) := by
    apply (h.in_range l x).mpr
    intro i b
    have e : p i ∈ (h.supp y).map q.toEmbedding :=
      u ▸ (Finset.mem_map.mpr ⟨i,b,rfl⟩ : p i ∈ (h.supp x).map p.toEmbedding)
    obtain ⟨j,_,k⟩ := Finset.mem_map.mp e
    obtain ⟨a,v,_⟩ := d i j k.symm
    exact ⟨a,v⟩
  obtain ⟨a,v⟩ := m
  refine ⟨a,⟨v,?_⟩,fun b k => s.push_inj l (s.cancel h.inj) (k.1.trans v.symm)⟩
  apply s.push_inj q (s.cancel h.inj)
  rw [← t,← v,Insertion.push_comp,Insertion.push_comp,h.agree]
  exact fun i _ => (c i).symm

#print axioms footprint_map
#print axioms Effective.supp_push
#print axioms Effective.in_range
#print axioms Effective.agree
#print axioms Effective.unique_label
#print axioms Effective.pullback

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
