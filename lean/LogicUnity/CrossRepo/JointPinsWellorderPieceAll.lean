import LogicUnity.CrossRepo.JointPinsWellorderPieceSaturation

/-!
# Characterization on every input order using the same closure of critical points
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
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}
local notation "R" => ordinals z X
local notation "routeAt" => Windows.ground z
local notation "origin" => zeroAt z
open AppDyadicCritical
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb)
variable (L : Leveled)
local notation "γ" => RealizeAbstractTables.gamma A z
local notation "LS" => RealizeQiUniversality.initial L
local notation "gen₀" => RealizeQiUniversality.root L
local notation "raw" => Limit.RawName («D»:=LS) gen₀
local notation "obj" => Limit.Obj («D»:=LS) gen₀
local notation "lt₀" => @Limit.Less X _ LS gen₀
local notation "rename₀" => Limit.relabel («D»:=LS) gen₀
local notation "cp" => @Limit.pred LS gen₀
local notation "pin" => Limit.axis («D»:=LS) gen₀
local notation "NatOrd" => ordinals z ℕ
local notation "rootName" => Limit.anchor («D»:=LS) gen₀
variable {m : ℕ}

open RnDilatorIteratedCollapse (finsetEmb)

def enumerate (F : Finset X) : F ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun a => pos F a.val) (fun a _ l => pos_less a.prop l)

theorem enumerate_all (F : Finset X) :
    F.attach.map (enumerate F).toEmbedding = Finset.range F.card := by
  ext i
  rw [Finset.mem_map,Finset.mem_range]
  constructor
  · rintro ⟨a,_,rfl⟩
    exact pos_lt a.prop
  intro h
  obtain ⟨a,l,rfl⟩ := Limit.exists_pos h
  exact ⟨⟨a,l⟩,Finset.mem_attach ..,rfl⟩

theorem all_attached (F : Finset X) :
    F.attach.map (finsetEmb F).toEmbedding = F := by
  ext x
  rw [Finset.mem_map]
  exact ⟨by rintro ⟨a,_,rfl⟩; exact a.prop,fun u => ⟨⟨x,u⟩,Finset.mem_attach ..,rfl⟩⟩

theorem realize_saturated (F : Finset X) (t : a < κ F.card) (h : Saturated z a) :
    (R).put F a ∈ Set.range (level z L) := by
  obtain ⟨b,rfl⟩ := (decode_range z L _).mpr h
  have r := (decode_ok z L b).symm.trans (embed_at z t)
  have w (i) (v : i ∈ Limit.supp b) : i ∈ Set.range (enumerate F) := by
    rw [← level_supp z L,r] at v
    have u := support_sub z _ _ v
    rw [← enumerate_all] at u
    obtain ⟨c,_,e⟩ := Finset.mem_map.mp u
    exact ⟨c,e⟩
  obtain ⟨b',e⟩ := Limit.supp_cond _ _ w
  have p : level z L b' = (ordinals z F).put F.attach (decode z L b) := by
    apply (height_push z (enumerate F)).injective
    rw [← level_map,e,r,Insertion.push_put,enumerate_all]
  refine ⟨rename₀ (finsetEmb F) b',?_⟩
  rw [level_map,p,Insertion.push_put,all_attached]

theorem put_iff (F : Finset X) (a : O) :
    (R).put F a ∈ Set.range (level z L) ↔ a < κ F.card ∧ Saturated z a := by
  refine ⟨?_,fun h => realize_saturated z L F h.1 h.2⟩
  rintro ⟨u,t⟩
  exact ⟨(below_threshold z _ _).mp (t ▸ level_low z L u),saturated_of_equal z L t⟩

theorem range_iff (y : Height z X) :
    y ∈ Set.range (level z L) ↔ y < threshold z X 0 ∧ Saturated z (label z y) := by
  have h := put_iff z L (support z y) (label z y)
  rwa [← below_threshold,label_ok] at h

theorem trace_saturated (u : obj X) : Saturated z (trace z L u) :=
  saturated_of_equal z L (F:=Limit.supp u) (u:=u) rfl

theorem exact_iff : Limit.Exact («D»:=LS) gen₀ ↔ ∀ a : O, Saturated z a → a ∈ Set.range (γ) := by
  rw [← Limit.onto_iff]
  constructor
  · intro h a t
    obtain ⟨u,rfl⟩ := (decode_range z L a).mpr t
    obtain ⟨i,rfl⟩ := h u
    exact ⟨i,(decode_anchor z L i).symm⟩
  intro h u
  obtain ⟨i,e⟩ := h _ (decoded_closed z L u)
  exact ⟨i,(decode_strict z L).injective ((decode_anchor z L i).trans e)⟩

#print axioms enumerate_all
#print axioms all_attached
#print axioms realize_saturated
#print axioms put_iff
#print axioms range_iff
#print axioms trace_saturated
#print axioms exact_iff

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
