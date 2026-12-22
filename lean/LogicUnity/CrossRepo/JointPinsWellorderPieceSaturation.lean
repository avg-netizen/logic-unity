import LogicUnity.CrossRepo.JointPinsWellorderPieceDecode

/-!
# The least closure of critical points under shifts and partial inverses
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

def Saturated (a : O) := ∃ w i, routeAt w a = (γ) i

theorem saturated_of_equal {u : obj X} (e : level z L u = (R).put F a) :
    Saturated z a := by
  have g := pin_level z L u
  rw [e,Insertion.push_put,point,read] at g
  let P := F.map (pinAt X).toEmbedding
  let G := (Limit.rep u).val.1
  obtain ⟨v,t⟩ := insertions_exist (show P ⊆ P ∪ G from Finset.subset_union_left)
  obtain ⟨w,r⟩ := insertions_exist (show G ⊆ P ∪ G from Finset.subset_union_right)
  refine ⟨v,Windows.pass L w (Limit.rep u).val.2,?_⟩
  rw [gamma_pass]
  apply (Direct.level_strict z (P ∪ G)).injective
  rw [put_word z t,put_word z r]
  exact g

theorem decoded_closed (u : obj ℕ) : Saturated z (decode z L u) := by
  obtain ⟨n,h⟩ := orbit_cofinal z (decode z L u)
  exact saturated_of_equal z L ((decode_ok z L u).symm.trans (embed_at z h))

theorem decoded_skip (a : O) (i : ℕ) :
    (U) i a ∈ Set.range (decode z L) ↔ a ∈ Set.range (decode z L) := by
  constructor
  · rintro ⟨u,h⟩
    have t : i ∉ Limit.supp u := by
      intro m
      have w := (weight_active z L u i).mpr m
      rw [← decode_weight,h,demand_hole] at w
      exact w rfl
    have g (c) (v : c ∈ Limit.supp u) : c ∈ Set.range (skipEmb i) := by
      rcases lt_trichotomy c i with b|rfl|b
      · exact ⟨c,show skipAt i c = c from if_pos b⟩
      · exact (t v).elim
      refine ⟨c-1,show skipAt i (c-1) = c from ?_⟩
      rw [skipAt,if_neg (by omega)]
      omega
    obtain ⟨v,rfl⟩ := Limit.supp_cond _ _ g
    rw [decode_skip] at h
    exact ⟨_,((A).act_strictMono (D i)).injective h⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,decode_skip z L u i⟩

theorem decoded_word (a : O) (w : List ℕ) :
    routeAt w a ∈ Set.range (decode z L) ↔ a ∈ Set.range (decode z L) := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (decoded_skip z L _ i).trans ih

theorem decode_range (a : O) : a ∈ Set.range (decode z L) ↔ Saturated z a := by
  refine ⟨by rintro ⟨u,rfl⟩; exact decoded_closed z L u,?_⟩
  rintro ⟨w,i,t⟩
  rw [← decoded_word z L a w,t]
  exact ⟨_,decode_anchor z L i⟩

theorem saturated_skip (a : O) (i : ℕ) : Saturated z ((U) i a) ↔ Saturated z a := by
  let L₀ := leveled_of_F (Strong.total (a:=z.val) z.prop)
  rw [← decode_range z L₀,← decode_range z L₀,decoded_skip]

theorem saturated_least (S : Set O) (h : ∀ i, (γ) i ∈ S)
    (v : ∀ a i, (U) i a ∈ S → a ∈ S) {a : O} (p : Saturated z a) : a ∈ S := by
  obtain ⟨w,i,e⟩ := p
  have t : routeAt w a ∈ S := e.symm ▸ h i
  clear e
  induction w with
  | nil => exact t
  | cons j w ih => exact ih (v _ j t)

#print axioms saturated_of_equal
#print axioms decoded_closed
#print axioms decoded_skip
#print axioms decoded_word
#print axioms decode_range
#print axioms saturated_skip
#print axioms saturated_least

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
