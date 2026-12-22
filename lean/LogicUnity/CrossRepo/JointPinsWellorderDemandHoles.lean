import LogicUnity.CrossRepo.JointPinsWellorderDemandTransport

/-!
# Reading supports while keeping a specified finite set unrestricted
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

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
variable {r : X → ℕ}

theorem pos_diff (v : K ⊆ F) (x : X) : pos F x = pos K x + pos (F \ K) x := by
  have e : F = K ∪ F \ K := by
    ext y
    simp only [Finset.mem_union,Finset.mem_sdiff]
    exact ⟨fun l => or_iff_not_imp_left.mpr (fun t => ⟨l,t⟩),
      fun m => m.elim (fun u => v u) And.left⟩
  unfold pos
  conv => lhs; rw [e, Finset.filter_union]
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr ?_)
  intro b p q
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp q).1).2 (Finset.mem_filter.mp p).1

def Outside (K : Finset X) (r : X → ℕ) (a : Height z X) :=
  ∀ c ∉ K, need z a c ≤ κ (r c)

theorem outside_admits (v : K ⊆ F) (h : Outside z K r ((R).put F a)) :
    Admits z (pos K) r (F \ K) a := by
  intro c p
  obtain ⟨l,t⟩ := Finset.mem_sdiff.mp p
  have q := h c t
  rwa [need_inside z a l,pos_diff v,← tier_iff] at q

theorem outside_word (p : Insertions F G w) (h : Outside z K r ((R).put F a)) :
    Outside z K r ((R).put G (routeAt w a)) := by rwa [put_word z p]

theorem fresh_diff (v : K ⊆ F) (l : x ∉ F) : insert x F \ K = insert x (F \ K) := by
  have h : x ∉ K := fun u => l (v u)
  ext y
  by_cases t : y = x
  · simp [t,h]
  simp [t]

variable [WellFoundedLT X] [Countable X]

noncomputable def keep (K : Finset X) (r : X → ℕ) (T : SmallSet O) (F : Finset X) (a : O) :=
  walk z (pos K) r T (F \ K) a

theorem keep_word (p : Insertions F G w) (v : K ⊆ F) (h : Outside z K r ((R).put F a))
    (s : Available z T a) :
    keep z K r T G (routeAt w a) = keep z K r T F a := by
  induction p with
  | nil => rfl
  | @next G w x p u ih =>
    have b : K ⊆ G := v.trans p.sub
    refine Eq.trans ?_ ih
    change keep z K r T (insert x G) ((U) (pos G x) (routeAt w a)) = _
    rw [keep,keep,fresh_diff b u,pos_diff b x]
    exact walk_splice z (fun _ _ l => pos_mono K l)
      (fun q => u (Finset.mem_sdiff.mp q).1) (s _) (outside_admits z b (outside_word z p h))

#print axioms pos_diff
#print axioms outside_admits
#print axioms outside_word
#print axioms fresh_diff
#print axioms keep_word

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
