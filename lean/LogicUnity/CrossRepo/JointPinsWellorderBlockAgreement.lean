import LogicUnity.CrossRepo.JointPinsWellorderBlockOmit

/-!
# Transport of bounded agreement and the restriction of a finite reindexing
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "C" => universeComp ho
local notation "B" => movers z
local notation "R" => Self ho
local notation "jumps" => motions («B»:=universeAlgebra ho) z
open RealizeAbstractRestriction
variable {n i j k : ℕ}
local notation "Y₀" => X ⊕ₗ ℕ
local notation "W₀" => Stage z (X ⊕ₗ ℕ)
local notation "G₀" => Stage z X
variable {f g : ℕ → ℕ}

theorem put_agree {u v : Self ho} {d : Set.Iio o} (h : EqualBelow d u v)
    (F : Finset X) (x : Stage z X) (l : height z x < (ordinals z X).put F d) :
    action z ((B X).put F u) x = action z ((B X).put F v) x := by
  have e : Codes d (graphAt u.val d) v := by
    intro a b
    rw [codes_graph u d a b]
    exact and_congr_right fun t => by rw [h a t]
  have c := (represents_iff z F v _ _).mpr e
  have q := (represents_iff z F u _ _).mpr (codes_graph u d)
  exact ((q x _).mp ((c x _).mpr ⟨(rank_lt_level z ..).mp l,rfl⟩)).2

noncomputable def rankMove (h : StrictMono f) (v : f ≠ id) : Move z X :=
  (B X).put ∅ (Reindex.arrow z h v)

theorem rankMove_agree (h : StrictMono f) (v : f ≠ id) (p : StrictMono g) (w : g ≠ id)
    (l : ∀ j < n, f j = g j) (x : Stage z X) (t : height z x < threshold z X n) :
    action z (rankMove z h v) x = action z (rankMove z p w) x :=
  put_agree z ((Reindex.arrow_agree z h v p w n).mpr l) ∅ x t

theorem rankMove_comp (h : StrictMono f) (v : f ≠ id) (p : StrictMono g) (w : g ≠ id)
    (s : f ∘ g ≠ id) :
    compose z (rankMove z (X:=X) h v) (rankMove z p w) = rankMove z (h.comp p) s := by
  rw [rankMove,rankMove,rankMove,compose_put,Reindex.arrow_comp _ _ _ _ _ s]

theorem rankMove_omit (i : ℕ) :
    rankMove z (X:=X) (skipAt_mono i) (Reindex.omit_ne i) = shift z i := by
  rw [rankMove,Reindex.arrow_skip,shift]

open Reindex (route strict)

theorem finite_old (l : List ℕ) (v : route l ≠ id) (x : Stage z X) :
    reindex z (strict l) (block z x) = block z (action z (rankMove z (strict l) v) x) := by
  induction l with
  | nil => exact (v rfl).elim
  | cons i l ih =>
    change reindex z ((skipAt_mono i).comp (strict l)) _ =
      block z (action z (rankMove z ((skipAt_mono i).comp (strict l)) v) x)
    by_cases e : route l = id
    · have w : route (i::l) = skipAt i := by rw [route,e]; rfl
      have q : ∀ {f : ℕ → ℕ} (h : StrictMono f) (u : f ≠ id), f = skipAt i →
          reindex z h (block z x) = block z (action z (rankMove z h u) x) := by
        rintro _ _ _ rfl
        rw [rankMove_omit]
        exact (omit_follows z i).old x
      exact q (strict (i::l)) v w
    rw [← reindex_comp z (skipAt_mono i) (strict l),ih e,← rankMove_comp z (skipAt_mono i) (Reindex.omit_ne i) (strict l) e,
      rankMove_omit,action_compose]
    exact (omit_follows z i).old _

#print axioms put_agree
#print axioms rankMove_agree
#print axioms rankMove_comp
#print axioms rankMove_omit
#print axioms finite_old

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
