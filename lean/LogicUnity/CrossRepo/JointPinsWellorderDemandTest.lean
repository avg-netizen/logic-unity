import LogicUnity.CrossRepo.JointPinsWellorderDemandFunction

/-!
# First-order detection of generation below a seed bound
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
variable {l r : Set.Iio o} {g : Set.Iio o → Set.Iio o} {v : Self ho}
local notation "J₀" => Horizon.index (Subtype.val z)
local notation "Primary" => Strong.initial (a := z.val) z.prop

theorem read_generates {s : Space o} (h : read (z.val.val s) (V p) = V q) :
    Generates z p q := by
  obtain ⟨n,l⟩ := orbit_cofinal z (max p q)
  letI : Nonempty (Set.Iio (κ n)) := ⟨⟨_,l⟩⟩
  have r := l.trans_le (Horizon.index_strict z.val).le_apply
  let i : Set.Iio (J₀ (κ n)) := ⟨p,(le_max_left ..).trans_lt r⟩
  let k : Set.Iio (J₀ (κ n)) := ⟨q,(le_max_right ..).trans_lt r⟩
  letI : Nonempty O := ⟨p⟩
  let g := Function.invFun (V) ∘ read s ∘ (V)
  refine ⟨g,κ n,inferInstance,i,k,rfl,rfl,((read_image z _ i k s).mp h).mono ?_⟩
  intro t e
  change read s (V (t i).val) = V (t k).val at e
  exact (congrArg (Function.invFun (V)) e).trans (Function.leftInverse_invFun (V).injective _)

theorem generates_read (h : Generates z p q) (u : p < d) (t : q < d) :
    ∃ s : Space o, Mem s (V (padFour ho d)) ∧ read (z.val.val s) (V p) = V q := by
  obtain ⟨g,m⟩ := h
  letI : Nonempty (Set.Iio d) := ⟨⟨_,u⟩⟩
  let i : Set.Iio (J₀ d) := ⟨p,u.trans_le (Horizon.index_strict z.val).le_apply⟩
  let k : Set.Iio (J₀ d) := ⟨q,t.trans_le (Horizon.index_strict z.val).le_apply⟩
  refine ⟨_,clipped_low ho d g,(read_image z _ i k _).mpr ?_⟩
  exact (pair_at z i k m).mono (fun a e => clipped_read ho (a i).prop (a k).prop e)

def Test (ho : IsSuccPrelimit o) (D₀ r y : M) :=
  ∃ p, Level ho p ∧ ¬Mem D₀ p ∧ ∃ s t, Edge r s t ∧ RawValue ho t p y

theorem test_form (ho : IsSuccPrelimit o) :
    Shared (fun v : Fin 3 → M => Test ho (v 0) (v 1) (v 2))
      (fun v : Fin 3 → N => Test ho (v 0) (v 1) (v 2)) := by
  unfold Test
  apply Shared.ex
  apply Shared.conj (Shared.level ho _)
  apply Shared.conj (Shared.neg (Shared.member _ _))
  apply Shared.ex
  apply Shared.ex
  exact Shared.conj (Shared.edge _ _ _) (Shared.raw ho _ _ _)

theorem test_iff {r : Space o} (h : Codes l r z)
    (u : d < a) (t : q < a) (m : padFour ho a ≤ l) :
    Test ho (V d) r (V q) ↔ FromBelow z d q := by
  constructor
  · rintro ⟨p,b,w,s,g,e,v⟩
    obtain ⟨p,rfl⟩ := (level_space ho p).mp b
    obtain ⟨_,rfl⟩ := (h _ _).mp e
    exact ⟨p,le_of_not_gt (fun l => w (level_lt.mpr l)),read_generates z ((raw_space ho ..).mp v)⟩
  rintro ⟨p,w,v⟩
  obtain ⟨s,g,e⟩ := generates_read z v (w.trans_lt u) t
  exact ⟨V p,level_point ho p,fun l => w.not_gt (level_lt.mp l),s,_,
    (h _ _).mpr ⟨(H).increasing m g,rfl⟩,(raw_space ho ..).mpr e⟩

#print axioms read_generates
#print axioms generates_read
#print axioms test_form
#print axioms test_iff

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
