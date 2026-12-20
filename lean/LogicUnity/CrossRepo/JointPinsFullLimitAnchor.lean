import LogicUnity.CrossRepo.JointPinsFullLimitPure
import LogicUnity.CrossRepo.JointPinsFullLimitOmega
import LogicUnity.CrossRepo.JointPinsFullLimitPrefix

/-!
Recovering the pointed action at ω

Write n on any sufficiently long initial segment. Its value is
independent of the length. Reindexing by the ith omission acts by Jᵢ.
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
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
variable {z} {o : Obj z X} {v₀ : State (Room X)}
open RnDilatorIteratedCollapse (Predilator Dilator Trace Psi psi_wellFounded normalForm_exists_unique)
variable {k l : ℕ}

def skipEmb (i : ℕ) : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono _ (skipAt_mono i)

theorem fit (h : n < ax k) : Bounded z (Finset.range k,n) := by
  change n < ax (Finset.range k).card
  rwa [Finset.card_range]

theorem extend_range (h : n < ax k) (l : k ≤ m) :
    Twin z (Finset.range m,n) (Finset.range k,n) := by
  induction m, l using Nat.le_induction with
  | base => exact twin_self _ _
  | succ m hm ih =>
    have u := twin_add z (Finset.range m,n) m
    rw [fresh z Finset.notMem_range_self,end_pos,
      fixed z (h.trans_le ((kappa_strictMono D z).monotone hm)),←Finset.range_add_one] at u
    exact u.trans ih

variable (z) in
theorem enough (n : ℕ) : n < ax (n+1) :=
  (Nat.lt_succ_self _).trans_le ((kappa_strictMono D z).id_le _)

def anchor (z : D.A) (n : ℕ) : Obj z ℕ := direct (fit (enough z n))

theorem anchor_at (h : n < ax k) : anchor z n = direct (fit h) := by
  apply (direct_eq _ _).mpr
  exact (le_total k (n+1)).elim (extend_range h) (fun l => (extend_range (enough z n) l).symm)

theorem anchor_mono (z : D.A) : StrictMono (anchor z) := by
  intro i j l
  have u := enough z j
  rw [anchor_at (l.trans u),anchor_at u,direct_lt,fiber]
  exact l

variable (z) in
theorem omit_step (h : i ≤ k) (n : ℕ) :
    add z (map (skipEmb i) (Finset.range k,n)) i = (Finset.range (k+1),step z i n) := by
  have u : Ordered (id : ℕ → ℕ) k := fun _ _ l _ => l
  have a : (Finset.range k).map (skipEmb i).toEmbedding = prior (id ∘ skipAt i) k :=
    Finset.map_eq_image _ _
  have b : prior (id : ℕ → ℕ) (k+1) = Finset.range (k+1) := Finset.image_id
  change add z ((Finset.range k).map (skipEmb i).toEmbedding,n) (id i) = _
  rw [a,fresh z (u.omitted h),u.where_inserted h,←prior_early h,b]

variable (z) in
theorem anchor_step (i n : ℕ) :
    relabel z (skipEmb i) (anchor z n) = anchor z (step z i n) := by
  let k := max i (n+1)
  have u : i ≤ k := le_max_left _ _
  have h : n < ax k := (enough z n).trans_le ((kappa_strictMono D z).monotone (le_max_right _ _))
  have q := increasing z i h
  rw [base,skipAt,if_neg u.not_gt] at q
  rw [anchor_at h,direct_map,anchor_at q,direct_eq]
  have t := twin_add z (map (skipEmb i) (Finset.range k,n)) i
  rw [omit_step z u] at t
  exact t.symm

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.extend_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.anchor_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.anchor_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.omit_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.anchor_step
