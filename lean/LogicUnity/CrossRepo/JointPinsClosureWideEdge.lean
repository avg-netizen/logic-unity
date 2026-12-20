import LogicUnity.CrossRepo.JointPinsClosureWideCopy

/-!
# Starting the response cuts and treating their exceptional rows

A first cut can be chosen two steps above the lower endpoint.
The common roof itself cannot move down there, because it already
has a nontrivial proper movement. Thus the exceptional case never
needs any proper input beyond the common endpoint.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg



variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ}

variable {δ : Ω}

theorem RestartObstruction.first_cut (U : RestartObstruction q d t δ) :
    ∃ b, ProperCut (o) d b t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder d
  obtain ⟨b,s⟩ := exists_covBy_of_noMaxOrder p
  have L := ((FiniteLayer.base d).next w).next s
  have k := NearLayer.apart (.inr L) U.far
  have M := U.limit.first_move hreg (s.le.trans k.le)
    U.base.bound w s
  refine ⟨_,w.lt.trans s.lt,k.le,L.level,?_,?_⟩
  · rintro ⟨a,H⟩
    exact M.1.ne (U.quiet_at hreg H k.le _ _ _ M.2 rfl 1 (by decide) U.limit.1.le)
  intro n x y e _ v i j g l N
  exact ⟨marked_finite e N j.le (L.lower g l),U.fix_mark hreg e v j g (l.trans k.le) N
    (fun _ h u => (L.lower h.le (u.le.trans l)).no_reach h u)⟩

theorem RestartObstruction.no_top (U : RestartObstruction q d t δ)
    (N : Motion (o) a d t) : False := by
  have D := U.moving
  unfold FixedBetween at D
  push Not at D
  obtain ⟨n,x,y,e,l,v,i,j,g,z,k⟩ := D
  have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
  have m := (e.shape.le _ j.le).lt_of_ne k
  obtain ⟨_,M⟩ := U.minimal.local_lower hreg U.base e l v j (U.limit.1.trans g) m u
  exact M.1.ne (U.quiet_at hreg N le_rfl _ _ _ M.2 rfl 1
    (by decide) (U.limit.1.trans g).le)

theorem WideCopy.exceptional (P : WideCopy (o) q d b t δ a F f)
    (fixed : f d = d)
    (U : RestartObstruction q d t δ) (low' : d < b) (still : ¬AnyMotion (o) d b)
    (e : E n x y) (m : On F n x y) (k : b < y n)
    (j : i < n) (g : d ≤ y i) (u : y i ≤ t)
    (N : ¬Marked (Response n x y E E) (y n) d d) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have v := P.src _ (m _ le_rfl).2
  have R := (U.limit.reach hreg U.lt.le).2
  have nz := (botElem_le hreg _).trans_lt U.limit.1

  have I := U.limit.rigid hreg U.lt U.base.bound
  have Z (s) (l : s < n) (g : d ≤ y s) (z : y s ≤ t) :=
    row_system hreg e l nz (R.lower (U.limit.floor e v l g z) ((e.shape.le _ l.le).trans z))
  obtain ⟨w,A⟩ := ((Z _ j g u).dichotomy hreg I).resolve_left N
  have b' : b < y i := (w.le_of_lt k).lt_of_ne fun h => still ⟨_,h.symm ▸ A⟩
  have Y := le_of_not_gt (w.2 (u.lt_of_ne fun p => U.no_top hreg (p ▸ A)))
  have low : x 0 ≤ d := by
    by_contra! h
    exact N ⟨{d},by simpa using low'.trans k,fun _ _ G H =>
      (G.fix _ (H (Finset.mem_singleton_self _)) h).ge⟩
  have M := A.map P.copy P.base P.start (m _ j.le).2 (m _ le_rfl).2
  rw [P.copy.fix _ P.base nz,fixed] at M
  have O := restore_order P.copy.mono P.cut P.raised
  have s := image_shape e.shape O m
  have W (r) (h : b < r) : restoreThrough b f r = f r := if_neg h.not_ge
  have V : Motion (o) ((restoreThrough b f ∘ y) n) d ((restoreThrough b f ∘ y) i) := by
    simpa only [Function.comp_apply,W _ k,W _ b'] using M
  have D : d ≤ restoreThrough b f (x i) := by
    rcases le_or_gt (x i) b with z|z
    · exact (U.limit.floor e v j g u).trans_eq (show restoreThrough b f (x i) = x i from if_pos z).symm
    rw [W _ z]
    exact low'.le.trans (P.raised.trans (P.copy.mono _ P.cut _ (m _ j.le).1 z).le)
  refine U.universal hreg s V ((W _ k).le.trans (P.bounded hreg U.toTowerBoundary (m _ le_rfl).2 Y)) j D
    ((show restoreThrough b f (x 0) = x 0 from if_pos (low.trans low'.le)).le.trans low) ?_
  intro r l v'
  have p := lt_of_not_ge fun t => w.2 (e.shape.right _ _ (t.lt_of_ne v'.symm) l.le)
    (e.shape.right _ _ l le_rfl)
  have h : y r < d := lt_of_not_ge fun h => N ((Z _ l h ((e.shape.right _ _ l le_rfl).le.trans Y)).interior hreg I
    (e.shape.right _ _ p j.le) (e.shape.right _ _ j le_rfl))
  have J' := U.limit.prior e v j g u p h
  exact ⟨congrArg _ J',(show restoreThrough b f (y r) = y r from if_pos
    (h.le.trans low'.le)).trans_lt h⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartObstruction.first_cut
#print axioms LogicUnity.CrossRepo.JointPinsClosure.WideCopy.exceptional
