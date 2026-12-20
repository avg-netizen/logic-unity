import LogicUnity.CrossRepo.JointPinsClosureLiftableRoof

/-!
# Exact alternation wherever lower tests are available

At the first obstruction, every cut which tests its entire
lower interval forces exactly one of the cut and its successor
to move down to the limiting start. The successor alternative
uses the full response condition at all widths.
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


variable {δ : Ω}

theorem LiftableRoof.motion (L : LiftableRoof d a)
    (U : RestartObstruction q d t δ) (v : a ≤ t) (w : a ⋖ p)
    (later : ∀ z < a, ∃ r, z < r ∧ r ≤ t ∧ AnyMotion (o) d r) :
    Motion (o) p d a := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have g := (botElem_le hreg _).trans_lt U.limit.1
  refine ⟨L.lt,unfold_E.mpr ⟨trip_shape g L.lt.le w.lt,?_⟩⟩
  intro F low
  have l (z) (m : z ∈ F) := w.le_of_lt (low _ m)
  let B := insert d (F.filter (· < a))
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have k : B.max' m < a := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun e => e.trans_lt L.lt) (fun h => (Finset.mem_filter.mp h).2)
  have D : d ∈ B := Finset.mem_insert_self _ _
  have K (z) (s : z ∈ F) (g : z < a) : z ∈ B :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨s,g⟩)
  obtain ⟨r,h,z,c,N⟩ := later _ k
  obtain ⟨u,s⟩ := exists_covBy_of_noMaxOrder r
  have u' := U.room z s
  let C' := insert q (B.filter (· < d))
  have n : C'.Nonempty := Finset.insert_nonempty _ _
  have o' : C'.max' n < d := (Finset.mem_insert.mp (C'.max'_mem n)).elim
    (fun e => e.trans_lt U.limit.1) (fun h => (Finset.mem_filter.mp h).2)
  obtain ⟨b,z',j,_,T⟩ := U.limit.2 _ o'
  let G := insert r B
  have R : r ∈ G := Finset.mem_insert_self _ _
  have M : B ⊆ G := Finset.subset_insert _ _
  obtain ⟨f,H,V⟩ := T.fixed _ _ _ (N.trim s).2 u' 1 (by decide) (j.trans N.1).le z G (by
    intro a m'
    change a < u
    rcases Finset.mem_insert.mp m' with rfl|m'
    exacts [s.lt,((B.le_max' _ m').trans_lt h).trans s.lt])
  have fr : f r = d := H.pin 1 (by decide) R
  have T' : Reach (f d) (f r) := H.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower N.1.le z) (fun _ _ => ⟨M D,R⟩)
  rw [fr] at T'
  let P := Function.update f a d
  have A : P a = d := Function.update_self ..
  have E' (z) (j : z ∈ B) : P z = f z :=
    Function.update_of_ne ((B.le_max' _ j).trans_lt k).ne _ _
  have Y (z) (j : z ∈ B) : P z < d := (E' _ j).trans_lt
    ((H.mono _ (M j) _ R ((B.le_max' _ j).trans_lt h)).trans_eq fr)
  have J (z) (j : z ∈ B) (k : z < d) : P z = z :=
    (E' _ j).trans (V _ (M j) ((C'.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨j,k⟩))).trans z'.le))
  let W := insert a B
  have sub : F ⊆ W := by
    intro z m'
    rcases (l _ m').eq_or_lt with rfl|u
    exacts [Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (K _ m' u)]
  have Q (z) (j : z ∈ W) : z = a ∨ z ∈ B := Finset.mem_insert.mp j
  have O : OrderOn W P := by
    intro z m' r k' zR
    have H' : z < a := zR.trans_le ((Q _ k').elim Eq.le
      (fun v => ((B.le_max' _ v).trans_lt k).le))
    have Z := (Q _ m').resolve_left H'.ne
    rcases Q _ k' with rfl|p
    · exact (Y _ Z).trans_eq A.symm
    rw [E' _ Z,E' _ p]
    exact H.mono _ (M Z) _ (M p) zR
  refine ⟨P,fun _ m _ n => O _ (sub m) _ (sub n),
    fun z _ h => (no_bottom hreg z h).elim,?_,?_,?_⟩
  · intro i j u
    interval_cases i
    exacts [J _ (K _ u (g.trans L.lt)) g,A,(lt_irrefl p (low _ u)).elim]
  · intro z m
    change P z < p
    exact ((Q _ (sub m)).elim (fun h => ((congrArg P h).trans A).le)
      (fun j => (Y _ j).le)).trans_lt (L.lt.trans w.lt)
  intro n x y e m'
  rcases (l _ (m' _ le_rfl).2).eq_or_lt with z|z
  · refine L.keep hreg U.limit v e
      (fun _ j => ⟨sub (m' _ j).1,sub (m' _ j).2⟩) O ?_
      (Finset.mem_insert_of_mem D) A (by rw [E' _ D]; exact T') z
    intro z m h
    exact J _ ((Q _ m).resolve_left (h.trans L.lt).ne) h
  have B' : On B n x y := by
    intro i j
    have V : y i < a := j.eq_or_lt.elim (fun h => (congrArg y h).trans_lt z)
      (fun h => (e.shape.right _ _ h le_rfl).trans z)
    exact ⟨K _ (m' _ j).1 ((e.shape.le _ j).trans_lt V),K _ (m' _ j).2 V⟩
  exact (H.keep _ _ _ e (fun _ j => ⟨M (B' _ j).1,M (B' _ j).2⟩)).congr
    (fun _ j => (E' _ (B' _ j).1).symm) (fun _ j => (E' _ (B' _ j).2).symm)


theorem RestartObstruction.alternate (U : RestartObstruction q d t S)
    (A : StrongCut d b) (h : b ≤ t) (w : b ⋖ a) :
    AnyMotion (o) d a ↔ ¬AnyMotion (o) d b := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have v := le_of_not_gt (w.2 (U.high hreg A h))
  constructor
  · rintro ⟨r,N⟩ ⟨c,M⟩
    exact M.1.ne (U.at_motion hreg N v _ _ _ (M.trim w).2 rfl 1
      (by decide) U.limit.1.le)
  intro B
  obtain ⟨p,s⟩ := exists_covBy_of_noMaxOrder a
  obtain ⟨r,g,k,J⟩ := U.later hreg A h
  exact ⟨p,(U.liftable hreg A h w B).motion hreg U v s
    (fun _ l => ⟨r,(w.le_of_lt l).trans_lt g,k,J⟩)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartObstruction.alternate
