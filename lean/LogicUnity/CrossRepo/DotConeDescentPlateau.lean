import LogicUnity.CrossRepo.RawParametricOverlap
import LogicUnity.CrossRepo.RawAncestrySignatures
import LogicUnity.CrossRepo.DotConeForestClosure
import LogicUnity.CrossRepo.Gain2StrictPrefix

namespace LogicUnity.CrossRepo.DotConeDescentPlateau
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open RawParametricOverlap RawBLPWellFormed RawAncestrySignatures RawStableCopy
open RawCallOrder RawLiteralReach RawStableFrontier RawStablePrefixAccess

abbrev O := Ordinal.{0}

def plateau : Pat := base ++ [inert 3,([0,1,2,3,4,5],3)]
def pads (n : ℕ) : Pat := base ++ fillers 3 n

theorem base0 : Valid base ∧ Stable base ∧ HasRankRaw base 0 := by
  exact ⟨valid_iff_syntax.2 (by decide),stable_of_local (by decide),.zero (by decide)⟩

theorem pads_ok (n : ℕ) : Valid (pads n) ∧ Stable (pads n) ∧ HasRankRaw (pads n) 0 :=
  fill_exact base0.1 base0.2.1 base0.2.2 n

theorem plateau_ok : Valid plateau ∧ Stable plateau ∧ Raw.case plateau=.limit := by
  exact ⟨valid_iff_syntax.2 (by decide),stable_of_local (by decide),by decide⟩

theorem fillers_append (i n m : ℕ) : fillers i n ++ fillers (i+n) m = fillers i (n+m) := by
  simp only [fillers,←List.map_append]
  congr 1
  rw [←List.range'_append]
  simp

theorem fillers_shift (i n d : ℕ) (h : 3 ≤ i) :
    (fillers i n).map (mapRow (sh 3 d)) = fillers (i+d) n := by
  induction n generalizing i with
  | zero => simp [fillers]
  | succ n ih =>
    simp only [fillers,List.range'_succ,List.map_cons]
    congr 1
    · simp [inert,mapRow,sh,show ¬ i<3 by omega,show ¬ i+1<3 by omega]; omega
    · have e : i+1+d=i+d+1 := by omega
      simpa only [fillers,e] using ih (i:=i+1) (by omega)

theorem pads_length (n : ℕ) : (pads n).length=2+n := by simp [pads,fillers,base]; omega

theorem pads_step (n : ℕ) (h : 0<n) : Estep 3 (pads n) = some (pads (n+n)) := by
  have fit : 3≤(pads n).length := by rw [pads_length]; omega
  have e := affine_Estep (pads_ok n).1 (a:=3) (by omega) fit
  change Estep 3 (pads n) = some (pads n ++
     ((pads n).drop 2).map (mapRow (sh 3 ((pads n).drop 2).length))) at e
  have q : (pads n).drop 2 = fillers 3 n := by
    change (base++fillers 3 n).drop base.length=_
    simp
  rw [q,show (fillers 3 n).length=n by simp [fillers],fillers_shift 3 n n (by omega)] at e
  simpa only [pads,List.append_assoc,fillers_append] using e

theorem pads_iter (n m : ℕ) (h : 0<n) :
    Eiter 3 m (pads n) = some (pads (n*2^m)) := by
  induction m generalizing n with
  | zero => simp [Eiter]
  | succ m ih =>
    rw [Eiter,pads_step n h,Option.bind_some,ih _ (by omega)]
    congr 2
    rw [pow_succ,Nat.add_mul,Nat.mul_two,Nat.mul_add]

theorem plateau_fan (m : ℕ) : E plateau m = some (pads (2^m)) := by
  change Eiter 3 m (pads 1) = _
  simpa using pads_iter 1 m (by omega)

theorem plateau_rank : HasRankRaw plateau 0 := by
  have h := HasRankRaw.lim (fun _=>0) (fun m=>pads (2^(m+1))) plateau_ok.2.2
    (fun m=>plateau_fan (m+1)) (fun m=>(pads_ok _).2.2)
  simpa using h

/-- The absolute hypotheses of the descent verifier do not imply
strictness: every positive child in this valid complete fan ties. -/
theorem all_positive_tie (m : ℕ) :
    ∃ Q,E plateau (m+1) = some Q ∧ HasRankRaw Q 0 ∧ 3 ≤ Q.length :=
  ⟨_,plateau_fan _,(pads_ok _).2.2,by
    rw [pads_length]
    have h : 0 < (2 : ℕ)^(m+1) := by positivity
    omega⟩


def firstRoot : Pat := base++[nodeRow 0 3]

theorem firstRoot_prefix (n : ℕ) : firstRoot <+: BOGainLimit.compact n := by
  have h : firstRoot <+: BOGainLimit.seed := by decide
  exact h.trans (List.prefix_append _ _)


def InFirstRoot (p : Pat) : Prop := (p=base ∨ firstRoot<+:p) ∧ Valid p ∧ Stable p

theorem firstRoot_invariant_step {P Q : Pat} (H : InFirstRoot P)
    (step : StepR rawStep Q P) : InFirstRoot Q := by
  obtain ⟨pref,V,S⟩ := H
  obtain ⟨i,e⟩ := step
  refine ⟨?_,raw_call_valid V e,raw_stable V S ⟨i,e⟩⟩
  rcases pref with rfl|pref
  · simp [rawStep,show Raw.case base=.zero by decide] at e
  · by_cases sz : firstRoot.length=P.length
    · obtain rfl := pref.eq_of_length sz
      have kind : Raw.case firstRoot=.successor := by decide
      have drop : firstRoot.dropLast=base := by decide
      by_cases hi : i=0
      · exact Or.inl ((by simpa [rawStep,kind,drop,hi] using e : base=Q).symm)
      · simp [rawStep,kind,hi] at e
    · have lt := lt_of_le_of_ne pref.length_le sz
      have u : firstRoot <+: P.dropLast :=
        List.prefix_of_prefix_length_le pref (List.dropLast_prefix P)
          (by rw [List.length_dropLast]; omega)
      exact Or.inr (u.trans (stable_step_prefix V S ⟨i,e⟩))

theorem firstRoot_invariant {P Q : Pat} (H : Reaches P Q) : InFirstRoot P → InFirstRoot Q := by
  induction H with
  | refl => exact id
  | tail _ edge ih => exact fun init=>ih (firstRoot_invariant_step init edge)

theorem reached_firstRoot_or_base (n : ℕ) {p : Pat}
    (H : Reaches (BOGainLimit.compact n) p) : InFirstRoot p :=
  firstRoot_invariant H ⟨Or.inr (firstRoot_prefix n),BOGainLimit.compact_valid n,BOGainLimit.compact_stable n⟩

/-- This counterexample concerns the absolute raw rules; its neutral
inert row is not the fixed first paid root in the actual compact cone. -/
theorem plateau_not_compact_reachable (n : ℕ) :
    ¬ Reaches (BOGainLimit.compact n) plateau := by
  intro h
  rcases (show (plateau=base ∨ firstRoot<+:plateau) ∧ Valid plateau ∧ Stable plateau from reached_firstRoot_or_base n h).1 with e|e
  · exact (by decide : plateau≠base) e
  · exact (by decide : ¬ firstRoot<+:plateau) e

#print axioms plateau_rank
#print axioms all_positive_tie
#print axioms plateau_not_compact_reachable
end LogicUnity.CrossRepo.DotConeDescentPlateau

