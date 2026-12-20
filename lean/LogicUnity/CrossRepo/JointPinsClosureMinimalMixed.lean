import LogicUnity.CrossRepo.JointPinsClosureMixed

/-!
# At the least upper endpoint, nested reaches keep that endpoint

For each admissible starting point below a given moved output the
next interval starts strictly higher, still below that output and
with the same greatest reach. No intervening point reaches that
far. The upper bound of these starting points is a limit.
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


variable {r : Ω} {i : ℕ}

def MinimalMixed (t c : Ω) := ∀ z < t, ∀ q, ¬Mixed q z c

theorem least_mixed (gap : S < C) : ∃ q t, Mixed q t S ∧ MinimalMixed t S := by
  obtain ⟨q,t,M⟩ := mixed_in_gap hreg gap
  obtain ⟨a,⟨b,H⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {a | ∃ b, Mixed b a S} ⟨t,q,M⟩
  exact ⟨b,a,H,fun _ j r m => K _ ⟨r,m⟩ j⟩

theorem MinimalMixed.next (K : MinimalMixed t S)
    (T : Region q t S) (e : E n x y) (h : t < x n) (v : y n < S)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d, Nested q d t t S ∧ Region d t S ∧ d < x i := by
  have M : Mixed q t S := ⟨T,fun D =>
    l.ne (D _ _ _ e h v _ j g (l.le.trans u))⟩
  obtain ⟨d,a,N,Y⟩ := M.child hreg
  have eq := N.sub.eq_or_lt.resolve_right fun s => K _ s d Y
  subst a
  refine ⟨d,N,Y.1,?_⟩
  rcases lt_trichotomy (x i) d with z|z|z
  · obtain ⟨a,k,_,m,_,D⟩ := N.net _ z
    exact (l.ne (D _ _ _ e ((m.trans N.high).trans h) v _ j g k)).elim
  · exact (l.ne (z.trans ((N.fixed_iff hreg e v j).mp z).symm)).elim
  exact z

def RegionLimit (q d t c : Ω) :=
  q < d ∧ ∀ z < d, ∃ b, z < b ∧ b < d ∧ q ≤ b ∧ Region b t c

theorem MinimalMixed.limit (K : MinimalMixed t S)
    (T : Region q t S) (e : E n x y) (h : t < x n) (v : y n < S)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d, RegionLimit q d t S ∧ d ≤ x i ∧
      ∀ b, q ≤ b → Region b t S → b < x i → b < d := by
  classical
  let A := {d | ∀ b, q ≤ b → Region b t S → b < x i → b < d}
  have top : x i ∈ A := fun _ _ _ j => j
  obtain ⟨d,D,M⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨_,top⟩
  refine ⟨d,⟨D _ le_rfl T g,?_⟩,le_of_not_gt (M _ top),D⟩
  intro z r
  have U : ¬ ∀ b, q ≤ b → Region b t S → b < x i → b < z :=
    fun B => M _ B r
  push Not at U
  obtain ⟨b,j',H,s,w⟩ := U
  obtain ⟨a,N,Q,V⟩ := K.next hreg H e h v j s l u
  have m := j'.trans N.low.le
  exact ⟨a,w.trans_lt N.low,D _ m Q V,m,Q⟩

include hreg in
theorem RegionLimit.reach (H : RegionLimit q d t c) (v : d ≤ t) :
    ReachCofinal d t ∧ Reach d t := by
  have u := (botElem_le hreg _).trans_lt H.1
  refine ⟨fun z j => ?_,reach_of_ages hreg u v ?_⟩
  · obtain ⟨b,l,k,_,R⟩ := H.2 _ j
    exact ⟨b,l,k,R.top.1⟩
  intro z j
  obtain ⟨b,l,k,_,R⟩ := H.2 _ j
  exact JointPinsLaneThresholds.E1_of_reach l k.le v R.top.1

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.least_mixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RegionLimit.reach
