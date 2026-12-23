import LogicUnity.CrossRepo.DotWitnessReverseOrbitSpine

namespace LogicUnity.CrossRepo.DotWitnessReverseOrbitOptimal

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open RoadWitnessRigid (actN_ge)
open DotWitnessReverseOrbitSpine
open DotWitnessReverseMixedSquare (Pair)

def SamePair (N : ℕ) (s t : LTerm) : Prop :=
  orbit N s 0 = orbit N t 0 ∧ orbit N s 1 = orbit N t 1

def TailLE (N : ℕ) (s t : LTerm) : Prop :=
  orbit N s 2 ≤ orbit N t 2 ∧ orbit N s 3 ≤ orbit N t 3

def Optimal (N : ℕ) (t : LTerm) : Prop :=
  ∀ s, SamePair N s t → TailLE N s t → TailLE N t s

private theorem orbit_step_le (N : ℕ) (t : LTerm) (i : ℕ) :
    orbit N t i ≤ orbit N t (i+1) :=
  actN_ge (orbit_le N t i)

/-- With an observed final roof, a strict improvement to any intermediate
tail on the same pair stays strict after the next application. -/
theorem prefix_optimal {N : ℕ} {g w : LTerm} (O : Optimal N (.dot g w))
    (Roof : orbit N (.dot g w) 3 < N) : Optimal N w := by
  intro v P L
  have Q0 : SamePair N (.dot g v) (.dot g w) := by
    constructor <;> rw [orbit_dot,orbit_dot]
    · rw [P.1]
    · rw [P.2]
  have Q1 : TailLE N (.dot g v) (.dot g w) := by
    constructor <;> rw [orbit_dot,orbit_dot]
    · exact actN_mono N g L.1
    · exact actN_mono N g L.2
  obtain ⟨M2,M3⟩ := O (.dot g v) Q0 Q1
  rw [orbit_dot,orbit_dot] at M2 M3
  have R3 : actN N g (orbit N w 3) < N := (orbit_dot N g w 3).symm ▸ Roof
  have R2 : actN N g (orbit N w 2) < N :=
    (actN_mono N g (orbit_step_le N w 2)).trans_lt R3
  constructor
  · by_contra! U
    exact (actN_strict_active (a:=g) U ((actN_mono N g U.le).trans_lt R2)).not_ge M2
  · by_contra! U
    exact (actN_strict_active (a:=g) U ((actN_mono N g U.le).trans_lt R3)).not_ge M3

/-- A certificate is a strictly increasing pair-state spine whose entire
sequence of right suffixes is Pareto-optimal at its own states. -/
def PathOptimal (N : ℕ) : LTerm → Prop
  | .gen => Optimal N .gen
  | .dot g w => Optimal N (.dot g w) ∧ PathOptimal N w

theorem path_of_optimal {N : ℕ} (w : LTerm) (O : Optimal N w)
    (Roof : orbit N w 3 < N) : PathOptimal N w := by
  induction w with
  | gen => exact O
  | dot g w _ IH =>
    refine ⟨O,IH (prefix_optimal O Roof) ?_⟩
    exact ((actN_ge (orbit_le N w 3)).trans_eq (orbit_dot N g w 3).symm).trans_lt Roof

/-- Every optimal middle orbit admits a certificate with at most
255 active outer factors; every intermediate state is itself optimal.
This bounds the number of stages, not the size of a left factor. -/
theorem optimal_middle_spine {N : ℕ} (H : 257 ≤ N) {w : LTerm}
    (P : Pair N 4 256 w) (O : Optimal N w) (Roof : orbit N w 3 < N) :
    ∃ v, SamePair N v w ∧ TailLE N v w ∧ TailLE N w v ∧
      rightDepth v ≤ 255 ∧ Active N v ∧ PathOptimal N v := by
  obtain ⟨v,V,Depth,Act,L⟩ := trim_middle_pair H w P
  have E0 : orbit N v 0 = orbit N w 0 := V.1.trans P.1.symm
  have E1 : orbit N v 1 = orbit N w 1 := by rw [orbit_succ,orbit_succ,orbit_zero,orbit_zero,V.1,P.1,V.2,P.2]
  have F : SamePair N v w := ⟨E0,E1⟩
  have T : TailLE N v w := ⟨L 2,L 3⟩
  have T' := O v F T
  have Vopt : Optimal N v := by
    intro u U Le
    obtain ⟨D2,D3⟩ := O u ⟨U.1.trans E0,U.2.trans E1⟩
      ⟨Le.1.trans T.1,Le.2.trans T.2⟩
    exact ⟨(L 2).trans D2,(L 3).trans D3⟩
  exact ⟨v,F,T,T',Depth,Act,path_of_optimal v Vopt ((L 3).trans_lt Roof)⟩

#print axioms prefix_optimal
#print axioms optimal_middle_spine

end LogicUnity.CrossRepo.DotWitnessReverseOrbitOptimal

