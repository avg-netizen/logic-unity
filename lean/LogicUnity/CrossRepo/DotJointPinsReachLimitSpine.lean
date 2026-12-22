import LogicUnity.CrossRepo.JointPinsClosureClearPassage

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitSpine
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j : Ω}

/-- The spine up to the first cofinally pinned moving limit has no hidden
limit steps. A single successor sequence lists every earlier reach start
at or above the pin origin. No countability hypothesis on Ω is used. -/
theorem pinned_limit_spine (D : PinnedLimit (o) d b j) :
    ∃ s : ℕ → Ω, s 0 = b ∧ StrictMono s ∧
      (∀ n, s n < j ∧ Reach (s n) j ∧ ReachParent (s n) (s (n+1))) ∧
      (∀ x < j, ∃ n, x < s n) ∧
      ∀ v, b ≤ v → v < j → Reach v j → ∃! n, s n = v := by
  classical
  let I := {v : Ω // b ≤ v ∧ v < j ∧ Reach v j}
  have child (v : I) : ∃ w : I, ReachParent v.val w.val := by
    obtain ⟨w,P,R,W⟩ := D.cofinal.next_parent v.property.2.2 v.property.2.1
    exact ⟨⟨w,v.property.1.trans P.lt.le,W,R⟩,P⟩
  let f : ℕ → I := fun n => Nat.rec ⟨b,le_rfl,D.pin.lt,D.pin.reach⟩
    (fun _ v => (child v).choose) n
  let s : ℕ → Ω := fun n => (f n).val
  have step (n : ℕ) : ReachParent (s n) (s (n+1)) := (child (f n)).choose_spec
  have mono : StrictMono s := strictMono_nat_of_lt_succ (fun n => (step n).lt)
  have low (n : ℕ) : s n < j := (f n).property.2.1
  have re (n : ℕ) : Reach (s n) j := (f n).property.2.2
  have init : s 0 = b := rfl
  have cf (x : Ω) (X : x < j) : ∃ n, x < s n := by
    by_contra! N
    obtain ⟨a,A,B⟩ := (@wellFounded_lt Ω _ _).has_min {a | ∀ n, s n ≤ a} ⟨x,N⟩
    change ∀ n, s n ≤ a at A
    have A' (n : ℕ) : s n < a := (step n).lt.trans_le (A (n+1))
    have ab : b < a := init ▸ A' 0
    have aj : a < j := (le_of_not_gt (B _ N)).trans_lt X
    have Q : ReachCofinal a j := by
      intro z Z
      have K : ¬∀ n, s n ≤ z := fun K => B z K Z
      push Not at K
      obtain ⟨n,N⟩ := K
      exact ⟨_,N,A' n,re n⟩
    have R := Q.closed hreg ab aj.le
    have P : ReachCofinal a a := by
      intro z Z
      obtain ⟨v,g,k,T⟩ := Q _ Z
      exact ⟨v,g,k,T.lower k.le aj.le⟩
    exact (D.between hreg ab aj R).2.2 P
  refine ⟨s,init,mono,fun n => ⟨low n,re n,step n⟩,cf,?_⟩
  intro v V W R
  have T : ∃ n, v ≤ s n := (cf _ W).elim fun n h => ⟨n,h.le⟩
  let n := Nat.find T
  have N : v ≤ s n := Nat.find_spec T
  have A : s n = v := by
    refine le_antisymm (le_of_not_gt ?_) N
    intro K
    cases E : Nat.find T with
    | zero =>
      have B : v < s 0 := by simpa only [n,E] using K
      exact B.not_ge (init.symm ▸ V)
    | succ m =>
      have K' : v < s (m+1) := by simpa only [n,E] using K
      have B : s m < v := lt_of_not_ge (Nat.find_min T (E.symm ▸ Nat.lt_succ_self m))
      exact (step m).gap _ B K' (R.lower K'.le (low (m+1)).le)
  exact ⟨n,A,fun m M => mono.injective (M.trans A.symm)⟩

#print axioms pinned_limit_spine

end LogicUnity.CrossRepo.DotJointPinsReachLimitSpine

