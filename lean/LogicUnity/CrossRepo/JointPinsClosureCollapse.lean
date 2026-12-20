import LogicUnity.CrossRepo.JointPinsClosureAlternative

/-!
# Collapsing a higher movement with an earlier one

A response to a higher motion carries an earlier motion with it.
If the earlier input is at most the tested one, its new input is
at most the new output. When no such lower motion is present at
an intermediate high roof, the earlier roof must drop below stage
one. Width one then puts every value of the response below stage one.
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


variable {F : Finset Ω} {f : Ω → Ω} {r v : Ω}

theorem same_high_age (u : S ≤ a) (v : a ≤ b) : Age (o) a b :=
  (age_iff hreg ((JointPinsStageTwoTest.stageOne_ne_bot hreg).trans_le u) v).mpr
    (fun _ ⟨_,_,e⟩ h => ((leastTop_lt_stageOne hreg e).not_ge (u.trans h)).elim)

theorem drop_all (H : PosCopy b (o) F f) (m : o ∈ F) (i : a ∈ F)
    (u : S ≤ a) (l : f a < S) : ∀ r ∈ F, f r < S := by
  intro r j
  rcases lt_or_ge r a with k|k
  · exact (H.mono _ j _ i k).trans l
  exact noCross_stageOne hreg _ _ _ ((same_high_age hreg u k).map H m i j) 1 le_rfl l

theorem collapse_motion (M : Motion (o) b p q) (h : q < S)
    (u : S ≤ a) (w : a < b) (i : v ≤ q) (L : Motion (o) a r v)
    (Z : ∀ c, S ≤ c → c < b → ∀ x y, y ≤ p → ¬Motion (o) c x y) :
    Send (o) S b p q := by
  classical
  have ub := u.trans w.le
  refine (send_iff hreg M.lo M.1.le (M.1.trans h) M.hi ub).mpr ?_
  intro k D j mark
  obtain ⟨y,R,e,l⟩ := mark
  let G := insert (o) (insert a (insert r (insert v (insert q (Finset.univ.image y)))))
  have m : o ∈ G := by simp [G]
  have t : a ∈ G := by simp [G]
  have z : v ∈ G := by simp [G]
  have Q : q ∈ G := by simp [G]
  have Y (i) : y i ∈ G := by simp [G]
  obtain ⟨f,H,fo,fq⟩ := M.copy hreg (F:=G) (by
    intro z k
    simp only [G,Finset.mem_insert] at k
    rcases k with rfl|rfl|rfl|rfl|rfl|k
    · exact (M.lo.trans M.1).trans M.hi
    · exact w
    · exact (L.1.trans L.hi).trans w
    · exact L.hi.trans w
    · exact M.hi
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp k
    exact (R.1.monotone (Fin.le_last i)).trans_lt l)
  have A := L.map H m (by simp [G]) z t
  rw [fo] at A
  have B : f v ≤ p := i.eq_or_lt.elim (fun g => (congrArg f g).le.trans fq.le)
    fun k => (H.mono _ z _ Q k).le.trans fq.le
  have d : f a < S := lt_of_not_ge fun s => Z _ s (H.bound _ t) _ _ B A
  exact ⟨_,R.map Y H.mono H.keep,(congrArg f e).trans fq,drop_all hreg H m t u d _ (Y _)⟩

theorem first_input (M : Motion (o) b p q) (h : q < S) (u : S ≤ a) (w : a < b)
    (L : Motion (o) a r q)
    (Z : ∀ c, S ≤ c → c < b → ∀ x y, y < q → ¬Motion (o) c x y) :
    Send (o) S b p q ∧ ∀ d, S ≤ d → d ≤ b → Motion (o) d p q := by
  have A := collapse_motion hreg M h u w le_rfl L
    (fun _ s t _ _ k => Z _ s t _ _ (k.trans_lt M.1))
  refine ⟨A,fun d s t => (motion_iff hreg M.lo M.1 (h.trans_le s)).mpr ?_⟩
  intro n D j v
  exact ((Send.includes A) _ _ _ (v.raise t)).raise s

theorem below_failure_send (gap : S < C) (M : Motion (o) b p q) (h : q < S)
    (u : S ≤ a) (w : a < b) (i : v ≤ q) (L : Motion (o) a r v)
    (P : p ≤ leastFailParam hreg gap)
    (Z : ∀ x y, y ≤ p → ¬ Motion (o) S x y) : Send (o) S b p q := by
  refine collapse_motion hreg M h u w i L ?_
  intro c s _ x y k A
  have R := JointPinsOneMarkFixedParamBridge.oneMark_of_lt_leastFailParam hreg gap
    (A.1.trans_le (k.trans P))
  exact Z _ _ k (lower_mark hreg A R (k.trans_lt (M.1.trans h)) s)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.collapse_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_input
#print axioms LogicUnity.CrossRepo.JointPinsClosure.below_failure_send
