import LogicUnity.CrossRepo.ImageCoreCrossingStartLimit

/-!
# The first forced coordinate above the start bound
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

/-- The least coordinate which a signed diagram can keep above a
threshold in every copy below S. -/
structure FirstForced (b d : Ω) : Prop where
  force : Forces reg b d
  prior : ∀ x < d, ¬ Forces reg b x

theorem FirstForced.fixed (v : FirstForced reg b d) : Forces reg d d := by
  obtain ⟨A,i,k⟩ := v.force
  refine ⟨A,i,fun f t _ => le_of_not_gt fun e => v.prior (f d) e ?_⟩
  refine ⟨A.image f,Finset.mem_image_of_mem _ i,?_⟩
  intro g j m
  exact k _ (t.comp (fun _ h => Finset.mem_image_of_mem _ h) j)
    (fun _ h => m _ (Finset.mem_image_of_mem _ h))

theorem StartBound.gate (v : StartBound reg a b) (k : b < S) :
    ∃ d, b ≤ d ∧ d < S ∧ FirstForced reg b d := by
  obtain ⟨d,h,j,t⟩ := first_forces reg k
  exact ⟨d,le_of_not_gt (fun l => v.not_forced reg l j),h,j,t⟩

/-- Lift the support through the forced threshold first. Adding the
two guards *before* the first map keeps both inequalities valid
after composition. No parameters below a are discarded. -/
theorem StartBound.split (v : StartBound reg a b) (g : Guarded reg a a)
    (w : FirstForced reg b d) (k : x < b) (F : Finset Ω) :
    ∃ f, Copy O F f ∧ (∀ z ∈ F, f z < S) ∧
      (∀ z ∈ F, a ≤ z → x ≤ f z) ∧
      (∀ z ∈ F, z < d → f z < b) ∧
      (∀ z ∈ F, d ≤ z → d ≤ f z) := by
  obtain ⟨A,i,h⟩ := g
  obtain ⟨B,j,m⟩ := w.fixed reg
  let L := F ∪ A ∪ B
  have s : F ⊆ L := Finset.subset_union_left.trans Finset.subset_union_left
  have p : A ⊆ L := Finset.subset_union_right.trans Finset.subset_union_left
  have r : B ⊆ L := Finset.subset_union_right
  obtain ⟨f,u,_,z⟩ := w.force.split reg w.prior L
  obtain ⟨q,l,t,qx,e⟩ := v.old reg k (insert a (L.image f))
  have sub (y) (hy : y ∈ L) : f y ∈ insert a (L.image f) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
  have c := u.comp sub l
  have y := m _ (copy_mono_subset c r) (fun _ hy => t _ (sub _ (r hy)))
  have left := h _ (copy_mono_subset u p)
  refine ⟨_,copy_mono_subset c s,fun _ hy => t _ (sub _ (s hy)),?_,
    fun _ hy hy' => e _ (sub _ (s hy)) ((z _ (s hy)).mp hy'),?_⟩
  · intro b' ib ab
    have h' := left.trans (ab.eq_or_lt.elim (fun eq => (congrArg f eq).le)
      (fun lt => (u.1 _ (p i) _ (s ib) lt).le))
    exact qx.trans (h'.eq_or_lt.elim (fun eq => (congrArg q eq).le)
      (fun lt => (l.1 _ (Finset.mem_insert_self ..) _ (sub _ (s ib)) lt).le))
  intro z' iz dz
  exact y.trans (dz.eq_or_lt.elim (fun eq => (congrArg (q ∘ f) eq).le)
    (fun lt => (c.1 _ (r j) _ (s iz) lt).le))

#print axioms FirstForced.fixed
#print axioms StartBound.gate
#print axioms StartBound.split

end LogicUnity.CrossRepo.ImageCoreCofinalLift
