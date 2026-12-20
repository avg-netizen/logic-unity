import LogicUnity.CrossRepo.ImageCoreCofinalLiftJumpRoot

/-!
# Lower terminal bounds at the two stages

At the least positive core all parameters through the
jump threshold are allowed, provided they lie below the
core. At the first signed stage, cofinal signed placements
hold outright. If that stage is stopped, the same terminal
descent holds at every parameter below it for which all
strictly earlier positive stages remain strictly below it.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


open ImageCoreEscapeBandAndSignedLimit ImageCoreSignedRestart
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "S" => stageOneI reg
local notation "J" => jumpThreshold reg

theorem signed_stage_cofinal : CofinalSignedCopy reg S := by
  intro G hi b t
  obtain ⟨w,g,_,u,k,m,e⟩ :=
    exists_standIn_copy_below_stageOneI reg (limitOfTopsI_stageOneI reg) t G
  have sub : G ⊆ insert w G := Finset.subset_insert .. 
  exact ⟨g,copy_mono_subset k sub,fun _ i =>
    ⟨m.trans (k.1 _ (Finset.mem_insert_self ..) _ (sub i) (u.trans_le (hi _ i))),e _ (sub i)⟩⟩

theorem cofinal_space (cd : (Set.Iio d).Countable)
    (u : CofinalSignedCopy reg d) (qd : q < d) : crest reg q < d := by
  obtain ⟨a,b,z,_,_,j,_,_,t,_,_⟩ := active_roof reg cd
  obtain ⟨ab,bz⟩ := triple_shape t
  let G : Finset Ω := {a,b,z}
  have ia : a ∈ G := by simp [G]
  have ib : b ∈ G := by simp [G]
  have iz : z ∈ G := by simp [G]
  have hi (x) (i : x ∈ G) : d ≤ x := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl
    exacts [j.le,(j.trans ab).le,(j.trans (ab.trans bz)).le]
  obtain ⟨g,k,m⟩ := u G hi _ qd
  have pin : Pin (g a) (g b) :=
    ⟨g z,(k.2.2 [a,b,z] 1 (by simp [ia,ib,iz])).mp t⟩
  exact (crest_le (run_below reg (m _ ia).1 pin.no_prev)).trans_lt (m _ ia).2

theorem positive_space (qd : q < D) : crest reg q < D := by
  obtain ⟨x,y,_,_,_,i,_,_,_,_,w,_⟩ := active_roof_below reg (F:=∅) (by simp) qd
  exact (crest_le (run_below reg i.1 w.pin.no_prev)).trans_lt i.2.1

theorem early_positive (qd : q < D) (qj : q ≤ J) : EarlyCoverage reg D q := by
  refine ⟨(least_blocks reg).stopped reg,positive_space reg qd,?_⟩
  intro p t
  have c := (Iio_leastPosCoreI_countable reg).mono
    (show Set.Iio p ⊆ Set.Iio D from fun _ j => j.trans (t.trans qd))
  exact ⟨_,posNext_lt_D_of_lt_jumpThreshold reg (t.trans_le qj),(posNext_spec reg c).2.1⟩

theorem early_signed (sd : S ≤ D) (qs : q < S) (k : ∀ p < q, posNext p < S) :
    EarlyCoverage reg S q := by
  have c := (Iio_leastPosCoreI_countable reg).mono
    (show Set.Iio S ⊆ Set.Iio D from fun _ j => j.trans_le sd)
  refine ⟨(stopped_stage_iff reg).mpr sd,cofinal_space reg c (signed_stage_cofinal reg) qs,?_⟩
  intro p t
  have e := c.mono (show Set.Iio p ⊆ Set.Iio S from fun _ j => j.trans (t.trans qs))
  exact ⟨_,k _ t,(posNext_spec reg e).2.1⟩

theorem Holes.past_jump (v : Holes D xs l) : ∃ y ∈ xs, J < y := by
  by_contra! k
  have ne : xs ≠ [] := by
    intro e
    have n := v.long reg
    simp [e] at n
  have j : xs.toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr (List.head_mem ne)⟩
  have mem := List.mem_toFinset.mp (xs.toFinset.max'_mem j)
  have w := early_positive reg (before_last v.1 _ mem) (k _ mem)
  obtain ⟨b,t,m⟩ := w.row (fun _ i => xs.toFinset.le_max' _ (List.mem_toFinset.mpr i)) l
  obtain ⟨y,u,e,n⟩ := v.2 _ t
  exact n (m _ e _ u.le v.1)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_stage_cofinal
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.early_positive
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.early_signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Holes.past_jump

