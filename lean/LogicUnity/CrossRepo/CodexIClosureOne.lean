import LogicUnity.CrossRepo.CodexSignedILastCorridor

namespace LogicUnity.CrossRepo.CodexIClosureOne

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreCofinalLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e p q r v x y z : Ω} {xs ys zs : List Ω} {l n m i j : ℕ}
variable {A F G H : Finset Ω} {f g : Ω → Ω}

open CodexSignedILastWall
variable (reg : Reg Ω)

open CodexSignedILastWallPath

open CodexSignedILastWallBlocks

open CodexSignedILastWallLow

open CodexSignedILastWallShift

open CodexSignedILastWallDescent
open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
open GeminiClosureIPosCoreLastCut RoadClosureIHead CodexSignedILastLate
open CodexSignedILastGate CodexSignedILastStep CodexSignedILastMarked
open CodexSignedILastMove CodexSignedILastCompact CodexSignedILastForced
open CodexSignedILastSpan CodexSignedILastLengths
local notation "S" => stageOneI reg

open CodexSignedILastPartition CodexSignedILastRegion
open CodexSignedILastBuild CodexSignedILastNoGates
open CodexSignedILastWindows CodexSignedILastReturn
local notation "T" => stepUp reg S
local notation "N" => posNext T

open CodexSignedILastEnclosure

open CodexSignedILastQuiet

open CodexSignedILastSquare
local notation "K" => leastCoreI reg

open CodexSignedILastChamber ImageCoreSignedRestart

open CodexSignedILastRooted Filter
variable {U : Ultrafilter (Ω → Ω)}

open CodexSignedILastSuccStage
local notation "O" => botI reg

open CodexSignedILastShifts CodexSignedILastBases
variable {P : Ω → Prop}

open CodexSignedILastPeak CodexSignedILastRank
open Ordinal ImageCoreOrdinal
open scoped Ordinal

open CodexSignedILastLevels CodexSignedILastCoreTail

open CodexSignedILastLimited DotIClosureRelativeReach

open CodexSignedILastGap

open CodexSignedILastGentle

open CodexSignedILastHits

/-- Below the first positive core after the last cut, each marked point
lies in a panel ending strictly before a marked gap endpoint. -/
theorem interval (s : LastCut a S) (no : ¬Contact a) (w : Start reg a d)
    (small : ∀ x, a < x → x < d → ¬PosCoreI x) (k : Pin a y) (yd : y < d) :
    ∃ r x, Gap reg a r x ∧ r ≤ y ∧ y < x ∧ x ≤ d := by
  let A := {r | a < r ∧ Reach r y}
  have j : y ∈ A := ⟨k.lt,reach_refl _⟩
  let r := wellFounded_lt.min A ⟨_,j⟩
  obtain ⟨ar,ry⟩ : a < r ∧ Reach r y := wellFounded_lt.min_mem A _
  have mr := k.ancestor ar ry
  have earlier (p) (ap : a < p) (pr : p < r) (t : Reach p r) : False :=
    wellFounded_lt.not_lt_min A (show p ∈ A from ⟨ap,t.trans ry⟩) pr
  have st := cov_step reg a
  have wall : Wall (stepUp reg a) r := by
    intro zs i t len hi low v m
    by_contra! h
    obtain ⟨p,ip,pr,z,_⟩ := crossing_drop t len low m h
    exact earlier p (st.1.trans_le (hi _ ip)) pr z
  have sp := wall.sparse (sparse_covBy st) (le_of_not_gt (st.2 ar))
  have li : Limited a (stepUp reg a) r := by
    refine ⟨s.cut,sparse_covBy st,st.1,?_⟩
    intro p ap pl _ z t _ _ h
    obtain rfl := ap.eq_of_not_lt (fun z => st.2 z pl)
    exact (Cut.first s.cut).sparse.triple_covBy h
  let B := {x | r < x ∧ Pin a x ∧ ¬Reach r x}
  have i : d ∈ B := ⟨ry.1.trans_lt yd,w.pin,
    fun v => small r ar (ry.1.trans_lt yd) (core_of_reach v w.pc)⟩
  let x := wellFounded_lt.min B ⟨_,i⟩
  obtain ⟨rx,mx,stop⟩ : r < x ∧ Pin a x ∧ ¬Reach r x := wellFounded_lt.min_mem B _
  have xd : x ≤ d := wellFounded_lt.min_le i
  have yx : y < x := lt_of_not_ge (fun z => stop (ry.trim rx.le z))
  refine ⟨r,x,⟨mx,rx,stop,?_,?_⟩,ry.1,yx,xd⟩
  · intro t rt tx
    refine ⟨s,no,mr,sp,rt,?_,?_⟩
    · intro z rz zt az
      apply linked reg s no az ar.le rz
      by_contra n
      exact wellFounded_lt.not_lt_min B (show z ∈ B from ⟨rz,az,n⟩) (zt.trans_lt tx)
    intro p v z ap pr rz _ tr
    rcases ap.eq_or_lt with eq|lt
    · subst p
      have adj := (Cut.first s.cut).sparse.triple_covBy tr
      refine ⟨mr,?_,⟨_,tr⟩,adj⟩
      by_contra! vr
      obtain rfl := rz.eq_of_not_lt (adj.2 vr)
      exact no (mr.contact le_rfl tr)
    exact (CodexSignedILastLimited.exclude reg li wall no mr
      (le_of_not_gt (st.2 lt)) pr rz tr).elim
  refine ⟨s.cut,sp,ar,?_⟩
  intro p ap pr t y z _ _ tr
  rcases ap.eq_or_lt with eq|lt
  · subst p
    exact (Cut.first s.cut).sparse.triple_covBy tr
  exact (earlier p lt pr t).elim

/-- Every fixed label above the start is eventually trapped in the
same gap as the image of the start in a positive limit. -/
theorem confined (s : LastCut a S) (no : ¬Contact a) (w : Start reg a d)
    (v : Coherent d U)
    (dy : d ≤ y) :
    ∀ᶠ f in U.toFilter, ∀ r x, Gap reg a r x → r ≤ f d → f d < x → f y < x := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    rcases dy.eq_or_lt with rfl|dy
    · exact Eventually.of_forall fun _ _ _ _ _ h => h
    by_cases k : Pin a y
    · have pin := (w.zone reg s no dy.le).atBase dy le_rfl k
      apply (v {d,y,stepUp reg y}).mono
      intro f h r x b rf fx
      have t : Fact [f d,f y,f (stepUp reg y)] 1 :=
        h.1.2.2 [d,y,stepUp reg y] 1 (by simp) (pin.at_succ (cov_step reg _))
      exact (triple_shape t).2.trans (b.blocks rf fx t)
    have m : InternalTerminal a y := by
      by_contra t
      have reach : Reach a y := ⟨(w.pin.lt.trans dy).le,Local.of_covers (s.positive reg)⟩
      exact k ((Cut.pin_inside reg s.cut t reach le_rfl (w.pin.lt.trans dy)).mpr reach)
    obtain ⟨p,z,ap,t⟩ := m
    obtain ⟨pz,zy⟩ := triple_shape t
    rcases le_or_gt d p with dp|pd
    · apply ((v {d,p,z,y}).and (ih p (pz.trans zy) dp)).mono
      rintro f ⟨h,b⟩ r x g rf fx
      have fp : f d ≤ f p := dp.eq_or_lt.elim (fun e => (congrArg f e).le)
        (fun l => (h.1.1 _ (by simp) _ (by simp) l).le)
      exact g.blocks (rf.trans fp) (b _ _ g rf fx) (y:=f z)
        (h.1.2.2 [p,z,y] 1 (by simp) t)
    obtain ⟨_,dz,m,e⟩ := (w.zone reg s no dy.le).cross ap pd dy.le le_rfl t
    apply ((v {a,z,y}).and (ih z zy dz)).mono
    rintro f ⟨h,b⟩ r x g rf fx
    have tr : Fact [a,f z,f y] 1 := by
      simpa only [List.map_cons,List.map_nil,h.1.2.1 _ (by simp) w.pin.lt] using
        h.1.2.2 [a,z,y] 1 (by simp) (m.at_succ e)
    have j := (Cut.first s.cut).sparse.triple_covBy tr
    by_contra! l
    obtain rfl := l.eq_of_not_lt (j.2 (b _ _ g rf fx))
    exact no (g.marked.contact le_rfl tr)

/-- A signed limit drifting above the first positive start gives
positive coverage fixing that start. -/
theorem positive (s : LastCut a S) (no : ¬Contact a) (w : Start reg a d)
    (ds : d < S) (small : ∀ x, a < x → x < d → ¬PosCoreI x)
    (u : SignedLimit a S U) (drift : ∀ᶠ f in U.toFilter, d < f a) :
    PosCovers (stepUp reg d) S := by
  obtain ⟨V,v⟩ := ImageCoreCofinalLift.coherent_iff.mp w.pc
  intro F
  let G := insert d (insert (stepUp reg d) (F.filter (d ≤ ·)))
  have high (y) (i : y ∈ G) : d ≤ y := by
    rcases Finset.mem_insert.mp i with rfl|i
    · exact le_rfl
    rcases Finset.mem_insert.mp i with rfl|i
    · exact (cov_step reg _).1.le
    exact (Finset.mem_filter.mp i).2
  have jd : d ∈ G := Finset.mem_insert_self ..
  have jt : stepUp reg d ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have k : ∀ᶠ f in V.toFilter, ∀ y ∈ G, ∀ r x,
      Gap reg a r x → r ≤ f d → f d < x → f y < x :=
    (eventually_all_finset G).mpr fun y i => confined reg s no w v (high y i)
  obtain ⟨f,⟨t,l⟩,b⟩ := ((v (insert a G)).and k).exists
  have ia : a ∈ insert a G := Finset.mem_insert_self ..
  have sub : G ⊆ insert a G := Finset.subset_insert ..
  have pin : Pin a (f d) := by
    refine ⟨f (stepUp reg d),?_⟩
    simpa only [List.map_cons,List.map_nil,t.2.1 _ ia w.pin.lt] using
      t.2.2 [a,d,stepUp reg d] 1 (by simp [jd,jt]) (w.pin.at_succ (cov_step reg _))
  obtain ⟨r,x,gap,rf,fx,xd⟩ := interval reg s no w small pin (l _ (sub jd))
  let A := G.image f
  have id' : f d ∈ A := Finset.mem_image_of_mem _ jd
  have ne : A.Nonempty := ⟨_,id'⟩
  let m := A.max' ne
  have rm : r ≤ m := rf.trans (A.le_max' _ id')
  have mx : m < x := by
    obtain ⟨y,i,e⟩ := Finset.mem_image.mp (A.max'_mem ne)
    exact e.symm.trans_lt (b y i r x gap rf fx)
  obtain ⟨z,zs,g,_,j⟩ : ∃ z < S, ∃ g h, Segment reg a r m d z g h := by
    apply (segments (w.zone reg s no ds.le).panel (gap.prefixPanel _ rm mx)).resolve_left
    rintro ⟨z,zm,g,_,j⟩
    apply CodexSignedILastRooted.unbounded reg s w.pin.lt.le ds
    intro H h
    obtain ⟨k,⟨q,l⟩,dh⟩ := ((u H).and drift).exists
    have low (y) (i : y ∈ H) : d ≤ k y :=
      dh.le.trans ((h.high _ i).eq_or_lt.elim (fun e => (congrArg k e).le)
        (fun e => (q.1 _ h.root _ i e).le))
    have into (y) (i : y ∈ H.image k) : d ≤ y ∧ y ≤ S := by
      obtain ⟨y,iH,rfl⟩ := Finset.mem_image.mp i
      exact ⟨low _ iH,(l _ iH).le⟩
    have e := (copy_param q (botI_le reg a)).comp
      (fun _ i => Finset.mem_image_of_mem _ i) (j.copy into)
    exact ⟨_,e,fun _ i =>
      ⟨gap.base.pin.lt.le.trans (j.out _ (low _ i) (l _ i).le).1,
        (j.out _ (low _ i) (l _ i).le).2.trans_lt (zm.trans_lt (mx.trans_le xd))⟩⟩
  have low (y) (i : y ∈ G) : r ≤ f y :=
    rf.trans ((high _ i).eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun e => (t.1 _ (sub jd) _ (sub i) e).le))
  have up (y) (i : y ∈ G) : f y ≤ m := A.le_max' _ (Finset.mem_image_of_mem _ i)
  have into (y) (i : y ∈ G.image f) : r ≤ y ∧ y ≤ m := by
    obtain ⟨y,iH,rfl⟩ := Finset.mem_image.mp i
    exact ⟨low _ iH,up _ iH⟩
  have cp : PosCopy O G (g ∘ f) := posCopy_comp (botI_le reg d) (posCopy_mono_subset t sub)
    (fun _ i => Finset.mem_image_of_mem _ i) (posCopy_of_copy (j.copy into))
  have cp' : PosCopy d G (g ∘ f) :=
    ⟨cp.1,fun _ i h => (h.not_ge (high _ i)).elim,cp.2.2⟩
  let B := insert S F
  have n : B.Nonempty := Finset.insert_nonempty ..
  have q := B.le_max' S (Finset.mem_insert_self ..)
  have e := cov_step reg (B.max' n)
  refine CodexSignedILastReset.reset reg
    (w.zone reg s no ((ds.le.trans q).trans e.1.le))
    (fun _ i => (B.le_max' _ (Finset.mem_insert_of_mem i)).trans_lt e.1)
    jd jt (fun _ i sy => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨i,sy⟩))) cp' (q.trans e.1.le) ?_ ?_
  · intro y i
    have b := j.out _ (low _ i) (up _ i)
    exact ⟨b.1,b.2.trans_lt zs⟩
  intro x i y m h
  apply j.track (low _ i) (up _ m)
  simpa only [List.map_cons,List.map_nil,t.2.1 _ ia w.pin.lt] using
    t.2.2 [a,x,y] 1 (by simp [i,m]) h

#print axioms positive

end LogicUnity.CrossRepo.CodexIClosureOne
