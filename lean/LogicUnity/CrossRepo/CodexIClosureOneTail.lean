import LogicUnity.CrossRepo.CodexIClosureOne
import LogicUnity.CrossRepo.CodexSignedILastSnare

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

open CodexSignedILastFault CodexSignedILastFrontier
open CodexSignedILastCorridor CodexSignedILastSnare

/-- Each initial part of a later gap fits into an earlier panel below d.
For the reverse comparison use a positive copy at d with the marked
endpoint S included. This forces a reachable upper bound for the
entire copied test, contradicting the definition of the later gap. -/
theorem earlier (s : LastCut a S) (no : ¬Contact a) (w : Start reg a d)
    (ds : d < S) (small : ∀ y, a < y → y < d → ¬PosCoreI y) (h : Pin a S)
    (u : Gap reg a r x) (dr : d ≤ r) (xs : x ≤ S) (rp : r ≤ p) (px : p < x) :
    ∃ b z, a < b ∧ z < d ∧ ∃ g k, Segment reg a r p b z g k := by
  by_contra deny
  apply u.stop
  refine ⟨u.before.le,?_⟩
  intro F lim
  let G := F.filter (r ≤ ·)
  let A : Finset Ω := G ∪ {a,d,stepUp reg d,S,T}
  have sub : G ⊆ A := Finset.subset_union_left
  have ia : a ∈ A := by simp [A]
  have id' : d ∈ A := by simp [A]
  have is' : S ∈ A := by simp [A]
  obtain ⟨f,t,l⟩ := w.pc A
  have md : Pin a (f d) := by
    refine ⟨f (stepUp reg d),?_⟩
    simpa only [List.map_cons,List.map_nil,t.2.1 _ ia w.pin.lt] using
      t.2.2 [a,d,stepUp reg d] 1 (by simp [A]) (w.pin.at_succ (cov_step reg _))
  have ms : Pin a (f S) := by
    refine ⟨f T,?_⟩
    simpa only [List.map_cons,List.map_nil,t.2.1 _ ia w.pin.lt] using
      t.2.2 [a,S,T] 1 (by simp [A]) (h.at_succ (cov_step reg _))
  obtain ⟨b,v,j,bf,fv,vd⟩ := interval reg s no w small md (l _ id')
  have fs : f S < v := by
    have tr : Fact [f d,f S,f T] 1 := t.2.2 [d,S,T] 1 (by simp [A])
      (((w.zone reg s no ds.le).atBase ds le_rfl h).at_succ (cov_step reg _))
    exact (triple_shape tr).2.trans (j.blocks bf fv tr)
  have bs := bf.trans (t.1 _ id' _ is' ds).le
  obtain ⟨q,qp,g,_,k⟩ : ∃ q < p, ∃ g k, Segment reg a b (f S) r q g k := by
    apply (segments (u.prefixPanel _ rp px) (j.prefixPanel _ bs fs)).resolve_left
    rintro ⟨z,zs,g,k,w⟩
    exact deny ⟨b,z,j.base.pin.lt,zs.trans_lt (fs.trans_le vd),g,k,w⟩
  have mark : Pin a q := k.finish ▸ (k.endpoints bs le_rfl).2.2.mp ms
  have rq := k.right.le
  have reach : Reach r q := by
    rcases rq.eq_or_lt with e|e
    · exact e ▸ reach_refl _
    exact (k.right.atBase e le_rfl mark).reach
  have high (y) (i : y ∈ G) : r ≤ y := (Finset.mem_filter.mp i).2
  have low (y) (i : y ∈ G) : b ≤ f y :=
    bf.trans ((dr.trans (high _ i)).eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun e => (t.1 _ id' _ (sub i) e).le))
  have up (y) (i : y ∈ G) : f y < f S :=
    t.1 _ (sub i) _ is' ((lim _ (Finset.mem_filter.mp i).1).trans_le xs)
  have into (y) (i : y ∈ G.image f) : b ≤ y ∧ y ≤ f S := by
    obtain ⟨y,iH,rfl⟩ := Finset.mem_image.mp i
    exact ⟨low _ iH,(up _ iH).le⟩
  have cp : PosCopy O G (g ∘ f) := posCopy_comp (botI_le reg d) (posCopy_mono_subset t sub)
    (fun _ i => Finset.mem_image_of_mem _ i) (posCopy_of_copy (k.copy into))
  have cp' : PosCopy r G (g ∘ f) :=
    ⟨cp.1,fun _ i j => (j.not_ge (high _ i)).elim,cp.2.2⟩
  have bound (y) (i : y ∈ G) : r ≤ (g ∘ f) y ∧ (g ∘ f) y < q :=
    ⟨(k.out _ (low _ i) (up _ i).le).1,
      (k.strict _ _ (low _ i) (up _ i) le_rfl).trans_eq k.finish⟩
  have carry (y) (i : y ∈ G) (z) (m : z ∈ G) (j : Fact [a,y,z] 1) :
      Fact [a,(g ∘ f) y,(g ∘ f) z] 1 := by
    apply k.track (low _ i) (up _ m).le
    simpa only [List.map_cons,List.map_nil,t.2.1 _ ia w.pin.lt] using
      t.2.2 [a,y,z] 1 (by simp [ia,sub i,sub m]) j
  obtain ⟨m,k',v'⟩ := u.extend lim rq (qp.trans px) cp' bound carry
  obtain ⟨y,z,o⟩ := reach.2 (F.image m) (fun _ i => by
    obtain ⟨_,e,rfl⟩ := Finset.mem_image.mp i
    exact v' _ e)
  have inc (y) (i : y ∈ F) := Finset.mem_image_of_mem m i
  exact ⟨_,posCopy_comp le_rfl k' inc z,fun _ i => o _ (inc _ i)⟩

/-- Signed closure with just one positive core in the open interval
after the last cut, when that core is a start and the stage is marked. -/
theorem closed (s : LastCut a S) (no : ¬Contact a) (w : Start reg a d)
    (ds : d < S) (uniqueCore : ∀ y, a < y → y < S → PosCoreI y → y = d)
    (c : PosCoreI S) (h : Pin a S) : S = K := by
  by_contra n
  have bad := (stageOneI_le_leastCoreI reg).lt_of_ne n
  have sp (y) (ay : a ≤ y) (ys : y < S) (pc : PosCoreI y) : Sparse y := by
    rcases ay.eq_or_lt with rfl|ay
    · exact (Cut.first s.cut).sparse
    exact (uniqueCore _ ay ys pc).symm ▸ w.sparse
  have free : FreeStage reg a := fun p ap ps e =>
    sparse_cap (sp _ ap ps (core_of_reach e.pin.reach c)) reg _ e
  have gentle : Gentle reg a d := by
    refine ⟨w.pc,w.pin.lt.le,?_,?_⟩
    · intro p ap pd pc y z _ t
      by_contra! e
      exact (Wide.some reg t e).not_sparse (sp _ ap (pd.trans_lt ds) pc)
    intro p ap pd pc y _ _ e
    exact (sparse_cap (sp _ ap (pd.trans_lt ds) pc) reg _ e).elim
  obtain ⟨b,G,t⟩ := CodexSignedILastSnare.fault reg c s no h free bad
  obtain ⟨U,l⟩ := signedLimit_iff.mp (s.covers reg)
  apply CodexSignedILastRooted.unbounded reg s w.pin.lt.le ds
  intro H m
  obtain ⟨f,⟨k,lim⟩,late',df⟩ := ((l (H ∪ G)).and
    ((late reg l G t.bound).and (drift reg c s no h free bad l ds le_rfl))).exists
  have kg := copy_mono_subset k Finset.subset_union_right
  have kh := copy_param (copy_mono_subset k Finset.subset_union_left) (botI_le reg a)
  have fs := lim _ (Finset.mem_union_right H t.gen.root)
  have live (pin : Pin a (f a)) : ¬Sparse (f a) ∧ ¬Hit reg a d (f a) := by
    refine ⟨fun q => sparse_cap q reg _ (CodexSignedILastSnare.stretch reg c t kg late' pin),?_⟩
    rintro ⟨p,ap,pd,u⟩
    exact sparse_cap (sp _ ap (pd.trans_lt ds) (CodexSignedILastHits.old reg gentle pd df u)) reg _ u
  have none (y) (dy : d < y) (ys : y < S) (pc : PosCoreI y) :=
    dy.ne' (uniqueCore _ (w.pin.lt.trans dy) ys pc)
  obtain ⟨r,x,j,dr,rf,fx⟩ := CodexSignedILastCorridor.contain reg c s no h gentle df fs
    (fun _ dy yf => none _ dy (yf.trans_lt fs)) (t.reaches kg).no_prev live
  have rs := rf.trans_lt fs
  have xs : x ≤ S := by
    by_contra! sx
    exact none r dr rs (core_of_reach
      ((j.prefixPanel _ rs.le sx).atBase rs le_rfl h).reach c)
  have ne : H.Nonempty := ⟨a,m.root⟩
  let y := H.max' ne
  have i : y ∈ H := H.max'_mem _
  have low (z) (i : z ∈ H) := rf.trans ((m.high _ i).eq_or_lt.elim
    (fun e => (congrArg f e).le) (fun e => (kh.1 _ m.root _ i e).le))
  have top (p) (i' : p ∈ H) : f p ≤ f y :=
    (H.le_max' _ i').eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun e => (kh.1 _ i' _ i e).le)
  obtain ⟨b,z,ab,zd,g,_,v⟩ := earlier reg s no w ds
    (fun y ay yd pc => yd.ne (uniqueCore _ ay (yd.trans ds) pc)) h j dr.le xs
    (low _ i) (j.inside m (posCopy_of_copy kh) rf fx i)
  have into (z) (i : z ∈ H.image f) : r ≤ z ∧ z ≤ f y := by
    obtain ⟨_,k,rfl⟩ := Finset.mem_image.mp i
    exact ⟨low _ k,top _ k⟩
  have cp := kh.comp (fun _ i => Finset.mem_image_of_mem _ i) (v.copy into)
  exact ⟨_,cp,fun _ i => ⟨ab.le.trans (v.out _ (low _ i) (top _ i)).1,
    (v.out _ (low _ i) (top _ i)).2.trans_lt zd⟩⟩

#print axioms closed

end LogicUnity.CrossRepo.CodexIClosureOne
