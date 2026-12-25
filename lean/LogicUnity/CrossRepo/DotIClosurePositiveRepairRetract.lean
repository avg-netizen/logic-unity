import LogicUnity.CrossRepo.DotIClosurePositiveRepairMinimal
import LogicUnity.CrossRepo.ImageCoreCrossingSignedBounds

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {a b c d p q r z x y t:Ω} {F G H:Finset Ω} {U V W:Ultrafilter (Ω→Ω)} {f g:Ω→Ω}
theorem PositiveLimit.pull_high (v : PositiveLimit a S U) (l : pullBound reg U q < S)
    (k : pullBound reg U q ≤ x) : ∀ᶠ f in U.toFilter, q ≤ f x := by
  have e := (pullBound_in reg U q).resolve_left l.not_ge
  rcases k.eq_or_lt with rfl|k
  · exact e
  exact (e.and (v {pullBound reg U q,x})).mono fun f h =>
    h.1.trans (h.2.1.1 _ (by simp) _ (by simp) k).le

theorem PositiveLimit.pull_test (v : PositiveLimit a S U) (xs : x < S) :
    x < pullBound reg U q ↔ ∀ᶠ f in U.toFilter, f x < q := by
  refine ⟨pullBound_low reg,fun t => lt_of_not_ge fun h => ?_⟩
  obtain ⟨f,l,r⟩ := (t.and (v.pull_high reg (h.trans_lt xs) h)).exists
  exact l.not_ge r

theorem PositiveLimit.pull_comp (v : PositiveLimit a S U) (w : PositiveLimit a S V) :
    pullBound reg (composeCopies U V) = pullBound reg U ∘ pullBound reg V := by
  funext q
  let y := pullBound reg (composeCopies U V) q
  let z := pullBound reg U (pullBound reg V q)
  have e (x) (xs : x < S) : x < y ↔ x < z := by
    rw [(v.comp w).pull_test reg xs,v.pull_test reg xs]
    change (∀ᶠ f in U.toFilter, ∀ᶠ g in V.toFilter, g (f x) < q) ↔ _
    exact eventually_congr ((v {x}).mono fun _ i =>
      (w.pull_test reg (i.2 _ (Finset.mem_singleton_self _))).symm)
  apply le_antisymm
  · exact le_of_not_gt fun t => lt_irrefl _ ((e _ (t.trans_le (pullBound_le reg _ _))).mp t)
  exact le_of_not_gt fun t => lt_irrefl _ ((e _ (t.trans_le (pullBound_le reg _ _))).mpr t)


-- In the top positive parameter band the inverse cut is internal:
-- every lower bound has a finite positive witness above it.
theorem PositiveLimit.pull_lt_of_lt_posNext (v:PositiveLimit b S U)
    (small:(Set.Iio b).Countable)
    (qs:q<posNext b) : pullBound reg U q<S := by
  have no:¬PosCovers b q:=fun C=>((posNext_spec reg small).2.2.1 _ C).not_gt qs
  classical
  unfold PosCovers at no
  push Not at no
  obtain ⟨G,N⟩:=no
  obtain ⟨g,P,L⟩:=(positiveLimit_iff.mpr ⟨U,v⟩) G
  let A:=G.image g
  have bad : ∀ h,PosCopy b A h→∃ z∈A,q≤h z:=by
    intro h H
    have sub (z) (hz:z∈G):g z∈A:=Finset.mem_image_of_mem _ hz
    obtain ⟨z,hz,B⟩:=N (h∘g) (posCopy_comp le_rfl P sub H)
    exact ⟨g z,sub z hz,B⟩
  have low:∀ z∈A,z<S:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
    exact L _ hw
  have ne:A.Nonempty:=by
    obtain ⟨z,hz,_⟩:=bad id (posCopy_id _ _)
    exact ⟨z,hz⟩
  let x:=A.max' ne
  have hx:x∈A:=A.max'_mem ne
  have h:∀ᶠ f in U.toFilter,q≤f x:=(v A).mono fun f J=>by
    obtain ⟨z,hz,B⟩:=bad f J.1
    rcases (A.le_max' _ hz).eq_or_lt with eq|lt
    · change z=x at eq
      rw [eq] at B
      exact B
    exact B.trans (J.1.1 _ hz _ hx lt).le
  exact (wellFounded_lt.min_le (s:={z | S≤z∨∀ᶠ f in U.toFilter,q≤f z})
    (Or.inr h)).trans_lt (low _ hx)

theorem PositiveLimit.pull_cut_top (v:PositiveLimit b S U)
    (small:(Set.Iio b).Countable) (top:posNext b=S)
    (C:Cut q) (qs:q<S) : Cut (pullBound reg U q) := by
  rintro zs n h k ⟨x,i,e⟩ y j
  by_contra! t
  obtain ⟨f,⟨g,_⟩,m,w⟩:=((v zs.toFinset).and ((pullBound_low reg e).and
    (v.pull_high reg (v.pull_lt_of_lt_posNext reg small (top.symm ▸ qs)) t))).exists
  have z:=g.2.2 zs n (fun _ o=>List.mem_toFinset.mpr o) h
  exact w.not_gt (C z (by simpa using k) ⟨_,List.mem_map_of_mem i,m⟩ (f y)
    (by rw [←List.map_dropLast];exact List.mem_map_of_mem j))

theorem MinimalPositive.proj (v : MinimalPositive a S U) (x : Ω) :
    pullBound reg U (pullBound reg U x) = pullBound reg U x := by
  have k := congrFun (v.free.1.pull_comp reg v.free.1) x
  rwa [v.idem,Function.comp_apply,eq_comm] at k

theorem MinimalPositive.back_bound (v : MinimalPositive a S U) (w : PositiveLimit a S V) :
    ∃ W, PositiveLimit a S W ∧
      ∀ x, pullBound reg W (pullBound reg U (pullBound reg V (pullBound reg U x))) =
        pullBound reg U x := by
  obtain ⟨W,t,r⟩ := v.back _ (v.free.1.comp w)
  refine ⟨_,t,fun x => ?_⟩
  have k := congrArg (fun X => pullBound reg X x) r
  simp only [t.pull_comp reg ((v.free.1.comp w).comp v.free.1),
    (v.free.1.comp w).pull_comp reg v.free.1,v.free.1.pull_comp reg w,Function.comp_apply] at k
  exact k

/-- A self-map of the retract with a left inverse is increasing.
The well order then forces it to be at least the identity. -/
theorem MinimalPositive.push (v : MinimalPositive a S U) (w : PositiveLimit a S V)
    (q : pullBound reg U x = x) : x ≤ pullBound reg U (pullBound reg V x) := by
  obtain ⟨W,_,t⟩ := v.back_bound reg w
  let m := pullBound reg U ∘ pullBound reg V
  have k : Monotone m := (pullBound_monotone reg U).comp (pullBound_monotone reg V)
  have h (y) (j : pullBound reg U y = y) : pullBound reg W (m y) = y := by
    have a := t y
    rwa [j] at a
  change x ≤ m x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra! l
    have r : pullBound reg U (m x) = m x := v.proj reg _
    have e := (ih _ l r).antisymm (k l.le)
    exact l.ne ((h _ r).symm.trans ((congrArg (pullBound reg W) e.symm).trans (h _ q)))

/-- A signed limit, inserted between two applications of the
minimal idempotent, changes no inverse boundary. -/
theorem MinimalPositive.sandwich (v : MinimalPositive a S U) (w : PositiveLimit a S V) (x : Ω) :
    pullBound reg U (pullBound reg V (pullBound reg U x)) = pullBound reg U x := by
  obtain ⟨W,k,j⟩ := v.back_bound reg w
  have e := v.push reg k (v.proj reg (pullBound reg V (pullBound reg U x)))
  rw [j,v.proj] at e
  exact e.antisymm (v.push reg w (v.proj reg x))

theorem MinimalPositive.on_range (v : MinimalPositive a S U) (w : PositiveLimit a S V)
    (q : pullBound reg U x = x) : pullBound reg U (pullBound reg V x) = x := by
  have h := v.sandwich reg w x
  rwa [q] at h

#print axioms PositiveLimit.pull_comp
#print axioms PositiveLimit.pull_lt_of_lt_posNext
#print axioms PositiveLimit.pull_cut_top
#print axioms MinimalPositive.sandwich
#print axioms MinimalPositive.on_range
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
