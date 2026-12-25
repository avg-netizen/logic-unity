import LogicUnity.CrossRepo.DotIClosurePositiveRepairRigid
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
theorem pos_drift_limit (u : PosCovers a b) (v : ¬PosRigidOver a x) :
    ∃ U, PositiveLimit a b U ∧ Drifts U x := by
  obtain ⟨U,h⟩ := simultaneous (fun F f => PosCopy a F f ∧ (∀ t ∈ F, f t < b) ∧ f x ∉ F)
    (fun s k => ⟨posCopy_mono_subset k.1 s,fun _ i => k.2.1 _ (s i),fun j => k.2.2 (s j)⟩)
    (fun F => pos_flexible_avoid u v F F)
  exact ⟨U,fun F => (h F).mono fun _ k => ⟨k.1,k.2.1⟩,
    fun y => (h {y}).mono fun _ t e => t.2.2 (Finset.mem_singleton.mpr e)⟩
theorem PositiveLimit.inj (u : PositiveLimit a b U) (k : SendsTo U x z) (j : SendsTo U y z) :
    x = y := by
  obtain ⟨_,⟨c,_⟩,l,r⟩ := ((u {x,y}).and (Filter.Eventually.and k j)).exists
  exact poscopy_injective c (by simp) (by simp) (l.trans r.symm)

theorem PositiveLimit.rigid (u : PositiveLimit a b U) (v : PosRigidOver a x) : SendsTo U x x := by
  obtain ⟨G,_,h⟩ := v
  exact (u G).mono fun _ k => h _ k.1

theorem PositiveLimit.flexible (u : PositiveLimit a b U) (n : ¬PosRigidOver a x) (e : SendsTo U x y) :
    ¬PosRigidOver a y :=
  fun r => n ((u.inj e (u.rigid r)).symm ▸ r)

theorem PositiveLimit.comp (u : PositiveLimit a b U) (v : PositiveLimit a b V) :
    PositiveLimit a b (composeCopies U V) := by
  intro F
  change ∀ᶠ f in U.toFilter, ∀ᶠ g in V.toFilter,
    PosCopy a F (g ∘ f) ∧ ∀ t ∈ F, (g ∘ f) t < b
  refine (u F).mono fun f k => (v (F.image f)).mono fun g j => ?_
  have sub (t) (i : t ∈ F) := Finset.mem_image_of_mem f i
  exact ⟨posCopy_comp le_rfl k.1 sub j.1,fun _ i => j.2 _ (sub _ i)⟩

theorem posDrifts_comp (d : Drifts U x) (v : PositiveLimit a b V) :
    Drifts (composeCopies U V) x := by
  intro z
  change ∀ᶠ f in U.toFilter, ∀ᶠ g in V.toFilter, g (f x) ≠ z
  by_cases j : ∃ y, SendsTo V y z
  · obtain ⟨y,h⟩ := j
    exact (d y).mono fun _ e => (V.em _).resolve_left (fun t => e (v.inj t h))
  exact Eventually.of_forall fun _ => (V.em _).resolve_left (fun t => j ⟨_,t⟩)
theorem PositiveLimit.move (u : PositiveLimit a b U) (c : PosCovers a b) (F : Finset Ω) :
    ∃ V, PositiveLimit a b V ∧ (∀ x, Drifts U x → Drifts V x) ∧
      ∀ x ∈ F, ¬PosRigidOver a x → Drifts V x := by
  induction F using Finset.induction_on with
  | empty => exact ⟨U,u,fun _ h => h,by simp⟩
  | @insert x F _ ih =>
    obtain ⟨V,v,j,k⟩ := ih
    by_cases i : PosRigidOver a x
    · exact ⟨V,v,j,fun y h n => k _ ((Finset.mem_insert.mp h).resolve_left
        fun e => n (e.symm ▸ i)) n⟩
    rcases drift_or_sends V x with h|⟨y,e⟩
    · exact ⟨V,v,j,fun _ o n => (Finset.mem_insert.mp o).elim (fun t => t.symm ▸ h)
        (fun t => k _ t n)⟩
    obtain ⟨W,w,d⟩ := pos_drift_limit c (v.flexible i e)
    refine ⟨_,v.comp w,fun _ r => posDrifts_comp (j _ r) w,?_⟩
    intro z m n
    rcases Finset.mem_insert.mp m with rfl|l
    · exact e.comp_drift d
    exact posDrifts_comp (k _ l n) w

def FreePositiveLimit (a b : Ω) (U : Ultrafilter (Ω → Ω)) : Prop :=
  PositiveLimit a b U ∧ ∀ x, ¬PosRigidOver a x → Drifts U x

theorem freePositiveLimit_iff : PosCovers a b ↔ ∃ U, FreePositiveLimit a b U := by
  refine ⟨?_,fun ⟨U,h,_⟩ => positiveLimit_iff.mpr ⟨U,h⟩⟩
  intro c
  obtain ⟨U,u⟩ := positiveLimit_iff.mp c
  let admissible (F : Finset Ω) (f : Ω → Ω) := PosCopy a F f ∧ (∀ x ∈ F, f x < b) ∧
    ∀ x ∈ F, ¬PosRigidOver a x → ∀ y ∈ F, f x ≠ y
  have all (F) : ∃ f, admissible F f := by
    obtain ⟨V,v,_,k⟩ := u.move c F
    have e : ∀ᶠ f in V.toFilter, ∀ x ∈ F, ¬PosRigidOver a x → ∀ y ∈ F, f x ≠ y := by
      refine (eventually_all_finset F).mpr (fun x i => ?_)
      by_cases h : PosRigidOver a x
      · exact Eventually.of_forall (fun _ n => (n h).elim)
      have t : ∀ᶠ f in V.toFilter, ∀ y ∈ F, f x ≠ y :=
        (eventually_all_finset F).mpr fun y _ => k x i h y
      exact t.mono (fun _ j _ => j)
    obtain ⟨f,⟨j,r⟩,g⟩ := ((v F).and e).exists
    exact ⟨f,j,r,g⟩
  obtain ⟨V,w⟩ := simultaneous admissible (fun m k =>
    ⟨posCopy_mono_subset k.1 m,fun _ i => k.2.1 _ (m i),
      fun _ i n _ j => k.2.2 _ (m i) n _ (m j)⟩) all
  exact ⟨_,fun F => (w F).mono fun _ h => ⟨h.1,h.2.1⟩,
    fun x n y => (w {x,y}).mono fun _ t => t.2.2 x (by simp) n y (by simp)⟩

#print axioms pos_drift_limit
#print axioms PositiveLimit.comp
#print axioms PositiveLimit.move
#print axioms freePositiveLimit_iff
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
