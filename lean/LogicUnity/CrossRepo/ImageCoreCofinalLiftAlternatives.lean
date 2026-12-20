import LogicUnity.CrossRepo.ImageCoreCofinalLiftPermanentCover

/-!
# One-coordinate tests for cofinal signed copying

In the proper limit case the universal test asks only whether D
itself can be lowered in each finite high diagram, with no upper
bound on any later image. If this test succeeds but cofinal copying
fails, the first obstruction lies strictly above D. Its interval
already carries the entire positive language with D fixed and ends
strictly before the first signed stage over D.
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


open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "C" => leastCoreI reg
local notation "O" => botI reg

def MoveFirst : Prop :=
  ∀ H : Finset Ω, leastPosCoreI reg ∈ H → (∀ x ∈ H, leastPosCoreI reg ≤ x) →
    ∀ b < leastPosCoreI reg, ∃ f, Copy (botI reg) H f ∧ b < f (leastPosCoreI reg) ∧
      f (leastPosCoreI reg) < leastPosCoreI reg

theorem move_first_iff : MoveFirst reg ↔ ¬ Marked reg D := by
  constructor
  · rintro h ⟨b,v,H,i,u,k⟩
    obtain ⟨f,t,l,m⟩ := h H i u b v
    apply m.not_ge
    apply k _ t
    intro x j
    rcases (u _ j).lt_or_eq with w|w
    · exact l.trans (t.1 _ i _ j w)
    rwa [← w]
  intro n H i h b v
  by_contra! k
  exact n ⟨b,v,H,i,h,fun _ t u => k _ t (u _ i)⟩

theorem move_of_cofinal (t : CofinalSignedCopy reg D) : MoveFirst reg := by
  intro H i h b v
  obtain ⟨f,k,u⟩ := t H h b v
  exact ⟨f,k,u _ i⟩

theorem proper_limit_move_iff (lim : ∀ n, positive reg n < D) :
    D = C ↔ MoveFirst reg := by
  have h := (jumpThreshold_eq_D_iff_proper_limit reg).mpr lim
  rw [proper_limit_eq_signed_iff reg lim,move_first_iff,← cofinal_marked_iff reg h,not_not]

structure LaterMark (d : Ω) : Prop where
  above : leastPosCoreI reg < d
  below : d < next (leastPosCoreI reg)
  marked : Marked reg d
  split : TailSplit reg d
  separates : Separates d Set.univ
  positive : ∃ x y, FirstPermanent reg d x y ∧ PosCovers x d
  hole : ∃ xs l, Holes (leastPosCoreI reg) xs l

theorem later_mark_iff : (MoveFirst reg ∧ ¬CofinalSignedCopy reg D) ↔
    ∃ d, LaterMark reg d ∧ ∀ x < d, ¬Marked reg x := by
  constructor
  · rintro ⟨m,n⟩
    obtain ⟨d,q,b,k,t,w⟩ := marked_stage reg n
    have e := q.lt_of_ne (fun p => (move_first_iff reg).mp m (p.symm ▸ k))
    have s := t.separates reg q
    exact ⟨d,⟨e,b,k,t,s,s.positive_cover reg e,t.holes reg e⟩,w⟩
  rintro ⟨d,h,w⟩
  exact ⟨(move_first_iff reg).mpr (w _ h.above),(marked_iff reg).mpr ⟨d,h.marked⟩⟩

theorem LaterMark.gap (h : LaterMark reg d) :
    J < D ∧ posNext (run reg D 1) ≤ d ∧ d < next D := by
  obtain ⟨x,y,t,k⟩ := h.positive
  have le : run reg D 1 ≤ x := le_of_not_gt (fun e => (cov_step reg D).2 t.high e)
  have c := (next_spec reg (Iio_leastPosCoreI_countable reg)).2.2.1.mono
    (show Set.Iio (run reg D 1) ⊆ Set.Iio (next D) from fun _ i =>
      i.trans (le.trans_lt (((triple_shape (t.pair.2 _ le_rfl)).1.trans t.pair.1).trans h.below)))
  exact ⟨h.split.jump reg h.above,(posNext_spec reg c).2.2.1 _
    (posCovers_mono_left le k),h.below⟩

theorem cofinal_of_move (m : MoveFirst reg)
    (r : J = D ∨ next D ≤ posNext (run reg D 1) ∨
      (∀ d, D < d → d < next D → ¬ Separates d Set.univ) ∨ (∀ xs l, ¬ Holes D xs l)) :
    CofinalSignedCopy reg D := by
  by_contra n
  obtain ⟨d,h,_⟩ := (later_mark_iff reg).mp ⟨m,n⟩
  obtain ⟨t,p,q⟩ := h.gap reg
  rcases r with e|e|e|e
  · exact e.not_lt t
  · exact q.not_ge (e.trans p)
  · exact e d h.above h.below h.separates
  obtain ⟨xs,l,v⟩ := h.hole
  exact e _ _ v

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.proper_limit_move_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.later_mark_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LaterMark.gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cofinal_of_move

