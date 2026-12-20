import LogicUnity.CrossRepo.ImageCoreCofinalLiftBlankRise

/-!
# Width one at the first free successor position

If a positive width-one edge starts at x, it also ends at each
earlier blank position p above x with no new pinning head in
between. In particular the only obstruction at x+2 is a triple
already ending there.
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


variable {reg : Reg Ω}

theorem Width.to_blank (w : Width reg 1 x y) (k : BlankAt d p) (dx : d ≤ x)
    (xp : x < p) (py : p ≤ y) (s : Separates d (Set.Iic (run reg y 1)))
    (empty : ∀ a, x < a → ¬ Pin a p) : Width reg 1 x p := by
  rcases py.eq_or_lt with e|l
  · rwa [e]
  have pins (a) (_u : d ≤ a) (v : Pin a p) : Pin a y := by
    rcases lt_trichotomy a x with u|u|u
    · exact (v.ancestor u (w.pin.reach.trim xp.le py)).trans w.pin
    · rw [u];exact w.pin
    exact (empty _ u v).elim
  obtain ⟨f,t⟩ := translate_exists reg l
  have e := run_cov reg p 1
  refine ⟨_,e.1,(triple_iff xp ((run_ge reg _ _).trans_lt e.1)).mpr ?_⟩
  intro F _ low
  have lim (a) (j : a ∈ F) := le_of_not_gt fun r => e.2 r (low _ j)
  have v := k.rise (dx.trans xp.le) t s pins lim
  have ih (a) (j : a ∈ F.image f) : a ≤ run reg y 1 := by
    obtain ⟨u,i,rfl⟩ := Finset.mem_image.mp j
    exact t.upper (lim _ i)
  obtain ⟨g,h,r,u⟩ := w.test ih
  have sub (a) (j : a ∈ F) := Finset.mem_image_of_mem f j
  exact ⟨g ∘ f,posCopy_comp xp.le v sub h,(congrArg g (t.move 0)).trans (r 0 (by decide)),
    fun _ i => ((u _ (sub _ i)).trans (run_mono reg xp.le _)).trans_lt e.1⟩

theorem Width.to_finite_blank (w : Width reg 1 x y) (k : BlankAt d p) (dx : d ≤ x)
    (xp : x < p) (py : p ≤ y) (s : Separates d (Set.Iic (run reg y 1)))
    (e : p < crest reg x) : Width reg 1 x p := by
  apply w.to_blank k dx xp py s
  intro a l t
  exact (crest_le (run_below reg l t.no_prev)).not_gt (t.lt.trans e)

theorem Width.first_square (w : Width reg 1 x y) (dx : d ≤ x)
    (k : BlankAt d (run reg x 2)) (s : Separates d (Set.Iic (run reg y 1))) :
    Fact [x,run reg x 1,run reg x 2,run reg x 3,run reg x 4] 2 := by
  have le : run reg x 2 ≤ y := le_of_not_gt fun r => (run_cov reg _ 1).2 w.gap r
  exact square_fact (w.to_finite_blank k dx (run_strict reg x (show 0 < 2 by decide)) le s
    (run_lt_crest reg x 2))


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.to_blank
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.to_finite_blank
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.first_square
