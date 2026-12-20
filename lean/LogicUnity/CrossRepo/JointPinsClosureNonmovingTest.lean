import LogicUnity.CrossRepo.JointPinsClosureMovingSup

/-!
# A finite test separating moving from nonmoving inputs

After the greatest moving common input, every later common
point has a finite test preventing its image from becoming
a moving input. If an image were moving, composition would
supply a response to the very test that excludes the motion.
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


variable {r δ w : Ω} {i : ℕ}

theorem MovingMaximum.inside (M : MovingMaximum (o) d a t)
    (H : Reach b t) (g : d < b) (l : b ≤ a) : AnyMotion (o) d b := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder b
  obtain ⟨c,N⟩ := M.moves (g.trans_le l)
  exact ⟨p,pull_reach hreg N (H.lower l (M.reaches.shape.le 0 le_rfl)) g w⟩

theorem MovingMaximum.no_later (M : MovingMaximum (o) d a t)
    (H : Reach w t) (g : a < w) (l : w ≤ b) (v : b ≤ t) :
    ¬ AnyMotion (o) d b := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,u⟩ := exists_covBy_of_noMaxOrder w
  rintro ⟨c,N⟩
  exact g.not_ge (M.greatest _ H ⟨p,pull_reach hreg N (H.lower l v)
    (M.lower.trans_lt g) u⟩)

theorem nonmoving_test (g : o < d) (h : d < w) (N : ¬AnyMotion (o) d w) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ w) ∧ ∀ F, A ⊆ F → ∀ r q f,
      PosCopy r q F f → f (o) = (o) → ¬AnyMotion (o) d (f w) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,u⟩ := exists_covBy_of_noMaxOrder w
  by_contra! J
  refine N ⟨p,h,unfold_E.mpr ⟨trip_shape g h.le u.lt,?_⟩⟩
  intro B low
  let A := insert w B
  obtain ⟨F,Z,r,q,f,H,fo,c,V⟩ := J A (by
    intro z s
    exact (Finset.mem_insert.mp s).elim Eq.le (fun s => u.le_of_lt (low _ s)))
  have W : w ∈ F := Z (Finset.mem_insert_self _ _)
  have Y : B ⊆ F := fun _ s => Z (Finset.mem_insert_of_mem s)
  have l (z) (k : z ∈ B) : f z ≤ f w :=
    (u.le_of_lt (low _ k)).eq_or_lt.elim
      (fun m => (congrArg f m).le) (fun m => (H.mono _ (Y k) _ W m).le)
  let G := insert (f w) (B.image f)
  have W' : f w ∈ G := Finset.mem_insert_self _ _
  have I (z) (k : z ∈ B) : f z ∈ G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem f k)
  obtain ⟨k,P,o',m⟩ := V.copy hreg (F:=G) (by
    intro z s
    rcases Finset.mem_insert.mp s with rfl|s
    · exact V.hi
    obtain ⟨v,a,rfl⟩ := Finset.mem_image.mp s
    exact (l _ a).trans_lt V.hi)
  refine ⟨k ∘ f,fun _ m _ s j => P.mono _ (I _ m) _ (I _ s) (H.mono _ (Y m) _ (Y s) j),
    fun _ _ v => (no_bottom hreg _ v).elim,?_,?_,?_⟩
  · intro i j s
    interval_cases i
    · exact (congrArg k fo).trans o'
    · exact m
    exact (lt_irrefl p (low _ s)).elim
  · intro z s
    rcases (l _ s).eq_or_lt with r|r
    · exact ((congrArg k r).trans m).trans_lt (h.trans u.lt)
    exact ((P.mono _ (I _ s) _ W' r).trans_eq m).trans (h.trans u.lt)
  intro n x y e J
  exact P.keep _ _ _ ((H.restrict Y).keep _ _ _ e J) (fun _ v =>
    ⟨I _ (J _ v).1,I _ (J _ v).2⟩)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingMaximum.no_later
#print axioms LogicUnity.CrossRepo.JointPinsClosure.nonmoving_test
