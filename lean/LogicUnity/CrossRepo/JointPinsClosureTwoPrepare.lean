import LogicUnity.CrossRepo.JointPinsClosureTwoSteps

/-!
# Copies at the first limiting start

A response at any proper input between the second successor and
the common top can fix everything strictly below the limiting
start. The only points at or below the second successor that
change must land at or above that second successor.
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


variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

structure TwoCopy (d b t a : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop where
  copy : PosCopy a d F f
  root : d ∈ F
  high : b ∈ F
  floor : d ≤ f d
  raised : b ≤ f b
  ceiling : f b ≤ t
  changed : ∀ z ∈ F, z ≤ b → f z ≠ z → b ≤ f z

theorem TwoSteps.prepare (L : TwoSteps q d p b t S)
    (e : E n x y) (k : y n < S) (j : i < n) (v : b ≤ y i) (u : y i ≤ t)
    (M : d ∈ F) (P : p ∈ F) (B : b ∈ F) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ TwoCopy d b t (x n) F f := by
  classical
  have s := e.shape.right _ _ j le_rfl
  have g := (L.band hreg).le.trans v
  have R := (L.high hreg).lower g u
  have z : d ≤ x i := by
    rcases (e.shape.le _ j.le).eq_or_lt with h|h
    · exact g.trans_eq h.symm
    exact incoming_floor hreg (L.rigid hreg) R
      (descend hreg e (JointPinsCoreHardWalls.reach_refl _) j s h)
  have Z : Marked (Response n x y E E) (y n) d d := by
    have N := row_system hreg e j ((botElem_le hreg _).trans_lt L.limit.1)
      ((L.high hreg).lower z ((e.shape.le _ j.le).trans u))
    exact (N.dichotomy hreg (L.rigid hreg)).resolve_right fun H =>
      (L.two.lt.trans_le v).ne (L.toFirstLimit.only hreg L.one H.2 u).symm
  obtain ⟨A,AL,T⟩ := Z
  let C' := insert q (F.filter (· < d))
  have m : C'.Nonempty := Finset.insert_nonempty _ _
  have hA : C'.max' m < d := (Finset.mem_insert.mp (C'.max'_mem m)).elim
    (fun r => r.trans_lt L.limit.1) (fun r => (Finset.mem_filter.mp r).2)
  obtain ⟨r,h,l,_,G⟩ := L.limit.2 _ hA
  let W := insert (y i) (F ∪ A)
  have Y : y i ∈ W := Finset.mem_insert_self _ _
  have K : F ⊆ W := fun _ z => by simp [W,z]
  obtain ⟨f,H,V⟩ := G.fixed _ _ _ e k _ j (l.le.trans g) u W (by
    intro z m
    simp only [W,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|m|m
    exacts [s,low _ m,AL _ m])
  have X : PosCopy (x n) (x 0) W f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have D := X.restrict K
  have fd := T _ _ H (fun _ z => by simp [W,z])
  have fy := H.pin _ j.le Y
  have fp := le_of_not_gt (L.one.2 (fd.trans_lt (D.mono _ M _ P L.one.lt)))
  have fb := le_of_not_gt (L.two.2 (fp.trans_lt (D.mono _ P _ B L.two.lt)))
  have upper : f b ≤ t := by
    have f' := fy.le.trans ((e.shape.le _ j.le).trans u)
    rcases v.eq_or_lt with h|h
    exacts [(congrArg f h).le.trans f',(H.mono _ (K B) _ Y h).le.trans f']
  have fixes (z) (m' : z ∈ F) (j : z < d) : f z = z :=
    V _ (K m') ((C'.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨m',j⟩))).trans h.le)
  refine ⟨f,⟨D.mono,D.fix,fun _ s z => H.pin _ s (K z),D.bound,D.keep⟩,
    ⟨D.mono,fixes,D.bound,D.keep⟩,M,B,fd,fb,upper,?_⟩
  intro z m' w a
  rcases w.eq_or_lt with rfl|w
  · exact fb
  rcases (L.two.le_of_lt w).eq_or_lt with rfl|j'
  · exact le_of_not_gt (L.two.2 (fp.lt_of_ne a.symm))
  rcases (L.one.le_of_lt j').eq_or_lt with h'|l'
  · subst z
    have V : Reach (f d) (f (y i)) :=
      H.keep _ _ _ R (fun _ _ => ⟨K M,Y⟩)
    have k' := H.mono _ (K M) _ Y ((L.one.lt.trans L.two.lt).trans_le v)
    have b' := le_of_not_gt (L.one.2 (fd.lt_of_ne a.symm))
    refine le_of_not_gt (L.two.2 (b'.lt_of_ne ?_))
    intro t
    exact JointPinsQFreeResetReduction.not_reach_of_covBy_lt (t ▸ L.one) k' V
  exact (a (fixes _ m' l')).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TwoSteps.prepare
