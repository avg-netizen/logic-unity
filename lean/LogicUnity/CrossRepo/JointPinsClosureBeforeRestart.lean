import LogicUnity.CrossRepo.JointPinsClosureBeforeFixed

/-!
# The local restart at the last moving input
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}

theorem outside_lower {A : Finset Ω} (e : E n x y)
    (M : j ∈ A) (h : j < u) (Y : u < x n) (X : x n ≤ v) (W : v < y n)
    (R : Reach j (y n)) (L : PrefixLevel j v)
    (D : ∀ i < n, j ≤ y i → FixThrough j n x y) :
    Outside u A n x y := by
  have z := h.trans Y
  have pos : 0 < n := by
    by_contra! s
    obtain rfl := Nat.eq_zero_of_le_zero s
    have T : Reach (x 0) (y 0) :=
      e.congr (by intro i k; interval_cases i; rfl) (by intro i k; interval_cases i; rfl)
    exact W.not_ge (L.blocks (T.param z) X)
  have low (i) (s : i < n) : y i < j := lt_of_not_ge fun l =>
    W.not_ge (L.blocks ((D _ s l).age e z) X)
  refine ⟨pos,fun _ i => (low _ i).trans h,?_⟩
  intro F r f B m H _ _ k
  have J := B M
  have fj := H.fix _ J h
  have T : Reach (f j) (f (y n)) := H.keep _ _ _ R (fun _ _ => ⟨J,(m _ le_rfl).2⟩)
  rw [fj] at T
  have y' := fj.ge.trans_lt (H.mono _ J _ (m _ le_rfl).1 z)
  have G (i) (l : i < n) : (f ∘ y) i < j :=
    (H.fix _ (m _ l.le).2 ((low _ l).trans h)).trans_lt (low _ l)
  have I := shorten_terminal (H.keep _ _ _ e m) pos T y'.le G z.le k le_rfl
  refine E.congr I ?_ ?_ <;> intro i l <;> rcases l.eq_or_lt with rfl|l
  · simp
  · simp [l.ne,H.fix _ (m _ l.le).1 ((e.shape.le _ l.le).trans_lt ((low _ l).trans h))]
  · simp
  simp [l.ne,H.fix _ (m _ l.le).2 ((low _ l).trans h)]

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.out (g : w < v) (B : l ≤ δ) (L : ∀ z < l, ∀ h < z, h ≤ v) :
    ∃ A, Exterior u v l A := by
  classical
  obtain ⟨A,J⟩ := D.stuck.base.out
  let Z := insert a (insert d (insert q A))
  have e' := D.motion.1
  have k := D.stuck.limit.1.trans e'
  refine ⟨Z,?_,?_⟩
  · intro z m
    simp only [Z,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [(D.start hreg).le,e'.le,k.le,(J.1 _ m).trans k.le]
  intro n x y e V X Y W
  have t' := V.trans_le B
  rcases lt_or_ge t (y n) with s|s
  · obtain ⟨n',f,T⟩ := J.2 _ _ _ e t' (k.trans X) (Y.trans D.upper) s
    refine ⟨n',fun _ j => (f _ j).trans k,?_⟩
    intro F u' f Z' m H _ _ j
    have Q := Z' (by simp [Z] : q ∈ Z)
    exact T _ _ _ (fun _ z => Z' (by simp [Z,z])) m
      ⟨H.mono,fun _ p h => H.fix _ p (h.trans k),H.bound,H.keep⟩ Q (H.fix _ Q k) j
  have h := g.trans W
  have r' := (D.r_le hreg).trans_lt h
  have a' := (D.start hreg).trans (X.trans_le Y)
  rcases (D.long hreg g).eq_or_lt with p'|p'
  · have R := (D.stuck.limit.reach hreg D.stuck.lt.le).2.lower
      ((e'.trans X).le.trans (Y.trans W.le)) s
    refine outside_lower e (by simp [Z] : d ∈ Z) e' X Y W R
      (show PrefixLevel d v from p'.symm ▸ D.band.level) ?_
    intro i j z
    have U := L _ V _ (e.shape.right _ _ j le_rfl)
    have X' := D.stuck.limit.floor e t' j z (U.trans D.upper)
    have M := D.mark hreg g e t' h j z U
    rcases lt_or_ge (x i) b with Q|Q
    · rcases lt_or_ge (x i) a with R|R
      · exact (D.band.first.hold hreg e (a'.trans W).le t' j X' R M).2
      exact (D.band.finite_touch hreg D.stuck e t' j R
        ((e.shape.le _ j.le).trans (U.trans p'.le)) ((D.layer.all _ Q).resolve_left R.not_gt) M).2
    exact D.band.short_fixed hreg D.stuck D.prior D.first D.layer D.next (D.brief hreg)
      D.upper D.high (fun _ k => L _ V _ (k.trans_le (e.shape.le _ le_rfl))) e t' r'
      j Q ((e.shape.le _ j.le).trans (U.trans p'.le)) M
  have H := le_of_not_gt fun z => p'.not_ge (L _ V _ z)
  refine outside_lower e (by simp [Z] : a ∈ Z) (D.start hreg) X Y W
    (Reach.lower D.band.top.1 (a'.trans W).le H) D.level ?_
  intro i j z
  exact (D.promote hreg g e t' r' (L _ V) j z (.inr H)
    (D.mark hreg g e t' h j (D.first.1.le.trans z) (L _ V _ (e.shape.right _ _ j le_rfl)))).2

theorem MovingInterval.restart (g : w < v) (k : v < l) (B : l ≤ δ)
    (L : ∀ z < l, ∀ h < z, h ≤ v) : RestartRegion u w v l :=
  ⟨D.step.lt.trans g,D.step.le,g,(PrefixLevel.base _).next D.step,
    D.quiet hreg g B L,k,D.top hreg g,
    fun _ _ _ e V _ j _ _ => L _ V _ (e.shape.right _ _ j le_rfl),
    fun _ _ _ e V _ j h _ y => D.fixed hreg g e (V.trans_le B) y (L _ V) j h,
    D.out hreg g B L⟩

theorem MovingInterval.local_restart (g : w < v) (H : v ⋖ k) (J : k ⋖ l) :
    RestartRegion u w v l :=
  D.restart hreg g (H.lt.trans J.lt) (le_of_not_gt (J.2 (D.stuck.room D.upper H)))
    (fun _ h _ j => H.le_of_lt (j.trans_le (J.le_of_lt h)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.outside_lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.out
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.restart
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.local_restart
