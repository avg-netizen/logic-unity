import LogicUnity.CrossRepo.DotJointPinsReachLimitRowInduction

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRestoreOrigin
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ v l k c : Ω}
variable {F : Finset Ω} {f : Ω → Ω} {s' : Ω}
variable {n i : ℕ} {x y : ℕ → Ω}

theorem source_row_forces_pin_step (U : QuietObstruction q d t δ)
    (T : DirectPin b v k) (B : d ≤ b) (H : b < v) (K : k ≤ t)
    (R : SourceRow (o) d b t δ) : v ⋖ k := by
  classical
  have M := T.motion ((botElem_le hreg _).trans_lt (U.limit.1.trans_le B)) H
  have Z := M.hi.le.trans K
  by_cases X : Marked (Response 2 (triple (o) b k) (triple (o) v k) E E) k d d
  · rcases R M.2 (K.trans_lt U.base.bound) (i:=1) (by decide) H.le Z T.reach X with ⟨_,Y⟩|E
    · exact (H.ne (Y 1 (by decide) le_rfl)).elim
    exact E.step
  exact U.immediate hreg
    (QuietObstruction.exceptional hreg U M.2 (K.trans_lt U.base.bound) (i:=1) (by decide)
      (B.trans H.le) Z X).motion

theorem exception_from_earlier_rows (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (A : SourceRowsBefore (o) d b t δ) (Act : AnyMotion (o) d b)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (g : b ≤ y i) (v : y i ≤ t) (R : Reach b (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (N : ¬Marked (Response n x y E E) (y n) b b) :
    y i ⋖ y n ∧ RootException d b n x y i := by
  classical
  obtain ⟨B,H⟩ := (dichotomy_from_earlier_rows hreg U D A Act e V s g v R M).resolve_left N
  refine ⟨B,H,le_of_not_gt fun L => N ⟨{b},by simpa using g.trans_lt B.lt,
    fun _ _ P I => (P.fix _ (I (Finset.mem_singleton_self _)) L).ge⟩,
    D.floor e V s g v R M,?_⟩
  intro m p a
  have w := a.lt_or_gt.resolve_right fun l =>
    B.2 (e.shape.right _ _ l p.le) (e.shape.right _ _ p le_rfl)
  have k := e.shape.right _ _ w s.le
  have L : y m < b := by
    refine lt_of_not_ge fun r => ?_
    have T := (dichotomy_from_earlier_rows hreg U D A Act e V p r (k.le.trans v) (R.lower r k.le) M).resolve_left N
    exact T.1.2 k B.lt
  exact ⟨D.before e V s g v R M p.le ((e.shape.le _ p.le).trans_lt L),L⟩

/-- Presence of a paired occurrence of the origin lets one restore
through it on an arbitrary finite support, at the full reach maximum. -/
theorem fixed_through_paired_origin (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (Act : AnyMotion (o) d b) (Top : IsGreatest {z | Reach b z} l) (B : l ≤ t)
    (e : E n x y) (Y : y n ≤ l) (G : b < y n) (s : i < n)
    (X : x i = b) (P : y i = b)
    (Same : ∀ m ≤ n, x m ≤ b → x m = y m) :
    FixThrough b n x y := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder b
  by_cases K' : k < y n
  swap
  · have H : y n ≤ k := le_of_not_gt K'
    intro F LF
    have Z (a) (m : a ∈ F) : a ≤ b := K.le_of_lt ((LF _ m).trans_le H)
    have Eq : x n = y n := (e.shape.le _ le_rfl).eq_or_lt.resolve_right
      (fun h => h.ne (Same _ le_rfl (K.le_of_lt (h.trans_le H))))
    refine ⟨id,⟨fun _ _ _ _ h => h,fun _ _ _ => rfl,?_,fun _ m => (LF _ m).trans_eq Eq.symm,
      fun _ _ _ e _ => by simpa using e⟩,by simp⟩
    intro a p m
    exact (Same _ p ((e.shape.le _ p).trans (Z _ m))).symm
  intro F LF
  let A := {d,b,k} ∪ F
  have AI : F ⊆ A := Finset.subset_union_right
  have AL (z) (m : z ∈ A) : z < y n := by
    simp only [A,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [D.low.trans G,G,K',LF _ m]
  obtain ⟨f,Q⟩ := e.respond A AL
  have fb : f b = b := (congrArg f P).symm.trans ((Q.pin _ s.le (P.symm ▸ (show b ∈ A from by simp [A]))).trans X)
  obtain ⟨g,R,E⟩ := D.rebase hreg U Act Top B
    (show PosCopy (x n) (x 0) A f from ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩)
    (by simp [A]) (by simp [A]) fb K (by simp [A]) (fun _ m => (AL _ m).le.trans Y)
  have Q' := R.restrict AI
  have gb := (E _ le_rfl).trans fb
  have keep (z) (m : z ∈ F) (H : z ≤ b) : g z = z :=
    H.eq_or_lt.elim (fun e => (congrArg g e).trans (gb.trans e.symm)) (Q'.fix _ m)
  have x0b : x 0 ≤ b := (Nat.zero_le i).eq_or_lt.elim
    (fun H => (congrArg x H).le.trans_eq X) (fun H => (e.shape.left _ _ H s.le).le.trans_eq X)
  refine ⟨g,⟨Q'.mono,fun _ m z => Q'.fix _ m (z.trans_le x0b),
    ?_,Q'.bound,Q'.keep⟩,keep⟩
  intro a c m
  rcases le_or_gt (y a) b with h|h
  · exact (keep _ m h).trans (Same _ c ((e.shape.le _ c).trans h)).symm
  exact (E _ h.le).trans (Q.pin _ c (AI m))

#print axioms source_row_forces_pin_step
#print axioms exception_from_earlier_rows
#print axioms fixed_through_paired_origin

end LogicUnity.CrossRepo.DotJointPinsReachLimitRestoreOrigin

