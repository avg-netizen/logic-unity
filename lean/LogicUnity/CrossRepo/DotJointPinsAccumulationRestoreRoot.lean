import LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveComponent
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationRestoreRoot
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_le)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsRoom (On)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationInactiveComponent DotJointPinsAccumulationPocketBelow
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r h l a : Ω} {F : Finset Ω} {f : Ω → Ω}

def RestoreEarlier (d r l : Ω) : Prop :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → r < y n → y n ≤ l →
    i < n → r ≤ y i → Marked (Response n x y E E) (y n) d d → FixThrough r n x y

/-- Restore the actual lower prefix in a positive copy that fixes d and r.
Only marked smaller rows with real coordinates above r require an
independent restoration argument. Adjacent unmarked rows are automatic. -/
theorem restore_fixed_root_step (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (lh : l ≤ h) (E0 : RestoreEarlier d r l)
    (P : PosCopy a d F f) (O : o ∈ F) (D : d ∈ F) (R : r ∈ F)
    (Fd : f d = d) (Fr : f r = r)
    {n : ℕ} {x y : ℕ → Ω} (e : E n x y) (m : On F n x y)
    (Y : y n ≤ l) (FY : f (y n) ≤ h) :
    E n (restoreThrough r f ∘ x) (restoreThrough r f ∘ y) := by
  rcases le_or_gt (y n) r with W | W
  · have L (i) (b : i ≤ n) : y i ≤ r := b.eq_or_lt.elim
      (fun H => (congrArg y H).le.trans W) (fun H => (e.shape.right _ _ H le_rfl).le.trans W)
    exact e.congr (fun _ b => (show restoreThrough r f _ = _ from if_pos
      ((e.shape.le _ b).trans (L _ b))).symm)
      (fun _ b => (show restoreThrough r f _ = _ from if_pos (L _ b)).symm)
  have V := (Y.trans lh).trans_lt (G.bound.trans_lt U.base.bound)
  have bound := FY.trans G.bound
  by_cases Z : ∃ i < n, r ≤ y i
  · obtain ⟨i, si, ri⟩ := Z
    have iy := e.shape.right _ _ si le_rfl
    by_cases Md : Marked (Response n x y E E) (y n) d d
    · have RY := (show Reach r h from G.top.1).lower ri (iy.le.trans (Y.trans lh))
      have A := ((G.row.plain hreg PB.no_incoming PB.no_cofinal) e V si ri
        (iy.le.trans (Y.trans (lh.trans G.bound))) RY Md).2
      exact keep_root_pin hreg e m P R Fr.ge W A (fun _ => E0 e W Y si ri Md)
    have A := QuietObstruction.exceptional hreg U e V si (PB.low.le.trans ri)
      (iy.le.trans (Y.trans (lh.trans G.bound))) Md
    have I := (A.motion.map P O D (m _ si.le).2 (m _ le_rfl).2)
    rw [P.fix _ O A.motion.lo, Fd] at I
    rcases ri.eq_or_lt with E | E
    · have K := U.immediate hreg A.motion
      have K' := U.immediate hreg I
      have Rf : f (y i) = y i := (congrArg f E.symm).trans (Fr.trans E)
      have Fc : f (y n) = y n := by
        rw [Rf] at K'
        exact K'.unique_right K
      have All (j) (J : j < n) : y j ≤ r :=
        (K.le_of_lt (e.shape.right _ _ J le_rfl)).trans E.ge 
      have XN : restoreThrough r f (x n) = x n := by
        rcases (e.shape.le _ le_rfl).eq_or_lt with H | H
        · rw [H]; exact (show restoreThrough r f (y n) = f (y n) from if_neg W.not_ge).trans Fc
        exact if_pos ((K.le_of_lt H).trans E.ge)
      exact e.congr (fun j J => by
        rcases J.eq_or_lt with J | J
        · subst j
          exact XN.symm
        exact (show restoreThrough r f _ = _ from if_pos ((e.shape.le _ J.le).trans (All _ J))).symm)
        (fun j J => by
          rcases J.eq_or_lt with J | J
          · subst j
            exact ((show restoreThrough r f (y n) = f (y n) from if_neg W.not_ge).trans Fc).symm
          exact (show restoreThrough r f _ = _ from if_pos (All _ J)).symm)
    exact A.restore si e m P.mono R Fr.ge PB.low.le E (U.immediate hreg I) (QuietObstruction.direct hreg U I bound)
  push Not at Z
  have H := Fr.ge.trans_lt (P.mono _ R _ (m _ le_rfl).2 W)
  exact restore_lower (FiniteLayer.base r) e m W Z
    ((show Reach r h from G.top.1).lower W.le (Y.trans lh))
    ((show Reach r h from G.top.1).lower H.le FY) H
    (restore_order P.mono R Fr.ge) (P.keep _ _ _ e m) R Fr.ge P.mono

/-- A crossing with arbitrarily large fixed-root replies must expose
an earlier actual marked row that does not fix through the enclosing root.
The earlier roof is bounded by l, strictly below the crossing's roof. -/
theorem crossing_finds_earlier_restore_failure (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (rl : r ≤ l) (lh : l ≤ h) (Lev : PrefixLevel r l)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (si : i < n)
    (xl : x i ≤ l) (ly : l < y i)
    (Reply : ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ (∀ z ∈ F, z ≤ d → f z = z) ∧ f r = r) :
    ¬RestoreEarlier d r l := by
  classical
  intro E0
  obtain ⟨A, AL, AT⟩ := Lev
  let T := {o,d,r,l,y i} ∪ A
  have iy := e.shape.right _ _ si le_rfl
  obtain ⟨f,C,D,Fr⟩ := Reply T (by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl) | m
    exacts [(botElem_le hreg _).trans_lt (ly.trans iy), PB.low.trans (rl.trans_lt (ly.trans iy)),
      rl.trans_lt (ly.trans iy), ly.trans iy, iy, (AL _ m).trans_lt (ly.trans iy)])
  have dT : d ∈ T := by simp [T]
  have rT : r ∈ T := by simp [T]
  have lT : l ∈ T := by simp [T]
  have yT : y i ∈ T := by simp [T]
  have sub : A ⊆ T := Finset.subset_union_right
  have Fd := D _ dT le_rfl
  have Fly := (C.mono _ lT _ yT ly).trans_eq (C.pin _ si.le yT)
  have SX := (e.shape.left _ _ si le_rfl)
  have B : PosCopy (x n) d T f := ⟨C.mono,fun _ b z => D _ b z.le,C.bound,C.keep⟩
  let u := restoreThrough r f
  have M : PosCopy (x n) r A u := by
    refine ⟨fun _ z _ w g => restore_order C.mono rT Fr.ge _ (sub z) _ (sub w) g,
      fun _ z g => if_pos g.le, ?_, ?_⟩
    · intro z m
      rcases le_or_gt z r with L | L
      · exact (show u z = z from if_pos L).trans_lt (L.trans_lt (Fr.symm.trans_lt (((C.mono _ rT _ yT (rl.trans_lt ly)).trans_eq (C.pin _ si.le yT)).trans SX)))
      exact (show u z = f z from if_neg L.not_ge).trans_lt (C.bound _ (sub m))
    intro k p q T' On
    have Y := AL _ (On _ le_rfl).2
    have fY : f (q k) ≤ h := ((Y.eq_or_lt.elim (fun Z => (congrArg f Z).le)
      (fun Z => (C.mono _ (sub (On _ le_rfl).2) _ lT Z).le)).trans
        (Fly.le.trans (xl.trans lh)))
    exact restore_fixed_root_step hreg U PB G lh E0 B (by simp [T]) dT rT Fd Fr T'
      (fun _ b => ⟨sub (On _ b).1,sub (On _ b).2⟩) Y fY
  have Fu := AT A (Finset.Subset.refl _) _ _ _ M (fun _ _ H => if_pos H)
  rcases rl.eq_or_lt with Z | Z
  · exact (Fly.trans_le xl).ne ((congrArg f Z).symm.trans (Fr.trans Z))
  exact (Fly.trans_le xl).not_ge (Fu.trans_eq (show u l = f l from if_neg Z.not_ge))

/-- In a least failed marked row, failure to fix the whole prefix is
already failure to fix the two named roots on one finite support. -/
theorem least_restore_failure_requires_root_shift
    (U : QuietObstruction q d t δ) (PB : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (Y : y n ≤ h) (W : r < y n)
    (si : i < n) (ry : r ≤ y i) (Md : Marked (Response n x y E E) (y n) d d)
    (Earlier : ∀ l < y n, RestoreEarlier d r l)
    (No : ¬FixThrough r n x y) :
    ∃ F : Finset Ω, (∀ z ∈ F, z < y n) ∧
      ∀ f, Response n x y E E F f →
        (∀ z ∈ F, z ≤ d → f z = z) → f r ≠ r := by
  classical
  by_contra! Fail
  apply No
  have RR := (show Reach r h from G.top.1).lower ry ((e.shape.right _ _ si le_rfl).le.trans Y)
  have Z := ((G.row.plain hreg PB.no_incoming PB.no_cofinal) e
    (Y.trans_lt (G.bound.trans_lt U.base.bound)) si ry
    ((e.shape.right _ _ si le_rfl).le.trans (Y.trans G.bound)) RR Md).2
  have rx : r < x n := lt_of_not_ge fun X => W.not_ge ((Z _ le_rfl X).symm.le.trans X)
  intro F FL
  let T := {o,d,r} ∪ F
  have Sub : F ⊆ T := Finset.subset_union_right
  obtain ⟨f,C,Fd,Fr⟩ := Fail T (by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m
    exacts [(botElem_le hreg _).trans_lt W,PB.low.trans W,W,FL _ m])
  have B : PosCopy (x n) d T f := ⟨C.mono,fun _ m z => Fd _ m z.le,C.bound,C.keep⟩
  let u := restoreThrough r f
  refine ⟨u, ⟨fun _ b _ c J => restore_order C.mono (by simp [T]) Fr.ge _ (Sub b) _ (Sub c) J,
    ?_, ?_, ?_, ?_⟩, fun _ _ X => if_pos X⟩
  · intro z m L
    by_cases H : z ≤ r
    · exact if_pos H
    exact (show u z = f z from if_neg H).trans (C.fix _ (Sub m) L)
  · intro j J m
    rcases le_or_gt (y j) r with H | H
    · exact (show u (y j) = y j from if_pos H).trans
        (Z _ J ((e.shape.le _ J).trans H)).symm
    exact (show u (y j) = f (y j) from if_neg H.not_ge).trans (C.pin _ J (Sub m))
  · intro z m
    rcases le_or_gt z r with H | H
    · exact (show u z = z from if_pos H).trans_lt (H.trans_lt rx)
    exact (show u z = f z from if_neg H.not_ge).trans_lt (C.bound _ (Sub m))
  · intro k x' y' E On
    have yl := FL _ (On _ le_rfl).2
    have fy := (C.bound _ (Sub (On _ le_rfl).2)).le.trans ((e.shape.le _ le_rfl).trans Y)
    exact restore_fixed_root_step hreg U PB G (yl.le.trans Y) (Earlier _ yl) B
      (by simp [T]) (by simp [T]) (by simp [T]) (Fd _ (by simp [T]) le_rfl) Fr E
      (fun _ b => ⟨Sub (On _ b).1,Sub (On _ b).2⟩) le_rfl fy

/-- A failure below the tested cap has a witness at a least actual roof
with a finite named-root obstruction, rather than an unspecified failure
to restore the entire lower interval. -/
theorem least_named_root_obstruction (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (lh : l ≤ h) (No : ¬RestoreEarlier d r l) :
    ∃ (n i : ℕ) (x y : ℕ → Ω), E n x y ∧ r < y n ∧ y n ≤ l ∧
      i < n ∧ r ≤ y i ∧ Marked (Response n x y E E) (y n) d d ∧
      ∃ F : Finset Ω, (∀ z ∈ F, z < y n) ∧
        ∀ f, Response n x y E E F f → (∀ z ∈ F, z ≤ d → f z = z) → f r ≠ r := by
  classical
  let Bad : Set Ω := {u | ¬RestoreEarlier d r u}
  obtain ⟨u,H,Min⟩ := (@wellFounded_lt Ω _ _).has_min Bad ⟨l,No⟩
  have ul := le_of_not_gt (Min _ No)
  change ¬RestoreEarlier d r u at H
  unfold RestoreEarlier at H
  push Not at H
  obtain ⟨n,i,x,y,e,ry,yu,si,R,M,N⟩ := H
  have Eq : y n = u := yu.eq_or_lt.resolve_right fun Lt =>
    Min _ (fun K => N (K e ry le_rfl si R M)) Lt
  have Prev : ∀ v < y n, RestoreEarlier d r v :=
    fun v hv => of_not_not fun D => Min v D (hv.trans_eq Eq)
  have T := least_restore_failure_requires_root_shift hreg U PB G e (yu.trans (ul.trans lh))
    ry si R M Prev N
  exact ⟨n,i,x,y,e,ry,yu.trans ul,si,R,M,T⟩

theorem inactive_crossing_descends_restore_failure (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (PB : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h) (P : PocketBelow d r a h δ)
    (S : SourceGeometry (o) d r a t δ l) (N : ¬AnyMotion (o) d a)
    (lh : l < h) (Mr : AnyMotion (o) d r) (Outer : PrefixLevel d h) (Lev : PrefixLevel r l)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (ax : a ≤ x i) (xl : x i ≤ l) (ly : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d) (Move : x i < y i) :
    ¬RestoreEarlier d r l := by
  obtain ⟨Y,yh,Fix⟩ := inactive_component_marked_crossing hreg U J PB G P S N lh
    Mr Outer e V si ax xl ly Md Move
  exact crossing_finds_earlier_restore_failure hreg U PB G (P.low.le.trans S.longer.le) lh.le Lev
    e si xl Y (inactive_crossing_replies_fix_root hreg U PB G P S N Mr e V si ax xl Y yh.le Md Fix)

#print axioms restore_fixed_root_step
#print axioms crossing_finds_earlier_restore_failure
#print axioms least_restore_failure_requires_root_shift
#print axioms least_named_root_obstruction
#print axioms inactive_crossing_descends_restore_failure
end LogicUnity.CrossRepo.DotJointPinsAccumulationRestoreRoot
