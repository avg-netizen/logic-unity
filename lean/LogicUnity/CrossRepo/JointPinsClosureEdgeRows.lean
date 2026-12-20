import LogicUnity.CrossRepo.JointPinsClosurePinShortPassage

/-!
# Excluding a later moving accumulation reached past a pin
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
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

/-- Above a pinned input we forbid only a moving start with
cofinally many predecessors reaching it. -/
def ClearPin (z d p : Ω) :=
  ∀ ⦃w k v⦄, DirectPin p w k → p < w → Reach p v → w < v → AnyMotion z d v → ¬ReachCofinal v v

def EarlierClear (z d j : Ω) := ∀ p < j, AnyMotion z d p → ClearPin z d p


theorem EarlierClear.order (N : EarlierClear (o) d p) (M : AnyMotion (o) d p)
    (T : DirectPin p w k) (g : p < w) (Y : DirectPin p v l) (h : p < v) :
    v ≤ w := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  apply le_of_not_gt
  intro b
  obtain ⟨a,A⟩ := exists_covBy_of_noMaxOrder w
  have L : v < l := Y.shape.right 0 1 (by decide) le_rfl
  have B := M.choose_spec.1
  let F : Finset Ω := {d,p,w,a,v}
  obtain ⟨f,P⟩ := Y.respond F (by
    intro x i
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl|rfl|rfl
    exacts [B.trans (h.trans L),h.trans L,b.trans L,(le_of_not_gt (A.2 b)).trans_lt L,L])
  have D : d ∈ F := by simp [F]
  have J : p ∈ F := by simp [F]
  have W : w ∈ F := by simp [F]
  have V : v ∈ F := by simp [F]
  have E : f v = p := P.pin 0 (by decide) V
  have R : Reach (f p) (f v) := P.keep _ _ _ Y.reach (fun _ _ => ⟨J,V⟩)
  rw [E] at R
  have X := (P.fix _ D B).symm.trans_lt (P.mono _ D _ J B)
  have H := (ChainActive.before hreg (Or.inr M) R X.le).resolve_left X.ne'
  have Z := N _ ((P.mono _ J _ V h).trans_eq E) H
  have Q : PosCopy l p F f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have T' := (T.pull (reach_refl _) g A).map Q J W (by simp [F])
  exact Z T' (P.mono _ J _ W g) R ((P.mono _ W _ V b).trans_eq E) M (Y.cofinal h)

theorem EarlierClear.single (N : EarlierClear (o) d p) (M : AnyMotion (o) d p) :
    SinglePin p :=
  fun {_ _ _ _} T g Y h => (N.order hreg M Y h T g).antisymm (N.order hreg M T g Y h)

theorem EarlierClear.singles (N : EarlierClear (o) d j) : EarlierSingle (o) d j :=
  fun _ b M => EarlierClear.single hreg (fun _ h => N _ (h.trans b)) M

structure EdgeEscape (z d p w k : Ω) : Prop where
  step : w ⋖ k
  active : AnyMotion z d w
  cap : ∀ r, Reach p r → w < r → AnyMotion z d r → ¬ReachCofinal r r
  site : w = p ∨ ReachParent p w ∧ DirectPin p w k

def EdgeRow (z d p t δ : Ω) :=
  ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → y n < δ → i < n →
    p ≤ y i → y i ≤ t → Reach p (y i) → Marked (Response n x y E E) (y n) d d →
      (Marked (Response n x y E E) (y n) p p ∧ ∀ m ≤ n, x m ≤ p → x m = y m) ∨
      EdgeEscape z d p (y i) (y n)

theorem RowGuard.edge_row (D : RowGuard d p t δ) (z : Ω) :
    EdgeRow z d p t δ :=
  fun {_ _ _ _} e V s g v R M => Or.inl (D e V s g v R M)

theorem EdgeRow.ordinary (D : EdgeRow (o) d p t δ)
    (N : ¬AnyMotion (o) d p) (g : d < p) : RowGuard d p t δ := by
  intro n x y i e V s b v R M
  apply (D e V s b v R M).resolve_right
  intro X
  exact N ((ChainActive.before hreg (Or.inr X.active) R g.le).resolve_left g.ne')

theorem EdgeRow.along (D : EdgeRow z' d p t δ) (g : p < j)
    (R : Reach p j) (Q : ReachCofinal j j) (M' : AnyMotion z' d j) (H : Reach j l) (B : l ≤ t) :
    RowGuard d p l δ := by
  intro n x y i e V s b v X M
  apply (D e V s b (v.trans B) X M).resolve_right
  intro Y
  have L := le_of_not_gt (fun b => Y.cap _ R b M' Q)
  obtain ⟨P,_⟩ := Y.site.resolve_left (g.trans_le L).ne'
  rcases L.eq_or_lt with t|t
  · obtain ⟨u,h,r,T⟩ := Q _ g
    exact P.gap _ h (r.trans_eq t) (t ▸ T)
  exact P.gap _ g t (H.lower L v)

def EarlierEdgeRows (z d j t δ : Ω) :=
  ∀ v < j, ¬Step v → ChainActive z d v → EdgeRow z d v t δ

theorem EarlierEdgeRows.unrestricted (E' : EarlierEdgeRows (o) d j t δ)
    (U : QuietObstruction q d t δ) (B : j ≤ t) (M : AnyMotion (o) d j)
    (Q : ReachCofinal j j) : GuardLimit d j t δ := by
  have h := M.choose_spec.1
  have L (a) (g : d ≤ a) (k : a < j) (R : Reach a j) (l) (T : Reach j l) :
      RowGuard d a l δ := by
    have X := ChainActive.before hreg (Or.inr M) R g
    have V := U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans h).le B) T)
    exact (E' a k (no_step_of_reach R k) X).along k R Q M T V
  refine ⟨h,B,Q,L,?_⟩
  obtain ⟨a,l,H,_⟩ := Q.shared U h B
  intro z b
  obtain ⟨u,g,k,R⟩ := Q _ (max_lt H.below b)
  have p := (le_max_left _ _).trans g.le
  have T := L _ (H.above.le.trans p) k R l (H.closed hreg Q)
  exact ⟨_,(le_max_right _ _).trans_lt g,k,R,T.extend_top (fun _ => H.sub p k.le)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierClear.single
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierClear.singles
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EdgeRow.along
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierEdgeRows.unrestricted
