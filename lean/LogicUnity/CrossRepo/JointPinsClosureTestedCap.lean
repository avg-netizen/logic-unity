import LogicUnity.CrossRepo.JointPinsClosureLayerEndMaximum

/-!
# A restart criterion using lower tests

Test every point up to a cut using positive copies which
need only send the starting parameter at least to itself.
A bound on the inputs moving to the start then forces those
tested positions to stay fixed in all higher rows.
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


variable {F : Finset Ω} {f : Ω → Ω} {r u : Ω} {i : ℕ}

def RaisedTest (d r b : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z ≤ b) ∧
    ∀ G, A ⊆ G → ∀ a c f, PosCopy a c G f → d ≤ f d → r ≤ f r

theorem RaisedTest.raise (D : RaisedTest d r b) (l : b ≤ a) : RaisedTest d r a := by
  obtain ⟨F,M,H⟩ := D
  exact ⟨F,fun _ m => (M _ m).trans l,H⟩

theorem RaisedTest.self (d : Ω) : RaisedTest d d d :=
  ⟨∅,by simp,fun _ _ _ _ _ _ h => h⟩

theorem RaisedTest.next (D : RaisedTest d r b) (w : r ⋖ b) : RaisedTest d b b := by
  classical
  obtain ⟨A,m,K⟩ := D
  refine ⟨insert r (insert b A),?_,?_⟩
  · intro x u
    simp only [Finset.mem_insert] at u
    rcases u with rfl|rfl|u
    exacts [w.le,le_rfl,m _ u]
  intro F u a c f H k
  have J := K F (fun _ m => u (by simp [m])) _ _ _ H k
  exact le_of_not_gt (w.2 (J.trans_lt (H.mono _ (u (by simp)) _ (u (by simp)) w.lt)))

theorem FiniteLayer.test (K : FiniteLayer d r) : RaisedTest d r r := by
  obtain ⟨m,U⟩ := K
  induction m generalizing r with
  | zero =>
    obtain rfl := JointPinsFiniteGapRigidity.iterSucc_zero.mp U
    exact RaisedTest.self _
  | succ m ih =>
    obtain ⟨z,h,w⟩ := U
    exact ((ih h).raise w.le).next w

theorem RaisedTest.lower (U : RaisedTest d a b) : LowerTest d a b := by
  obtain ⟨A,M,J⟩ := U
  exact ⟨A,M,fun _ m _ _ _ H h => J _ m _ _ _ H h.ge⟩

structure TestedCap (q d b t : Ω) : Prop where
  base : Region q t S
  limit : RegionLimit q d t S
  low : d < b
  high : b < t
  tests : ∀ r, d ≤ r → r ≤ b → RaisedTest d r b
  cap : ∀ a r, Motion (o) a d r → r ≤ t → r < b

theorem TestedCap.top (L : TestedCap hreg q d b t) : IsGreatest {z | Reach d z} t := by
  have k := L.low.trans L.high
  exact ⟨(L.limit.reach hreg k.le).2,fun _ m => L.base.top.2
    (JointPinsCoreHardWalls.reach_trans (Reach.lower L.base.top.1 L.limit.1.le k.le) m)⟩

theorem TestedCap.rigid (L : TestedCap hreg q d b t) : InputRigid (o) d :=
  L.limit.rigid hreg (L.low.trans L.high) L.base.bound

theorem TestedCap.level (L : TestedCap hreg q d b t) : PrefixLevel d b :=
  (L.tests _ L.low.le le_rfl).lower.to_level L.low.le

theorem TestedCap.pass (L : TestedCap hreg q d b t)
    (e : E n x y) (j : i < n) (g : d ≤ y i) (u : y i ≤ t) : d ≤ x i := by
  rcases (e.shape.le _ j.le).eq_or_lt with h|h
  · exact g.trans_eq h.symm
  exact incoming_floor hreg (L.rigid hreg) (Reach.lower (L.top hreg).1 g u)
    (descend hreg e (JointPinsCoreHardWalls.reach_refl _) j (e.shape.right _ _ j le_rfl) h)

theorem TestedCap.mark (L : TestedCap hreg q d b t) (e : E n x y)
    (s : b < y n) (j : i < n) (g : d ≤ y i) (u : y i ≤ t) :
    Marked (Response n x y E E) (y n) d d := by
  have z := L.pass hreg e j g u
  have N := row_system hreg e j ((botElem_le hreg _).trans_lt L.limit.1)
    (Reach.lower (L.top hreg).1 z ((e.shape.le _ j.le).trans u))
  exact (N.dichotomy hreg (L.rigid hreg)).resolve_right fun H =>
    H.1.2 (L.cap _ _ H.2 u) s

theorem TestedCap.mark_at (L : TestedCap hreg q d b t) (e : E n x y)
    (s : b < y n) (j : i < n) (g : d ≤ y i) (u : y i ≤ t)
    (l : d ≤ r) (v : r ≤ b) :
    Marked (Response n x y E E) (y n) r r := by
  classical
  obtain ⟨A,W,K⟩ := L.mark hreg e s j g u
  obtain ⟨B,Y,T⟩ := L.tests _ l v
  refine ⟨A ∪ B,fun _ m => (Finset.mem_union.mp m).elim (W _) (fun h => (Y _ h).trans_lt s),?_⟩
  intro F f H M
  exact T _ (fun _ m => M (Finset.mem_union_right _ m)) _ (x 0) _
    ⟨H.mono,H.fix,H.bound,H.keep⟩ (K _ _ H (fun _ m => M (Finset.mem_union_left _ m)))

theorem TestedCap.hold (L : TestedCap hreg q d b t) (e : E n x y)
    (k : y n < S) (s : b < y n)
    (j : i < n) (g : d ≤ x i) (v : x i ≤ b) : x i = y i := by
  have u := L.base.proper _ _ _ e k _ j (L.limit.1.le.trans g) (v.trans L.high.le)
  exact marked_finite e (L.mark_at hreg e s j (g.trans (e.shape.le _ j.le)) u g v)
    j.le (FiniteLayer.base _)

theorem TestedCap.floor (L : TestedCap hreg q d b t)
    (e : E n x y) (s : b < y n) (j : i < n) (g : d ≤ y i) (u : y i ≤ t) :
    b < x n := by
  classical
  obtain ⟨A,M,K⟩ := L.mark_at hreg e s j g u L.low.le le_rfl
  obtain ⟨f,H⟩ := e.respond (insert b A) (fun _ m =>
    (Finset.mem_insert.mp m).elim (fun z => z.trans_lt s) (M _))
  exact (K _ _ H (Finset.subset_insert _ _)).trans_lt (H.bound _ (Finset.mem_insert_self _ _))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedCap.hold
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedCap.floor
