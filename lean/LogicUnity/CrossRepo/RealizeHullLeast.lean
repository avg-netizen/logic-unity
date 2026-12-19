import LogicUnity.CrossRepo.RealizeReplicaComparison
import LogicUnity.CrossRepo.RealizeQiLeast

/-!
# The least chart containing the old iterate and closed under application words

Even without composition, the marked points of the least chart are already
forced by a single evaluation on the first marked point, allowing the
identity there. The only slot assumption is a pointed embedding algebra on ℕ.
-/

namespace LogicUnity.CrossRepo.RealizeHull

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic LaverDoughertyJech

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
    {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
    (E : EmbeddingAlgebra.{0,w} ℕ) (j : E.A) {p : ℕ → ℕ}

local notation "s" => seed (M:=U)

include j in
theorem levels : Leveled := leveled_of_F (omega_forces E j)

def base := D.includeOld (strict E j)

theorem elementary : Elementary (base D E j) := D.chart_el _

theorem point (i : ℕ) : base D E j (s i) = D.into (s (gamma E j i)) := D.axis _ _

theorem origin : base D E j (s 0) = D.observe E j (s 0) := by
  rw [point,Representation.observe,D.axis]
  rfl

theorem orbit_index (i : ℕ) : gamma E j (sig (levels E j) (uL i)) = kappa E j i := by
  rw [←identifies,u_eval,crit_uWord]

theorem contains : Set.range (D.observe E j) ⊆ Set.range (base D E j) := by
  apply (D.inclusion (kappa_strictMono E j) (strict E j)).mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨_,orbit_index E j i⟩

theorem pure_mono (a : LTerm) : StrictMono (AppDyadicCritical.action (levels E j) a) := by
  intro n m lt
  apply (strict E j).lt_iff_lt.mp
  rw [←acts,←acts]
  exact E.act_strictMono _ (strict E j lt)

theorem restrict_term (a : LTerm) (x : IterUlt U) :
    D.onMap E (term E j a) (base D E j x) =
      base D E j (shift U _ (pure_mono E j a) x) :=
  D.actOld (strict E j) (E.act_strictMono _) _ (acts E j _ a) x

def Closed (V : Set Y) : Prop :=
  D.observe E j (s 0) ∈ V ∧ ∀ a, Set.MapsTo (D.onMap E (term E j a)) V V

theorem one_step (n : ℕ) :
    base D E j (s (n+1)) =
      D.onMap E (num E j (2^(n+1)-1)) (D.observe E j (s 0)) := by
  rw [point,Representation.observe,D.axis,Representation.onMap,D.along,gamma]
  have p : 1 < 2^(n+1) := Nat.one_lt_two_pow (by omega)
  have e : num E j (2^(n+1)) = E.app (num E j (2^(n+1)-1)) j :=
    (congrArg (num E j) (Nat.sub_add_cancel p.le)).symm.trans
      (RealizeAbstractTables.succ E j (by omega))
  rw [e,E.crit_app]
  rfl

theorem marked {V : Set Y} (c : Closed D E j V) (n : ℕ) : base D E j (s n) ∈ V := by
  cases n with
  | zero => rw [origin]; exact c.1
  | succ n => rw [one_step]; exact c.2 _ c.1

theorem closed : Closed D E j (Set.range (base D E j)) := by
  refine ⟨⟨_,origin D E j⟩,?_⟩
  rintro a _ ⟨x,rfl⟩
  exact ⟨_,(restrict_term D E j a x).symm⟩

def Chart (V : Set Y) : Prop := ∃ (q : ℕ → ℕ) (m : StrictMono q), V = Set.range (D.includeOld m)

theorem least : IsLeast {V | Chart D V ∧ Closed D E j V} (Set.range (base D E j)) := by
  refine ⟨⟨⟨_,strict E j,rfl⟩,closed D E j⟩,?_⟩
  rintro _ ⟨⟨q,m,rfl⟩,c⟩
  apply (D.inclusion (strict E j) m).mpr
  rintro _ ⟨i,rfl⟩
  apply (D.named m _).mp
  rw [←point]
  exact marked D E j c i

theorem factors {q : ℕ → ℕ} (m : StrictMono q) (c : Closed D E j (Set.range (D.includeOld m))) :
    ∃! F : IterUlt U → IterUlt U, Elementary F ∧ D.includeOld m ∘ F = base D E j :=
  (D.universal _ m).mp ((least D E j).2 ⟨⟨_,m,rfl⟩,c⟩)

end LogicUnity.CrossRepo.RealizeHull

#print axioms LogicUnity.CrossRepo.RealizeHull.elementary
#print axioms LogicUnity.CrossRepo.RealizeHull.contains
#print axioms LogicUnity.CrossRepo.RealizeHull.restrict_term
#print axioms LogicUnity.CrossRepo.RealizeHull.one_step
#print axioms LogicUnity.CrossRepo.RealizeHull.marked
#print axioms LogicUnity.CrossRepo.RealizeHull.least
#print axioms LogicUnity.CrossRepo.RealizeHull.factors
