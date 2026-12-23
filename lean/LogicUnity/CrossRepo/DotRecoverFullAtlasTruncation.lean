import LogicUnity.CrossRepo.DotRecoverFullAtlasSubstitution
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotRecoverFullAtlasTruncation
open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas DotRecoverFullAtlasSubstitution
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => gamma Alg z
local notation "O" => Set.Iio o

def up {m n : ℕ} (H : m≤n) (a : Letters m) : Letters n :=
  ⟨a.val,a.prop.trans_le (Nat.pow_le_pow_right (by decide) H)⟩

def testCode {m : ℕ} (a : Letters m) : Option Code :=
  some (.comp (RealizeQiComparison.pure (AppDyadicCritical.shiftWord (2^m-1)))
    (RealizeQiComparison.pure (AppDyadicCritical.shiftWord a.val)))

def testLabel (m n : ℕ) (a : Letters m) : Letters n :=
  letterOf n (testCode a)

/-- A smaller table's live flag is first equality of its
top numeral with its argument, recoverable from the higher
clipped signature. -/
def live {m n : ℕ} (H : m≤n) (s : Signature n) (a : Letters m) : Bool :=
  s.1 (up H a) && s.1 (testLabel m n a) &&
    !(s.2 (up H a) (testLabel m n a)) && !(s.2 (testLabel m n a) (up H a))

/-- Completely finite Boolean truncation. In particular no
numerical rank access or named point label is needed. -/
def truncate {m n : ℕ} (H : m≤n) (s : Signature n) : Signature m :=
  (live H s,fun a b=>live H s a && live H s b && s.2 (up H a) (up H b))

theorem up_output {m n : ℕ} (H : m≤n) (a : Letters m) (x : O) :
    output z n (up H a) x=output z m a x := rfl

theorem test_action {m : ℕ} (a : Letters m) (x : O) :
    (actualCore z).act (testCode a) x=(actualCore z).act (topCode m) (output z m a x) := by
  rw [←letter_action z]
  change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z (RealizeQiComparison.pure (AppDyadicCritical.shiftWord (2^m-1))))
    (RealizeQiSource.eval Cmp z (RealizeQiComparison.pure (AppDyadicCritical.shiftWord a.val)))) x=
    (Alg).act _ ((Alg).act _ x)
  rw [(Cmp).act_comp]

theorem live_iff {m n : ℕ} (H : m≤n) (x : O) (a : Letters m) :
    live H (sig z n x) a=true↔output z m a x<γ m := by
  classical
  unfold live sig
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,up_output z H]
  constructor
  · rintro ⟨⟨⟨A,B⟩,C⟩,D⟩
    have E : output z m a x=output z n (testLabel m n a) x :=
      le_antisymm (le_of_not_gt (fun L=>D ⟨L,B,A⟩))
        (le_of_not_gt (fun L=>C ⟨L,A,B⟩))
    have Q := match_core z n (testCode a) x (Or.inr B)
    change (actualCore z).act (testCode a) x=output z n (testLabel m n a) x at Q
    rw [test_action z a x,←E] at Q
    exact (top_fixed z m (output z m a x)).mp Q
  · intro L
    have A : output z m a x<γ n := L.trans_le ((RealizeAbstractTables.strict Alg z).monotone H)
    have E := (top_fixed z m (output z m a x)).mpr L
    have Q := match_core z n (testCode a) x (Or.inl (by rwa [test_action z a x,E]))
    change (actualCore z).act (testCode a) x=output z n (testLabel m n a) x at Q
    rw [test_action z a x,E] at Q
    rw [←Q]
    exact ⟨⟨⟨A,A⟩,fun P=>lt_irrefl _ P.1⟩,fun P=>lt_irrefl _ P.1⟩

/-- Pointwise truncation of an atlas signature is exact. -/
theorem sig_truncate {m n : ℕ} (H : m≤n) (x : O) :
    truncate H (sig z n x)=sig z m x := by
  classical
  apply Prod.ext
  · funext a
    apply Bool.eq_iff_iff.mpr
    change live H (sig z n x) a=true↔decide (output z m a x<γ m)=true
    rw [live_iff z H,decide_eq_true_eq]
  · funext a b
    apply Bool.eq_iff_iff.mpr
    unfold truncate sig
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    change ((live H (sig z n x) a=true ∧ live H (sig z n x) b=true) ∧
      (output z n (up H a) x<output z n (up H b) x ∧
        output z n (up H a) x<γ n ∧ output z n (up H b) x<γ n))↔_
    rw [live_iff z H,live_iff z H,up_output z H,up_output z H]
    constructor
    · rintro ⟨⟨A,B⟩,C,_,_⟩
      exact ⟨C,A,B⟩
    · rintro ⟨C,A,B⟩
      have N := (RealizeAbstractTables.strict Alg z).monotone H
      exact ⟨⟨A,B⟩,C,A.trans_le N,B.trans_le N⟩

/-- Surjective finite transition between the atlas levels. The
atlas is therefore a coherent inverse system of finite
realized type spaces. -/
theorem atlas_truncate {m n : ℕ} (H : m≤n) :
    Atlas z m=truncate H '' Atlas z n := by
  ext s
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨sig z n x,Set.mem_range_self _,sig_truncate z H x⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(sig_truncate z H x).symm⟩

/-- Align both substituted generators to one common atlas
level before comparing the two finite images. -/
theorem generated_common_level (v w : Code) :
    DotRecoverFullOrbitAgeIff.GraphAgeTransfer
      (actualCore (generated z v)).act (actualCore (generated z w)).act↔
    ∀ n,let k := max (levelShift z v n) (levelShift z w n)
      (project (projectLetter z v n) ∘ truncate (le_max_left _ _)) '' Atlas z k⊆
      (project (projectLetter z w n) ∘ truncate (le_max_right _ _)) '' Atlas z k := by
  rw [generated_iff]
  constructor <;> intro H n
  · simp only [Set.image_comp,←atlas_truncate z]
    exact H n
  · have Q := H n
    simp only [Set.image_comp,←atlas_truncate z] at Q
    exact Q

#print axioms sig_truncate
#print axioms atlas_truncate
#print axioms generated_common_level
end LogicUnity.CrossRepo.DotRecoverFullAtlasTruncation
