import LogicUnity.CrossRepo.PointerCoverRecursive

/-!
# A single decidable structural covering through arbitrary moving levels
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {h : Stock d D r}
universe u
variable {A : Type u} {R : A → A → Prop} {f : A → K} {b : A → Pat}
variable {η : ℕ → A}
open BOPath.Above.Product
variable {U V : Pat} {F : K → K} {T : ℕ → Pat}
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef sec_fix range_sec_mono le_diag)
variable {x y z' l m n' : K}

namespace Diagram

variable {P Q R : Diagram}

def ok : Diagram → Bool
  | .seed => true
  | .move p q d kids w =>
    let t := lower d w
    ok p && ok q && decide (∀ i, ok (kids i) = true) &&
      decide (∀ i : Fin t.length, t[i.val] = 0 ∨ 3 ≤ t[i.val] ∧ t[i.val] < i.val+3)

theorem ok_iff (p : Diagram) : p.ok = true ↔ p.legal := by
  induction p with
  | seed => simp [ok,legal]
  | move p q d kids w a b c =>
    simp only [ok,legal,Bool.and_eq_true,decide_eq_true_eq,a,b,c,Allowed,and_assoc]
    simp only [Fin.forall_iff]

def Cover (p q : Diagram) := Tri.Emb p.shape q.shape
def test (p q : Diagram) := Tri.check p.shape q.shape
theorem test_iff : test P Q = true ↔ Cover P Q := Tri.check_iff
instance : DecidableRel Cover := fun _ _ => decidable_of_iff _ test_iff

theorem Cover.refl (p : Diagram) : Cover p p := Tri.Emb.refl _
theorem Cover.trans (h : Cover P Q) (k : Cover Q R) : Cover P R := Tri.Emb.trans h k
theorem wqo : WellQuasiOrdered Cover := fun g => Tri.wqo (fun i => (g i).shape)

theorem Cover.mono (h : Cover P Q) (v : Order.IsNormal F) (e : EpsilonRange F) :
    P.rank F ≤ Q.rank F := Tri.Emb.mono h v e

theorem Cover.raw (h : Cover P Q) (j : Jumps T F) (p : P.legal) (q : Q.legal)
    (u : HasRankRaw (P.tape T) α) (v : HasRankRaw (Q.tape T) β) : α ≤ β := by
  rw [hasRankRaw_unique u (literal j P p).2,hasRankRaw_unique v (literal j Q q).2]
  exact h.mono j.normal j.eps

/-- One pair works for all parameters. There is no rank oracle in the test. -/
theorem uniform (f : ℕ → Diagram) (p : ∀ i, (f i).legal) :
    ∃ i j, i < j ∧ test (f i) (f j) = true ∧
      ∀ (T : ℕ → Pat) (F : K → K), Jumps T F → ∀ a b : K,
        HasRankRaw ((f i).tape T) a → HasRankRaw ((f j).tape T) b → a ≤ b := by
  obtain ⟨i,j,l,c⟩ := wqo f
  exact ⟨i,j,l,test_iff.mpr c,fun _ _ k _ _ => c.raw k (p _) (p _)⟩

end Diagram

#print axioms Diagram.ok_iff
#print axioms Diagram.test_iff
#print axioms Diagram.wqo
#print axioms Diagram.Cover.raw
#print axioms Diagram.uniform

end
end LogicUnity.CrossRepo.PointerCover.Stack
