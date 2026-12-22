import LogicUnity.CrossRepo.PointerCoverMixed

/-!
# A single decidable structural covering with independent local changes of base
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

namespace Mixed

variable {P Q R : Mixed}

def ok : Mixed → Bool
  | .seed => true
  | .raise t => ok t
  | .move p q d kids w =>
    let t := lower d w
    ok p && ok q && decide (∀ i, ok (kids i) = true) &&
      decide (∀ i : Fin t.length, t[i.val] = 0 ∨ 3 ≤ t[i.val] ∧ t[i.val] < i.val+3)

theorem ok_iff (p : Mixed) : p.ok = true ↔ p.legal := by
  induction p with
  | seed => simp [ok,legal]
  | raise _ h => exact h
  | move p q d kids w a b c =>
    simp only [ok,legal,Bool.and_eq_true,decide_eq_true_eq,a,b,c,Allowed,and_assoc]
    simp only [Fin.forall_iff]

def Cover (p q : Mixed) := Four.Emb p.shape q.shape
def test (p q : Mixed) := Four.check p.shape q.shape
theorem test_iff : test P Q = true ↔ Cover P Q := Four.check_iff
instance : DecidableRel Cover := fun _ _ => decidable_of_iff _ test_iff

theorem Cover.refl (p : Mixed) : Cover p p := Four.Emb.refl _
theorem Cover.trans (h : Cover P Q) (k : Cover Q R) : Cover P R := Four.Emb.trans h k
theorem wqo : WellQuasiOrdered Cover := fun g => Four.wqo (fun i => (g i).shape)

theorem Cover.mono (h : Cover P Q) (j : Jumps T F) :
    P.rank F ≤ Q.rank F := Four.Emb.mono h j

theorem Cover.raw (h : Cover P Q) (j : Jumps T F) (p : P.legal) (q : Q.legal)
    (u : HasRankRaw (P.tape T) α) (v : HasRankRaw (Q.tape T) β) : α ≤ β := by
  rw [hasRankRaw_unique u (literal j P p).2,hasRankRaw_unique v (literal j Q q).2]
  exact h.mono j

theorem Cover.different {S : ℕ → Pat} {G : K → K} (h : Cover P Q)
    (j : Jumps T F) (k : Jumps S G) (l : F ≤ G) (p : P.legal) (q : Q.legal)
    (u : HasRankRaw (P.tape T) α) (v : HasRankRaw (Q.tape S) β) : α ≤ β := by
  rw [hasRankRaw_unique u (literal j P p).2,hasRankRaw_unique v (literal k Q q).2]
  exact (h.mono j).trans (Four.base j k l _)

/-- One pair works for all parameters. There is no rank oracle in the test. -/
theorem uniform (f : ℕ → Mixed) (p : ∀ i, (f i).legal) :
    ∃ i j, i < j ∧ test (f i) (f j) = true ∧
      ∀ (T : ℕ → Pat) (F : K → K), Jumps T F → ∀ a b : K,
        HasRankRaw ((f i).tape T) a → HasRankRaw ((f j).tape T) b → a ≤ b := by
  obtain ⟨i,j,l,c⟩ := wqo f
  exact ⟨i,j,l,test_iff.mpr c,fun _ _ k _ _ => c.raw k (p _) (p _)⟩

end Mixed

#print axioms Mixed.ok_iff
#print axioms Mixed.test_iff
#print axioms Mixed.wqo
#print axioms Mixed.Cover.raw
#print axioms Mixed.Cover.different
#print axioms Mixed.uniform

end
end LogicUnity.CrossRepo.PointerCover.Stack
