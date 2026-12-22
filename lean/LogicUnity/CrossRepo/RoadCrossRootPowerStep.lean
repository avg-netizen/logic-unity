import LogicUnity.CrossRepo.RoadCrossRootPowerCuts

/-!
# The successor epsilon interval

A label for one epsilon block, and labels throughout its lower cuts,
suffice to label every exponent up to the next epsilon number.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {r₁ r₂ : Result} {r₃ : Letters}
open RawFrozenSuffixCopy RawIsolatedProduct
variable {ds₁ ds₂ ds₃ : Digits} {ij kl mn : ℕ × ℕ}
open OmegaLinedSeeds
variable {Q : Pat} {h₁ h₂ : Trial (ℕ×ℕ)} {ys₁ : List ℕ}
variable {K₁ K₂ : ℕ×ℕ} {j₀ j₁ j₂ j₃ : ℕ×ℕ}
variable {s₁ s₂ s₃ s₄ : Trial Label} {catalog : Alphabet} {flag : Bool}

def PowerRange (T : ℕ → Pat) (A : Alphabet) (B : Pat) (b : O) : Prop :=
  ∀ ⦃x⦄, x<b → ∃ X, Explained T A X x ∧ InPlace B (initial X)

theorem PowerRange.widen (v : PowerRange T catalog B b) (h : InPlace E B) :
    PowerRange T catalog E b := by
  intro x l
  obtain ⟨X,p,d⟩ := v l
  exact ⟨X,p,h.trans d⟩

theorem PowerRange.lower (v : PowerRange T catalog B b) (h : Block B b)
    (u : Block U z) (p : InPlace B U) (e : (ω:O)^z=z) (l : z≤b) :
    PowerRange T catalog U z := by
  intro x k
  obtain ⟨X,q,d⟩ := v (k.trans_le l)
  exact ⟨X,q,initial_below h u q.block p d
    (((isNormal_opow one_lt_omega0).strictMono k).trans_eq e)⟩

theorem PowerRange.toLibrary (v : PowerRange T catalog U x)
    (p : Explained T catalog U x) : Library T catalog U x := by
  refine ⟨p.formula,?_⟩
  intro y l
  obtain ⟨X,q,d⟩ := v l
  exact ⟨X,q.formula,d⟩

def diagonalRun (U : Pat) := Product.sequence U [stub (slot U)]

theorem diagonalRun_step (l : 0<U.length) (n : ℕ) :
    diagonalRun U (n+1)=ready (diagonalRun U n) := by
  unfold diagonalRun ready
  rw [sequence_step,sequence_slot]
  simp only [BOPath.Above.liftAt,List.map_singleton,copy_stub (slot_gt l)]

theorem Library.iter (v : Library T catalog U x) (l : 0<U.length)
    (q : Formula T catalog [] 0) (n : ℕ) :
    ∃ y, Library T catalog (diagonalRun U n) y := by
  induction n with
  | zero => rw [diagonalRun,sequence_zero];exact ⟨_,v⟩
  | succ n ih =>
    obtain ⟨_,h⟩ := ih
    rw [diagonalRun_step l]
    exact ⟨_,h.diag (by simp only [diagonalRun,Product.sequence,List.length_append];omega) q⟩

theorem Library.interval (v : Library T catalog U x) (l : 0<U.length)
    (q : Formula T catalog [] 0) (h : Block U (ε_ a)) (k : y<ε_ (a+1)) :
    ∃ X, Formula T catalog X y ∧ InPlace (Product.advance U) (initial X) := by
  have d : (ω:O)^y<ε_ (a+1) := ((isNormal_opow one_lt_omega0).strictMono k).trans_eq (eps_range (a+1))
  rw [←end_epsilon,←diagonal_end (omega0_lt_epsilon _).le] at d
  obtain ⟨n,t⟩ := Ordinal.lt_iSup_iff.mp d
  obtain ⟨b,u⟩ := v.iter l q n
  rw [hasRankRaw_unique (stubs h l n).rank u.block.rank] at t
  obtain ⟨X,r,w⟩ := u.cuts ((isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp t)
  exact ⟨_,r,inplace_close (h.diagonal_rank l) (by simp) l n
    (.pre (sequence_mono ((Nat.le_succ n).trans (Nat.lt_two_pow_self (n:=n+1)).le)) w)⟩

theorem fixed_before_next (l : x<ε_ (a+1)) (e : (ω:O)^x=x) : x≤ε_ a := by
  obtain ⟨b,p⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr e
  have r : ε_ b=x := (epsilon_eq_deriv _).trans p
  exact r.symm.trans_le (base_step.normal.monotone (Order.lt_succ_iff.mp
    (base_step.normal.strictMono.lt_iff_lt.mp (r.trans_lt l))))

theorem PowerRange.step (v : PowerRange T catalog U (ε_ a)) (g : Jumps T F)
    (p : Explained T catalog U (ε_ a)) (f : fronted U) (q : Formula T catalog [] 0)
    (d : InPlace (ceilingRows T n) (Product.advance U)) :
    PowerRange T catalog (Product.advance U) (ε_ (a+1)) := by
  have h := p.block
  rw [eps_range] at h
  have l : 0<U.length := List.IsPrefix.length_le f
  have r : InPlace (Product.advance U) (initial U) :=
    .pre (List.prefix_append ..) (ready_initial h f)
  have small : ∀ x≤ε_ a, LocatedPower T catalog x := by
    intro x k
    rcases k.eq_or_lt with rfl|k
    · exact p.locate g (d.trans r)
    obtain ⟨X,b,e⟩ := v k
    exact b.locate g (d.trans (r.forget.trans e))
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro k
    obtain ⟨X,b,e⟩ := (v.toLibrary p).interval l q h k
    refine ⟨_,b.result g (supplied_at ?_ (fun m=>small _ (fixed_before_next k m))),e⟩
    intro z t
    obtain ⟨Z,c,w⟩ := ih z t (t.trans k)
    exact c.locate g (d.trans w)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.PowerRange.widen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.PowerRange.lower
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.PowerRange.toLibrary
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.diagonalRun_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Library.iter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Library.interval
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fixed_before_next
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.PowerRange.step
