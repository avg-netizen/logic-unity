import LogicUnity.CrossRepo.RoadCrossRootEpsilonLetters

/-!
# All powers below epsilon indexed by omega to the omega

A single raw opening at the fixed prefix gives arbitrary finite repetitions.
Use the epsilon index compiler on all strict lower terms and pass through the
resulting successor intervals by ordinal induction.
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

theorem finitePowerBlocks_place (k : ℕ) : InPlace factorRows (finitePowerBlocks k) := by
  have u : InPlace (ready atomRows) (finitePowerBlocks k) := by
    refine inplace_stub atom_block (by decide) ?_
    exact fourth_copy atom_block (by decide) k
  exact .pre ⟨[BOGainLimit.rooted 6,([5,6,7,8],1),nodeRow 6 8],rfl⟩ u

theorem epsilon_index (l : x<(ω:O)^ω) :
    ∃ ds, Fits factorRows ds x ∧ NonemptyDigits ds ∧
      InPlace factorRows (Product.advance (epsilonBody ds)) := by
  obtain ⟨a,t,k⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨i,rfl⟩ := lt_omega0.mp t
  obtain ⟨ds,d,h⟩ := digits_positive (finitePowerBlocks_rank i) k
  exact ⟨_,d.liftTo (finitePowerBlocks_place i),h,
    (fixedPair_covers i).trans (epsilonBody_block d (finitePowerBlocks_rank i)).2⟩

def EpsilonRun (T : ℕ → Pat) (A : Alphabet) (E : Pat) (a : O) :=
  ∀ ⦃x⦄, x<a → ∃ U, Explained T A U (ε_ x) ∧ fronted U ∧ InPlace E (Product.advance U)

theorem standard_run (g : Jumps T F) : EpsilonRun T (standardLetters g) factorRows ((ω:O)^ω) := by
  intro x l
  obtain ⟨ds,d,p,w⟩ := epsilon_index l
  exact ⟨_,epsilon_explained g d p w,epsilonBody_front _,w⟩

theorem EpsilonRun.range (r : EpsilonRun T catalog E a) (g : Jumps T F)
    (u : Formula T catalog [] 0) (h : Block E b) (d : InPlace (ceilingRows T n) E)
    (p : PowerRange T catalog E ε₀) :
    PowerRange T catalog E (ε_ a) := by
  induction a using Ordinal.limitRecOn with
  | zero => exact p
  | add_one a ih =>
    have v := ih (fun _ l=>r (l.trans (lt_add_one a)))
    obtain ⟨U,m,f,k⟩ := r (lt_add_one a)
    have t : Block U (ε_ a) := by simpa only [omega0_opow_epsilon] using m.block
    have q : InPlace E U := k.trans (.pre (by
      unfold Product.advance closeAt
      rw [List.append_assoc]
      exact List.prefix_append ..) (.refl _))
    have z : PowerRange T catalog U (ε_ a) := by
      intro y l
      obtain ⟨Y,i,j⟩ := v l
      exact ⟨_,i,initial_below h t i.block q j
        (((isNormal_opow one_lt_omega0).strictMono l).trans_eq (eps_range a))⟩
    exact (z.step g m f u (d.trans k)).widen k
  | limit a w ih =>
    intro x l
    obtain ⟨y,k,t⟩ := (base_step.normal.lt_iff_exists_lt w).mp l
    exact ih y k (fun _ e=>r (e.trans k)) t

noncomputable def powerLimit : O := ε_ ((ω:O)^ω)

theorem standard_range (g : Jumps T F) : PowerRange T (standardLetters g) factorRows powerLimit :=
  (standard_run g).range g (unit_formula g) factor_block (n:=0)
    (.pre (List.prefix_append ..) (.refl _)) (first_range g)

theorem standard_power (g : Jumps T F) (k : x<powerLimit) :
    LocatedPower T (standardLetters g) x := by
  obtain ⟨_,p,q⟩ := standard_range g k
  exact p.locate g (n:=0) (.pre (List.prefix_append ..) q)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.finitePowerBlocks_place
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.epsilon_index
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.standard_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.EpsilonRun.range
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.standard_range
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.standard_power
