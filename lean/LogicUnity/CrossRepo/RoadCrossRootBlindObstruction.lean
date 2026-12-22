import LogicUnity.CrossRepo.RoadCrossRootBlindLimit

/-!
# No finite-query supremum operation on arbitrary increasing streams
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

abbrev Stream := ℕ → Address

def Tracks (s : Stream) (a : ℕ → O) := ∀ j, FirstName epsStep (s j) (a j)

def PrefixDetermined (f : Stream → Address) (s : Stream) :=
  ∃ k, ∀ t : Stream, (∀ j<k, s j=t j) → f s=f t

def ReadsSup (f : Stream → Address) : Prop :=
  ∀ (s : Stream) (a : ℕ → O), StrictMono a → (⨆ j, a j)<ε₀ →
    Tracks s a → denotes epsStep (f s) (⨆ j, a j)

theorem finite_stream : ∃ s, Tracks s (fun j=>(j:O)) := by
  have h (j : ℕ) := first_small ((natCast_lt_omega0 j).trans (omega0_lt_epsilon 0))
  exact Classical.axiomOfChoice h

theorem jumped_stream (k : ℕ) : ∃ t, Tracks t (tailJump k) := by
  have h (j : ℕ) := first_small ((Ordinal.le_iSup (tailJump k) j).trans_lt
    ((tailJump_sup k).trans_lt omega_double_small))
  exact Classical.axiomOfChoice h

theorem sup_discontinuous {f : Stream → Address} (h : ReadsSup f)
    {s : Stream} (u : Tracks s (fun j=>(j:O))) : ¬PrefixDetermined f s := by
  rintro ⟨k,r⟩
  obtain ⟨t,v⟩ := jumped_stream k
  have d : f s=f t := by
    apply r t
    intro j l
    have w := v j
    rw [tailJump,if_pos l] at w
    exact (u j).unique w
  have p := h s _ (by intro i j l;exact_mod_cast l)
    (small_sup.trans_lt (omega0_lt_epsilon 0)) u
  have q := h t _ (tailJump_strict k) ((tailJump_sup k).trans_lt omega_double_small) v
  rw [d,small_sup] at p
  rw [tailJump_sup] at q
  have z : (ω:O)+0<ω+ω := (add_lt_add_iff_left _).mpr omega0_pos
  rw [add_zero] at z
  exact z.ne (qi_same p q)

theorem no_blind_limit : ¬∃ f : Stream → Address, ReadsSup f ∧ ∀ s, PrefixDetermined f s := by
  rintro ⟨f,h,r⟩
  obtain ⟨s,u⟩ := finite_stream
  exact sup_discontinuous h u (r s)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.finite_stream
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jumped_stream
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.sup_discontinuous
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.no_blind_limit
