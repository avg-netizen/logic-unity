import LogicUnity.CrossRepo.RankLinkedDiagonal

/-!
# Continuous iteration for the stronger tail interface

This is the ordinal calculation of OpusRankWidthMove with support
provided by a Kernel. The iterates are literally the same functions.
-/

namespace LogicUnity.CrossRepo.RankLinked
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}

open Order (IsNormal)

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RoadRankA TailOp
open OpusRankWidthMove (itr itr_zero itr_pos itr_large mvRows mvOp mvRows_len mv_lift op_eq mv_node)
variable {Φ : TailOp} {γ : O}

theorem itr_pow_normal (S : Works Φ) (J : Kernel T G) (α : O) (n : ℕ) :
    IsNormal ((itr Φ α)^[n] G) := by
  by_cases h : α = 0
  · subst h
    rw [itr_zero]
    exact (S.support J n).normal
  · cases n with
    | zero => exact J.normal
    | succ n =>
      rw [Function.iterate_succ_apply', itr_pos h]
      exact isNormal_derivFamily _

theorem itr_normal (S : Works Φ) (J : Kernel T G) (α : O) : IsNormal (itr Φ α G) :=
  itr_pow_normal S J α 1

theorem mem_itr (S : Works Φ) (J : Kernel T G) (A : α ≠ 0) :
    z ∈ Set.range (itr Φ α G) ↔ ∀ β < α, ∀ n : ℕ, (itr Φ β)^[n] G z = z := by
  rw [itr_pos A]
  let f := fun p : Set.Iio α × ℕ => (itr Φ p.1.1)^[p.2] G
  change z ∈ Set.range (derivFamily f) ↔ _
  rw [mem_range_derivFamily (f:=f) (fun p => itr_pow_normal S J p.1.1 p.2)]
  constructor
  · intro H β B n
    exact H (⟨⟨β,B⟩,n⟩ : Set.Iio α × ℕ)
  · intro H p
    exact H p.1.1 p.1.2 p.2

theorem itr_fixed (S : Works Φ) (J : Kernel T G) (L : β < α) (y : O) :
    itr Φ β G (itr Φ α G y) = itr Φ α G y :=
  (mem_itr S J (ne_of_gt (zero_le.trans_lt L))).mp ⟨y,rfl⟩ β L 1

theorem itr_base (S : Works Φ) (J : Kernel T G) (α y : O) :
    G (itr Φ α G y) = itr Φ α G y := by
  by_cases h : α = 0
  · subst h
    rw [itr_zero]
    exact S.fixes J y
  · exact (mem_itr S J h).mp ⟨y,rfl⟩ 0 (pos_iff_ne_zero.mpr h) 0

theorem itr_eps (S : Works Φ) (J : Kernel T G) (α : O) : EpsilonRange (itr Φ α G) := by
  intro y
  rw [← itr_base S J α y]
  exact J.eps _

theorem itr_succ (S : Works Φ) (J : Kernel T G) (β : O) :
    itr Φ (β+1) G = derivFamily (fun n : ℕ => (itr Φ β)^[n] G) := by
  have ne : β+1 ≠ 0 := ne_of_gt (zero_le.trans_lt (lt_add_one β))
  apply (StrictMono.range_inj (itr_normal S J _).strictMono
    (isNormal_derivFamily _).strictMono).mp
  ext z
  rw [mem_itr S J ne, mem_range_derivFamily (fun n => itr_pow_normal S J β n)]
  constructor
  · intro H n
    exact H β (lt_add_one _) n
  · intro H γ L n
    rcases (Order.lt_add_one_iff.mp L).lt_or_eq with E | E
    · exact (mem_itr S J (ne_of_gt (zero_le.trans_lt E))).mp ⟨z,H 1⟩ γ E n
    · subst γ
      exact H n

theorem itr_lim (S : Works Φ) (J : Kernel T G) {b : ℕ → O}
    (L : ∀ n, b n < α) (C : ∀ β < α, ∃ n, β < b n) :
    itr Φ α G = derivFamily (fun n => itr Φ (b n) G) := by
  have ne : α ≠ 0 := ne_of_gt (zero_le.trans_lt (L 0))
  apply (StrictMono.range_inj (itr_normal S J _).strictMono
    (isNormal_derivFamily _).strictMono).mp
  ext z
  rw [mem_itr S J ne, mem_range_derivFamily (fun n => itr_normal S J (b n))]
  constructor
  · intro H n
    exact H _ (L n) 1
  · intro H β B n
    obtain ⟨k,K⟩ := C β B
    exact (mem_itr S J (ne_of_gt (zero_le.trans_lt K))).mp ⟨z,H k⟩ β K n

theorem next_strict (S : Works Φ) (J : Kernel T G) (L : β < α) (z : O) :
    nextOf (itr Φ β G) z < nextOf (itr Φ α G) z :=
  next_lt (itr_normal S J β) (itr_eps S J β) (itr_normal S J α) (itr_fixed S J L) z

theorem next_mono (S : Works Φ) (J : Kernel T G) (L : β ≤ α) (z : O) :
    nextOf (itr Φ β G) z ≤ nextOf (itr Φ α G) z := by
  rcases L.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (next_strict S J h z).le

/-- First values are continuous in the index, along every sequence. -/
theorem next_sup (S : Works Φ) (J : Kernel T G) (b : ℕ → O) (z : O) :
    nextOf (itr Φ (⨆ n, b n) G) z = ⨆ n, nextOf (itr Φ (b n) G) z := by
  have up : (⨆ n, nextOf (itr Φ (b n) G) z) ≤ nextOf (itr Φ (⨆ n, b n) G) z :=
    Ordinal.iSup_le fun n => next_mono S J (Ordinal.le_iSup b n) z
  by_cases h : ∃ n, b n = ⨆ n, b n
  · obtain ⟨n,e⟩ := h
    refine le_antisymm ?_ up
    rw [← e]
    exact Ordinal.le_iSup (fun n => nextOf (itr Φ (b n) G) z) n
  push Not at h
  have L : ∀ n, b n < ⨆ n, b n := fun n => lt_of_le_of_ne (Ordinal.le_iSup b n) (h n)
  have C : ∀ β < ⨆ n, b n, ∃ n, β < b n := fun β l => Ordinal.lt_iSup_iff.mp l
  classical
  have A (i n : ℕ) : ∃ k, max (b i) (b n) < b k := C _ (max_lt (L i) (L n))
  choose next H using A
  let j : ℕ → ℕ := Nat.rec 0 (fun n i => next i n)
  have Inc : ∀ n, b (j n) < b (j (n+1)) := fun n => (le_max_left _ _).trans_lt (H (j n) n)
  have Bound : ∀ n, b n < b (j (n+1)) := fun n => (le_max_right _ _).trans_lt (H (j n) n)
  refine le_antisymm ?_ up
  rw [itr_lim S J (b := fun n => b (j n)) (fun n => L (j n))
      (fun β B => by
        obtain ⟨n,H⟩ := C β B
        exact ⟨n+1,H.trans (Bound n)⟩),
    family_next (fun n => itr_normal S J (b (j n))) (fun n y => itr_fixed S J (Inc n) y) z]
  exact Ordinal.iSup_le fun n => Ordinal.le_iSup (fun n => nextOf (itr Φ (b n) G) z) (j n)

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.itr_pow_normal
#print axioms LogicUnity.CrossRepo.RankLinked.itr_normal
#print axioms LogicUnity.CrossRepo.RankLinked.mem_itr
#print axioms LogicUnity.CrossRepo.RankLinked.itr_fixed
#print axioms LogicUnity.CrossRepo.RankLinked.itr_base
#print axioms LogicUnity.CrossRepo.RankLinked.itr_eps
#print axioms LogicUnity.CrossRepo.RankLinked.itr_succ
#print axioms LogicUnity.CrossRepo.RankLinked.itr_lim
#print axioms LogicUnity.CrossRepo.RankLinked.next_strict
#print axioms LogicUnity.CrossRepo.RankLinked.next_mono
#print axioms LogicUnity.CrossRepo.RankLinked.next_sup
