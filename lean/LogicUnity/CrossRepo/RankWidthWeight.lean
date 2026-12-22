import LogicUnity.CrossRepo.RankWidthRead

/-!
# A uniform lower bound on the rank contributed by a repeated block

The bound is tested at every displacement above a stable prefix.
Consequently each copy of the block can supply the same increment.
-/

namespace LogicUnity.CrossRepo.RankWidth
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
open RankLinked

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RawStablePrefixAccess
variable {f : ℕ → O}
open RawCompletionPrefix RawPersistentPrefix
open RawNormalizationReduction RawCompletionConfluence RawStableSweep
variable {A B C : Pat}
variable {w : O}

structure Weight (Q D : Pat) (w : O) : Prop where
  mark : Mark Q D
  pays : ∀ ⦃R d a y⦄, slot R=slot Q+d → AtRank (stem++R) a →
    AtRank (stem++(R++liftAt (slot Q) d D)) y → a+w≤y

theorem Weight.here (h : Weight Q D w) (p : AtRank (stem++Q) a)
    (q : AtRank (stem++(Q++D)) y) : a+w≤y := by
  apply h.pays (d:=0) rfl p
  rwa [Above.lift_id]

theorem twice_shift (m n p : ℕ) (D : Pat) :
    liftAt (p+m) n (liftAt p m D) = liftAt p (m+n) D := by
  simp only [liftAt,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,sh]
  split_ifs <;> omega

theorem Weight.lift (h : Weight Q D w) (V : Pat) (k : ℕ) :
    Weight (series Q D V k) (liftAt (slot Q) (shiftLen Q D V k) D) w := by
  refine ⟨h.mark.lift V k,?_⟩
  intro R d a y i p q
  rw [series_slot,twice_shift] at q
  rw [series_slot,Nat.add_assoc] at i
  exact h.pays i p q

def Multiplies (V : Pat) (b : O) :=
  ∀ ⦃Q D w a y⦄, Weight Q D w → AtRank (stem++Q) a →
    AtRank (raise Q D V) y → a+w*b≤y

theorem Multiplies.replicas (u : Multiplies V b) (h : Weight Q D w)
    (p : AtRank (stem++Q) a) (k : ℕ) (q : AtRank (stem++series Q D V k) y) :
    a+w*b*(k:O) ≤ y := by
  induction k generalizing y with
  | zero =>
    simp only [series,RawTransientClosure.copies,List.append_nil] at q
    rw [Nat.cast_zero,mul_zero,add_zero,hasRankRaw_unique p.rank q.rank]
  | succ k ih =>
    rw [repeat_step h.mark] at q
    have z := q
    unfold raise Product.lay at z
    obtain ⟨r,c,_⟩ := z.prefix (by simp;omega)
    rw [←List.append_assoc] at c
    obtain ⟨x,t,_⟩ := c.prefix (by simp;omega)
    rw [Nat.cast_succ,mul_add_one,←add_assoc]
    exact (add_le_add (ih t) le_rfl).trans (u (h.lift V k) t q)

theorem Multiplies.first_link (u : Multiplies V b) :
    Multiplies (V++[nodeRow 3 (slot V)]) (b*ω) := by
  intro Q D w a y h p q
  have tag := (node_tags (pivot:=slot Q-3) (U:=Q++D) (D:=V)
    (p:=3) (i:=slot V) le_rfl (by rw [slot_eq];omega)).2
  obtain ⟨f,g,rfl,e,t⟩ := rank_lim tag q.rank
  have child (m : ℕ) : AtRank (stem++series Q D V (2^(m+1))) (f m) := by
    have v : rawStep (raise Q D (V++[nodeRow 3 (slot V)])) m=some (g m) := by
      simp only [raise,rawStep,tag]
      exact e m
    have eq := Option.some.inj (v.symm.trans (first_step h.mark q.valid m))
    rw [←eq]
    exact q.child v (t m)
  rw [←mul_assoc,←iSup_mul_natCast,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro m
  have l : m ≤ 2^(m+1) := by have := Nat.lt_two_pow_self (n:=m+1);omega
  exact (add_le_add le_rfl (mul_le_mul_right (by exact_mod_cast l) (w*b))).trans
    ((u.replicas h p _ (child m)).trans (Ordinal.le_iSup f m))

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.Weight.here
#print axioms LogicUnity.CrossRepo.RankWidth.twice_shift
#print axioms LogicUnity.CrossRepo.RankWidth.Weight.lift
#print axioms LogicUnity.CrossRepo.RankWidth.Multiplies.replicas
#print axioms LogicUnity.CrossRepo.RankWidth.Multiplies.first_link
