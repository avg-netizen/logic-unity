import LogicUnity.CrossRepo.RankWidthExtract

/-!
# The normalized prefix of a copied interval spends no extra rank

Project the actual schedule, then use uniqueness of stable completion.
This avoids making any assumption about the unused copied rows.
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

theorem AtRank.lower (q : AtRank P a) (e : Q <+: P) (l : 2 ≤ Q.length) :
    ∃ b, AtRank Q b ∧ b≤a := by
  obtain ⟨U,rfl⟩ := e
  exact q.prefix l

theorem AtRank.project (q : AtRank P a) (tag : Raw.case P=.M)
    (cp : copied P=some W) (l : U <+: W) (b : base <+: U)
    (path : Normalizes U V) (s : Stable V) :
    ∃ x, AtRank V x ∧ x≤a := by
  have c := copied_valid q.valid cp
  have v := c.prefix b l
  have m : M P=some (canonical W) := by rw [M,cp];rfl
  have g := (rank_move tag m).mp q.rank
  have r := q.child (m:=0) (by simp [rawStep,tag,m]) g
  obtain ⟨X,h,t,_⟩ := project_normalization v l (canonical_path W)
  have e := unique_complete v path h s (stable_prefix r.valid r.stable t)
  rw [←e] at t
  exact r.lower t (completes_valid path v).base_len

theorem AtRank.head (q : AtRank (P++[t]) a)
    (len : 2≤P.length) (pos : 0 < cutLo t)
    (ok : ∀ x, t.1.headD 0 ≤ x → x < cutLo t → x ∈ t.1)
    (l : A <+: spanRows (P++[t]) t) (f : optMap (remap t) A = some B)
    (tag : Raw.kind (P++[t])=.M) (path : Normalizes (P++B) V) (s : Stable V) :
    ∃ x, AtRank V x ∧ x≤a := by
  obtain ⟨W,c,g⟩ := copied_head len q.valid pos ok l f
  have j : Raw.case (P++[t])=.M := by
    rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton];omega),
      c,if_neg (by simp),tag]
  have z := q.valid.dropLast (by simp only [List.length_append,List.length_singleton];omega)
  rw [List.dropLast_concat] at z
  exact q.project j c g (z.starts.trans (List.prefix_append ..)) path s

theorem span_head (l : A <+: P.drop (cutLo t-1)) (e : A.length ≤ cutHi t - cutLo t) :
    A <+: spanRows P t := by
  have k := l.take (cutHi t-cutLo t)
  rwa [List.take_of_length_le e] at k

theorem normalize_last (h : suitable t.1=true) (u : fullcomp (P++[t]) (P.length+1)=Q) :
    Normalizes (P++[t]) Q := by
  rw [←u]
  exact Relation.ReflTransGen.single (CompleteStep.atRow P.length (by simp) (by simpa using h))

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.AtRank.lower
#print axioms LogicUnity.CrossRepo.RankWidth.AtRank.project
#print axioms LogicUnity.CrossRepo.RankWidth.AtRank.head
#print axioms LogicUnity.CrossRepo.RankWidth.span_head
#print axioms LogicUnity.CrossRepo.RankWidth.normalize_last
