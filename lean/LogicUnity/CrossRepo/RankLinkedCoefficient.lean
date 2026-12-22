import LogicUnity.CrossRepo.RankLinkedFrame

/-!
# Assigning any linked coefficient to a position

The induction ranges over all base enumerations and all starting tapes.
At address three, repeating the inscription multiplies its coefficient by ω.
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
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
open FiniteArityVeblen (Sec)
variable {π ρ σ : O} {A B : ℕ → ℕ → Pat}

def Indexed (A : ℕ → ℕ → Pat) (π : O) (V : Pat) (b : O) :=
  ∀ ⦃T F⦄, Kernel T F → Kernel (inscribe A V T) (level π F b)

theorem Indexed.iter (u : Indexed A π V b) (s : Kernel T F) (n : ℕ) :
    Kernel ((inscribe A V)^[n] T) (level π F (b*(n : O))) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,mul_zero,level,sec_zero_coef,
      Function.iterate_zero_apply] using s
  | succ n ih =>
    have w := u ih
    rw [level_rebase s.normal s.eps] at w
    rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one]
    exact w

theorem Indexed.first (t : Frames A) (k : Tape V b) (u : Indexed A π V b) :
    Indexed A π (V++[nodeRow 3 (slot V)]) (b*ω) := by
  intro T F s
  refine ⟨(t.write _).attach s.toSegment,level_normal s.normal s.eps _ _,
    s.eps.atLevel s.normal _ _,?_⟩
  intro U z h e l
  obtain ⟨strict,cof⟩ := dyadic_cofinal k.positive
  have p := (u s).step h e l
  rw [inscribe_open] at p
  change Tape _ (afterAt (level π F) z (b*ω))
  rw [inscribe_open,placed_first _ _ _ (t.pos _ _),(by_coefficient s.normal s.eps π).sup strict cof]
  refine Tape.close p ?_ fun m=>?_
  · rw [Product.placed,List.length_append]
    exact Nat.add_pos_left (t.pos _ _) _
  rw [inscribe_iter t s.toSegment l]
  exact (u.iter s (2^(m+1))).step h e l


def AtCoefficient (A : ℕ → ℕ → Pat) (π : O) (e : Placement) : Prop :=
  ∃ (T : ℕ → Pat) (F : O → O) (U : Pat) (z : O),
    Kernel T F ∧ Tape U z ∧ (ω:O)^z = z ∧ 0<U.length ∧
    e = ⟨slot (U++T (slot U))-3,U++Product.attach A T (slot U),
      fun α=>afterAt (level π F) z ((ω:O)^α)⟩

theorem LevelFrame.indexed_iff (t : LevelFrame A π) :
    Acts (AtCoefficient A π) V α ↔ Indexed A π V ((ω:O)^α) := by
  constructor
  · intro a T F s
    refine ⟨(t.toFrames.write _).attach s.toSegment,level_normal s.normal s.eps _ _,
      s.eps.atLevel s.normal _ _,?_⟩
    intro U z h e l
    rw [inscribe_layer]
    exact a _ ⟨_,_,_,_,s,h,e,l,rfl⟩
  rintro u _ ⟨T,F,U,z,s,h,e,l,rfl⟩
  have r := (u s).step h e l
  rw [inscribe_layer] at r
  exact r

theorem LevelFrame.rules (t : LevelFrame A π) : Rules (AtCoefficient A π) := by
  constructor
  · rintro _ ⟨T,F,U,z,s,h,e,l,rfl⟩
    change Tape _ (afterAt (level π F) z ((ω:O)^(0:O)))
    rw [opow_zero]
    exact (t.atOne s).step h e l
  · rintro _ ⟨T,F,U,z,s,h,e,l,rfl⟩ f
    change afterAt (level π F) z ((ω:O)^(⨆ i,f i)) =
      ⨆ i,afterAt (level π F) z ((ω:O)^(f i))
    rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
    exact after_sup (by_coefficient s.normal s.eps π) _ _
  intro D α k ih
  rw [t.indexed_iff] at ih ⊢
  rw [opow_add_one]
  exact ih.first t.toFrames k

theorem LevelFrame.coefficient (t : LevelFrame A π) (k : Tape V b) : Indexed A π V b := by
  obtain ⟨α,rfl,r⟩ := t.rules.evaluate k
  exact t.indexed_iff.mp r

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.Indexed.iter
#print axioms LogicUnity.CrossRepo.RankLinked.Indexed.first
#print axioms LogicUnity.CrossRepo.RankLinked.LevelFrame.indexed_iff
#print axioms LogicUnity.CrossRepo.RankLinked.LevelFrame.rules
#print axioms LogicUnity.CrossRepo.RankLinked.LevelFrame.coefficient
