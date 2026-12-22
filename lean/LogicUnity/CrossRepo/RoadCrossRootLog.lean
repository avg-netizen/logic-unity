import LogicUnity.CrossRepo.RoadCrossRootBarrier

/-!
# Using an earlier entry at a higher stage, position or coefficient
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

structure Line where
  idx : ℕ
  left : Pat
  right : Pat
  body : Pat

structure Logged (E : Pat) (T : ℕ → Pat) (F : O → O) (r : Line) (a b y : O) : Prop where
  left : Here E r.left a
  right : Here E r.right b
  spare : Spare E (writeAtPair (lifted T r.idx) r.left r.right) r.body y
  range : y ∈ Set.range (level a (stage F r.idx) b)
  pos : 0<b
  first : a<y
  second : b<y

variable {r : Line}

theorem Logged.here (l : Logged E T F r a b y) (g : Jumps T F) : Here E r.body y :=
  l.spare.here (linked_level l.left.block l.right.block (support g r.idx)).toSegment

theorem Logged.unique (l : Logged E T F r a b y) (k : Logged E T F r a' b' y') :
    a=a' ∧ b=b' ∧ y=y' :=
  ⟨hasRankRaw_unique l.left.block.rank k.left.block.rank,
   hasRankRaw_unique l.right.block.rank k.right.block.rank,
   hasRankRaw_unique l.spare.block.rank k.spare.block.rank⟩

theorem Logged.origin (l : Logged E T F r a' b' y) (g : Jumps T F) (h : Block E r₀)
    (v : Here E V a) (w : Here E W b) (d : Higher i a b r.idx a' b') :
    Origin E (lifted T i) (stage F i) r.body V W y a b := by
  have s := support g r.idx
  rcases d with o|⟨rfl,e⟩
  · have t : Spare E (largeRows (lifted T i)) r.body y := by
      apply l.spare.shorten
      rw [←lifted_succ]
      exact (lifted_prefix o _).trans (List.prefix_append ..)
    have m := base_fix_of_sec _ s.normal (s.eps.pos 0) l.pos l.range
    exact from_axis h (support g i) v w t (fun p=>(stage_large_mem g o ⟨y,m⟩).2 _ p)
  rcases e with o|⟨rfl,o⟩
  · have j := (sec_fix _ s.normal (s.eps.pos 0) l.pos l.range).2 _ o
    rw [sec_zero_coef] at j
    exact from_reader h s v.block w (l.spare.lower_position s l.left.block v.block
      (v.below h l.left o)) (o.trans l.first) j
  obtain rfl := v.same h l.left
  refine ⟨l.here g,fun k=>(l.first.not_ge k).elim,
    fun _ k=>((o.trans l.second).not_ge k).elim,fun _ _=>⟨?_,?_⟩⟩
  · exact l.spare.lower_coeff s l.left.block l.right.block w.block (w.below h l.right o)
  exact sectionAfter_eq_self_of_sec_fix s.normal s.eps l.first
    (sec_fix _ s.normal (s.eps.pos 0) o l.range).1

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Logged.here
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Logged.unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Logged.origin
