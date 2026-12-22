import LogicUnity.CrossRepo.RoadCrossRootFeedback

/-!
# Iterating through the first value strictly above a supplied block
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

def passStep (T : ℕ → Pat) (V U : Pat) : Trial (Sum (Pat × Bool) Pat) :=
  if U=V then ret (.inl (U++T (slot U),true))
  else (lessTrial V U).thenDo fun done=>
    if done then ret (.inl (U,false)) else ret (.inr (U++T (slot U)))

def pass (T : ℕ → Pat) (V U : Pat) := Trial.cycle (passStep T V) U

structure Stride (T : ℕ → Pat) (G : O → O) : Prop extends Segment T where
  eps : EpsilonRange G
  more : ∀ z, z<G z
  take : ∀ {U z}, Base U z → Block (U++T (slot U)) (G z)

def StopAt (G : O → O) (z a y : O) (b : Bool) : Prop :=
  (a<z ∧ y=z ∧ b=false) ∨ ∃ x, z≤x ∧ x≤a ∧ y=G x ∧ (b=true ↔ x=a)

theorem StopAt.ge {d : Bool} (v : StopAt G z a y d) (r : Stride T G) : z≤y := by
  rcases v with ⟨_,rfl,_⟩|⟨x,p,_,rfl,_⟩
  · exact le_rfl
  exact p.trans (r.more _).le

theorem StopAt.earlier {d : Bool} (v : StopAt G (G z) a y d) (r : Stride T G)
    (l : z<a) : StopAt G z a y d := by
  rcases v with ⟨_,rfl,rfl⟩|⟨x,p,q,rfl,u⟩
  · exact .inr ⟨_,le_rfl,l.le,rfl,by simp [l.ne]⟩
  exact .inr ⟨_,(r.more _).le.trans p,q,rfl,u⟩

theorem pass_bound (h : Block E r₀) (v : Here E V a) (u : Repeats E T U z)
    (s : Stride T G) (l : a<G^[n] z) :
    ∃ Y y d, Hits (pass T V U) (Y,d) ∧ Repeats E T Y y ∧ a<y ∧ StopAt G z a y d := by
  induction n generalizing z U with
  | zero =>
    have q : a<z := l
    have ne : U≠V := by rintro rfl;exact q.ne (hasRankRaw_unique v.block.rank u.block.rank)
    refine ⟨_,_,false,Trial.stop ?_,u,q,.inl ⟨q,rfl,rfl⟩⟩
    rw [passStep,if_neg ne]
    exact (less_yes h v (u.now.here s.toSegment) q).next (ret_hits _)
  | succ n ih =>
    have b := u.now.here s.toSegment
    have p := u.tail s.toSegment (s.take u.toBase) (s.eps _)
    rcases lt_trichotomy a z with k|rfl|k
    · have ne : U≠V := by rintro rfl;exact k.ne (hasRankRaw_unique v.block.rank u.block.rank)
      refine ⟨_,_,false,Trial.stop ?_,u,k,.inl ⟨k,rfl,rfl⟩⟩
      rw [passStep,if_neg ne]
      exact (less_yes h v b k).next (ret_hits _)
    · refine ⟨_,_,true,Trial.stop ?_,p,s.more _,.inr ⟨_,le_rfl,le_rfl,rfl,iff_of_true rfl rfl⟩⟩
      rw [passStep,if_pos (b.same h v)]
      exact ret_hits _
    have ne : U≠V := by rintro rfl;exact k.ne (hasRankRaw_unique u.block.rank v.block.rank)
    rw [Function.iterate_succ_apply] at l
    obtain ⟨Y,y,d,h₁,h₂,h₃,h₄⟩ := ih p l
    refine ⟨Y,y,d,Trial.more (step:=passStep T V) (u:=U++T (slot U)) ?_ h₁,h₂,h₃,h₄.earlier s k⟩
    rw [passStep,if_neg ne]
    exact (less_no h v b k.le).next (ret_hits _)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.StopAt.ge
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.StopAt.earlier
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pass_bound
