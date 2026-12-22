import LogicUnity.CrossRepo.RoadCrossRootHistory

/-!
# Combining histories under sums of principal terms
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

abbrev Result := Pat × List Line
abbrev Letters := List Pat × List Line

structure Recorded (E : Pat) (T : ℕ → Pat) (F : O → O) (i : ℕ) (r : Result) (x : O) : Prop
    extends Base r.1 x where
  readyAt : InPlace E (ready r.1)
  past : History E T F i r.2 x

structure Written (E : Pat) (T : ℕ → Pat) (F : O → O) (i : ℕ) (r : Letters) (x : O) : Prop where
  cost : Amount E r.1 x
  sz : x=0 ∨ ω≤x
  past : History E T F i r.2 x

variable {u₁ : Result} {v₁ : Letters}

theorem Recorded.here (p : Recorded E T F i u₁ x) : Here E u₁.1 x :=
  ⟨p.block,p.readyAt.trans (ready_initial p.block p.front)⟩

theorem Recorded.letter (p : Recorded E T F i u₁ x) (k : pick f fuel=some Y) :
    Here E (product u₁.1 Y) ((ω:O)^(x+f.repr)) := by
  obtain ⟨b,d⟩ := pick_sound k
  rw [opow_add,p.eps]
  exact ⟨p.block.mul b,p.readyAt.trans (ready_factor p.block p.front (.pre p.factor d))⟩

theorem History.digit (p : History E T F i log₁ x) (q : History E T F i log₂ y)
    (e : (ω:O)^x=x) (f : NONote) :
    History E T F i (log₁++log₂) ((ω:O)^(x+f.repr)+y) := by
  constructor
  · intro r h
    rcases List.mem_append.mp h with l|l
    · obtain ⟨a,b,z,t,g⟩ := p.bounded _ l
      exact ⟨_,_,_,t,((g.trans_eq e.symm).trans
        (opow_le_opow_right omega0_pos le_self_add)).trans le_self_add⟩
    obtain ⟨a,b,z,t,g⟩ := q.bounded _ l
    exact ⟨_,_,_,t,g.trans le_add_self⟩
  intro j a b z t l k u v w
  have d := p.closed l k u v (w.take (by intro e h; simp [h]))
  have m := q.closed l k u v (w.take (by intro e h; simp [h]))
  have add : ∀ {r s : O}, r<t → s<t → r+s<t := by
    intro r s p q
    rw [←v.eps] at p q ⊢
    exact isPrincipal_add_omega0_opow _ p q
  have c := add d (((nonote_repr_lt_coreBound f).trans_le k).trans u)
  exact add (((isNormal_opow one_lt_omega0).strictMono c).trans_eq v.eps) m

def putLetter (u : Result) (Y : Pat) (s : Letters) : Letters :=
  (product u.1 Y :: s.1,u.2++s.2)

theorem Written.nil : Written E T F i ([],[]) 0 :=
  ⟨.nil,.inl rfl,.empty zero_le⟩

theorem Written.more (p : Recorded E T F i u₁ (u.val F)) (k : pick f fuel=some Y)
    (q : Written E T F i v₁ (cnfVal F s)) (d : cnfSorted F ((some u,f)::s)) :
    Written E T F i (putLetter u₁ Y v₁) (cnfVal F ((some u,f)::s)) := by
  have m := cnfVal_lt_opow_succ F (α:=optExp F (some u) f) d le_rfl
  rw [opow_add_one,cnfVal_cons] at m
  rw [cnfVal_cons]
  refine ⟨.cons (p.letter k) q.cost m,.inr ?_,p.past.digit q.past p.eps f⟩
  apply le_trans _ le_self_add
  unfold optExp
  exact p.large.trans (p.eps.symm.trans_le (opow_le_opow_right omega0_pos le_self_add))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Recorded.here
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Recorded.letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.History.digit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Written.nil
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Written.more
