import LogicUnity.CrossRepo.RoadCrossRootTrial

/-!
# Ordinal comparisons from two walks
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

structure Here (E X : Pat) (x : O) : Prop where
  block : Block X x
  path : InPlace E (initial X)

theorem Here.below (h : Block E z) (p : Here E X x) (q : Here E Y y) (l : x<y) :
    InPlace Y (initial X) :=
  initial_below h q.block p.block q.path.forget p.path l

theorem Here.same (h : Block E z) (p : Here E X x) (q : Here E Y x) : X=Y :=
  initial_unique h p.block q.block p.path q.path

theorem Here.extend (p : Here E X x) (d : InPlace P E) : Here P X x :=
  ⟨p.block,d.trans p.path⟩

def showsLT (X Y : Pat) (n : ℕ) : Bool :=
  decide (walk rawStep (stem++Y) (pathOf n)=some (stem++initial X))

def side (X Y : Pat) (ij : ℕ×ℕ) : Bool := showsLT X Y ij.1 || showsLT Y X ij.2

def lessTrial (X Y : Pat) : Trial Bool :=
  if X=Y then ret false else
    (⟨search (side X Y),fun l h=>search_mono l h⟩ : Trial (ℕ×ℕ)).thenDo fun ij=>
      ret (showsLT X Y ij.1)

theorem lt_sound (p : Block X x) (q : Block Y y) (e : showsLT X Y n=true) : x<y := by
  obtain ⟨a,l,d⟩ := reach_rank (walk_reach (of_decide_eq_true e)) q.rank
  rw [hasRankRaw_unique d p.first.rank] at l
  exact (lt_mul_of_one_lt_right p.positive one_lt_omega0).trans_le l

theorem lt_complete (h : Block E z) (p : Here E X x) (q : Here E Y y) (l : x<y) :
    ∃ n, showsLT X Y n=true := by
  obtain ⟨xs,w⟩ := reach_walk ((p.below h q l).reaches q.block)
  exact ⟨number xs,by simp [showsLT,path_number,w]⟩

theorem less_yes (h : Block E z) (p : Here E X x) (q : Here E Y y) (l : x<y) :
    Hits (lessTrial X Y) true := by
  obtain ⟨n,e⟩ := lt_complete h p q l
  obtain ⟨k,ij,s⟩ := search_halts (p:=side X Y) (i:=(n,0)) (by simp [side,e])
  have u : X≠Y := by rintro rfl;exact l.ne (hasRankRaw_unique p.block.rank q.block.rank)
  have c := Bool.or_eq_true_iff.mp (search_some s)
  have a : showsLT X Y ij.1=true := c.resolve_right (fun v=>l.not_ge (lt_sound q.block p.block v).le)
  rw [lessTrial,if_neg u]
  exact ⟨k,by simp [thenDo,ret,s,a]⟩

theorem less_no (h : Block E z) (p : Here E X x) (q : Here E Y y) (l : y≤x) :
    Hits (lessTrial X Y) false := by
  rcases l.eq_or_lt with rfl|w
  · rw [lessTrial,if_pos (p.same h q)]
    exact ret_hits _
  obtain ⟨n,e⟩ := lt_complete h q p w
  obtain ⟨k,ij,s⟩ := search_halts (p:=side X Y) (i:=(0,n)) (by simp [side,e])
  have u : X≠Y := by rintro rfl;exact w.ne (hasRankRaw_unique q.block.rank p.block.rank)
  have a : showsLT X Y ij.1=false := Bool.eq_false_iff.mpr (fun v=>l.not_gt (lt_sound p.block q.block v))
  rw [lessTrial,if_neg u]
  exact ⟨k,by simp [thenDo,ret,s,a]⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Here.below
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Here.same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Here.extend
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.lt_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.lt_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.less_yes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.less_no
