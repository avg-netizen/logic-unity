import LogicUnity.CrossRepo.RoadCrossRootPass

/-!
# Three bounds sufficient for translation from an earlier block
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

structure Bounds (F : O → O) (a b x z : O) : Prop where
  position : ∀ t, z<t → t ∈ Set.range (largeOn F) → a<t
  coeff : ∀ t, z<t → a<t → Diag a F t=t → b<t
  amount : ∀ t, z<t → a<t → b<t → sectionAfter F a b t=t → x<t

theorem Bounds.up (l : Bounds F a b x z) (p : z≤y) : Bounds F a b x y :=
  ⟨fun _ h=>l.position _ (p.trans_lt h),fun _ h=>l.coeff _ (p.trans_lt h),
    fun _ h=>l.amount _ (p.trans_lt h)⟩

theorem axis_stride (g : Jumps T F) :
    Stride (movePosition T) (Decreasing.ascend (firstLevel F)) :=
  ⟨g.toSegment.movePosition,(by_position g.normal g.eps).ascend_eps
    (fun _=>g.eps.atLevel g.normal _ _),
    fun _=>(next_spec (level_normal g.normal g.eps _ 1) _).1.1,
    fun p=>g.self_position p.block p.eps p.len⟩

theorem scan_stride (g : Jumps T F) (v : Block V a) :
    Stride (scanAt T V) (sliding a F) :=
  ⟨v.position.toFrames.reader g.toSegment,sliding_eps g.normal g.eps a,
    sliding_up g.normal g.eps a,fun p=>v.position.read g p.block p.eps p.len⟩

theorem axis_pass (h : Block E r₀) (g : Jumps T F) (v : Here E V a)
    (u : Spare E (largeRows T) U z) (l : Bounds F a b x z) (k : z≤a) (q : 1<b) :
    ∃ Y y d, Hits (pass (movePosition T) V U) (Y,d) ∧
      Spare E (capStep (scanAt T V)) Y y ∧ z≤y ∧ a<y ∧ y<nextOf (level a F b) a := by
  have s := axis_stride g
  have t := u.repeats s.toSegment (s.take u.toBase)
  have r := (next_spec g.large.normal z).1
  have f := l.position _ r.1 r.2
  rw [largeOn,←(by_position g.normal g.eps).ascend_sup (fun _=>g.eps.atLevel g.normal _ _)] at f
  obtain ⟨n,c⟩ := Ordinal.lt_iSup_iff.mp f
  obtain ⟨Y,y,d,w,p,i,j⟩ := pass_bound h v t s (n:=2^(n+1)) c
  refine ⟨Y,y,d,w,p.now.axis_to_scan g v.block (v.below h (p.now.here s.toSegment) i),
    j.ge s,i,?_⟩
  rcases j with ⟨a,_,_⟩|⟨_,_,r,rfl,_⟩
  · exact (k.not_gt a).elim
  exact window_lo g.normal g.eps r q

theorem scan_pass (h : Block E r₀) (g : Jumps T F) (v : Block V a) (w : Here E W b)
    (u : Spare E (capStep (scanAt T V)) U z) (l : Bounds F a b x z) (k : a<z) :
    ∃ Y y d, Hits (pass (scanAt T V) W U) (Y,d) ∧
      Spare E (upgrade (writeAtPair T V W)) Y y ∧ z≤y ∧ b<y ∧ StopAt (sliding a F) z b y d := by
  have s := scan_stride g v
  have t := u.repeats s.toSegment (s.take u.toBase)
  have r := (next_spec (level_normal g.normal g.eps (a+1) 1) z).1
  have m : Diag a F (nextOf (firstLevel F (a+1)) z)=nextOf (firstLevel F (a+1)) z :=
    ((first_mem g.normal (g.eps.pos 0)).mp r.2).2 _ (lt_add_one _)
  have f := l.coeff _ r.1 (k.trans r.1) m
  change b < nextOf (firstLevel F (a+1)) z at f
  rw [←sliding_sup g.normal g.eps] at f
  obtain ⟨n,c⟩ := Ordinal.lt_iSup_iff.mp f
  obtain ⟨Y,y,d,o,p,i,j⟩ := pass_bound h w t s (n:=2^(n+1)) c
  exact ⟨Y,y,d,o,p.now.scan_to_feedback g v w.block (w.below h (p.now.here s.toSegment) i),
    j.ge s,i,j⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Bounds.up
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.axis_stride
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.scan_stride
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.axis_pass
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.scan_pass
