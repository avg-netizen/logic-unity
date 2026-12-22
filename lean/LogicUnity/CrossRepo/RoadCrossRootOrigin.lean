import LogicUnity.CrossRepo.RoadCrossRootReader

/-!
# One executable moving section, starting from any suitable earlier instruction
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

structure Origin (E : Pat) (T : ℕ → Pat) (F : O → O) (U V W : Pat) (z a b : O) : Prop where
  here : Here E U z
  axis : z≤a → Spare E (largeRows T) U z
  read : a<z → z≤b → Spare E (capStep (scanAt T V)) U z
  fixed : a<z → b<z → Spare E (upgrade (writeAtPair T V W)) U z ∧ sectionAfter F a b z=z

def runMove (T : ℕ → Pat) (U V W : Pat) (xs : List Pat) : Trial Pat :=
  (lessTrial V U).thenDo fun past =>
    if past then (lessTrial W U).thenDo fun high=>
      if high then (debit U xs).thenDo fun c=>spend (writeAtPair T V W) U (c.getD [])
      else runScan T U V W xs
    else (pass (movePosition T) V U).thenDo fun r=>runScan T r.1 V W xs

theorem run_move (h : Block E r₀) (g : Jumps T F) (v : Here E V a) (w : Here E W b)
    (u : Origin E T F U V W z a b) (d : Amount E xs x) (l : Bounds F a b x z)
    (sz : x=0 ∨ ω≤x) (bc : 1<b) (k : b<sectionAfter F a b x) (lo : z<sectionAfter F a b x) :
    ∃ Y, Hits (runMove T U V W xs) Y ∧ Spare E (writeAtPair T V W) Y (sectionAfter F a b x) := by
  rcases lt_or_ge a z with m|m
  · have r := less_yes h v u.here m
    rcases lt_or_ge b z with p|p
    · obtain ⟨s,e⟩ := u.fixed m p
      have lt := (section_normal g.normal g.eps a b).strictMono.lt_iff_lt.mp (e.trans_lt lo)
      obtain ⟨Y,c,q⟩ := spend_fixed h (section_advances g v.block w.block) (section_eps g a b)
        s d e lt.le (fun t j=>l.amount t j (m.trans j) (p.trans j))
      refine ⟨Y,r.next ?_,q⟩
      exact (less_yes h w u.here p).next c
    obtain ⟨Y,c,q⟩ := run_scan h g v.block w (u.read m p) d l sz m k (.inl p)
    refine ⟨Y,r.next ?_,q⟩
    exact (less_no h w u.here p).next c
  obtain ⟨P,y,j,c,s,p,i,o⟩ := axis_pass h g v (u.axis m) l m bc
  obtain ⟨Y,r,q⟩ := run_scan h g v.block w s d (l.up p) sz i k (.inr o)
  refine ⟨Y,(less_no h v u.here m).next ?_,q⟩
  exact c.next r

theorem from_reader (h : Block E r₀) (g : Jumps T F) (v : Block V a) (w : Here E W b)
    (s : Spare E (capStep (scanAt T V)) U z) (m : a<z) (p : Diag a F z=z) :
    Origin E T F U V W z a b := by
  have q := s.here (scan_stride g v).toSegment.cap
  refine ⟨q,fun r=>(m.not_ge r).elim,fun _ _=>s,fun _ l=>⟨?_,?_⟩⟩
  · have t : Spare E (scanAt T V) U z := s.shorten (List.prefix_append ..)
    exact t.scan_to_feedback g v w.block (w.below h q l)
  exact (sectionAfter_cmp_of_diag g.normal g.eps (b:=b) (c:=z) m p).2.2 l |>.2.1 rfl

theorem from_axis (h : Block E r₀) (g : Jumps T F) (v : Here E V a) (w : Here E W b)
    (s : Spare E (largeRows T) U z) (p : a<z → Diag a F z=z) :
    Origin E T F U V W z a b := by
  have q := s.here g.large.toSegment
  rcases lt_or_ge a z with r|r
  · have t : Spare E (movePosition T) U z := s.shorten (List.prefix_append ..)
    exact from_reader h g v.block w (t.axis_to_scan g v.block (v.below h q r)) r (p r)
  exact ⟨q,fun _=>s,fun l=>(r.not_gt l).elim,fun l=>(r.not_gt l).elim⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.run_move
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.from_reader
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.from_axis
