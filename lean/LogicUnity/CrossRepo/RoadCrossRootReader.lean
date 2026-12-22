import LogicUnity.CrossRepo.RoadCrossRootWindowSpend

/-!
# Coefficient iteration with a literal tie at the last step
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

def runScan (T : ℕ → Pat) (U V W : Pat) (xs : List Pat) :=
  (pass (scanAt T V) W U).thenDo (afterScan T V W xs)

theorem scan_tie (g : Jumps T F) (b₁ : a<b) (k : b<sectionAfter F a b x)
    (sz : x=0 ∨ ω≤x) :
    ∃ α, sectionAfter F a b α=sliding a F b ∧ α+x=x := by
  have m := level_normal g.normal g.eps a b
  have v := next_spec m a
  have l := reach_coeff g.normal g.eps v.1.2
  rcases l.eq_or_lt with s|s
  · have f : sectionAfter F a b 0=b := (section_zero_eq g _ _).trans s.symm
    refine ⟨1,?_,Ordinal.one_add_of_omega0_le (sz.resolve_left ?_)⟩
    · rw [←zero_add (1:O),section_succ_eq g,f];rfl
    intro u
    rw [u,f] at k;exact (lt_irrefl _) k
  exact ⟨0,(section_zero_eq g _ _).trans (le_antisymm
    (v.2 ⟨b₁.trans (next_spec m b).1.1,(next_spec m b).1.2⟩)
    ((next_spec m b).2 ⟨s,v.1.2⟩)),zero_add _⟩

theorem run_scan (h : Block E r₀) (g : Jumps T F) (v : Block V a) (w : Here E W b)
    (u : Spare E (capStep (scanAt T V)) U z) (d : Amount E xs x)
    (l : Bounds F a b x z) (sz : x=0 ∨ ω≤x) (ka : a<z)
    (k : b<sectionAfter F a b x) (hi : z≤b ∨ z<nextOf (level a F b) a) :
    ∃ Y, Hits (runScan T U V W xs) Y ∧ Spare E (writeAtPair T V W) Y (sectionAfter F a b x) := by
  obtain ⟨P,y,j,t,r,m,q,c⟩ := scan_pass h g v w u l ka
  have m₁ := ka.trans_le m
  have m₂ := l.up m
  cases j with
  | false =>
    have y₀ : y<nextOf (level a F b) a := by
      rcases c with ⟨i,rfl,_⟩|⟨p,_,s,rfl,e⟩
      · exact hi.resolve_left i.not_ge
      have o : p<b := s.lt_of_ne fun r=>Bool.false_ne_true (e.mpr r)
      exact next_below g.normal g.eps o (o.trans_le (reach_coeff g.normal g.eps
        (next_spec (level_normal g.normal g.eps _ _) _).1.2))
    obtain ⟨Y,f,o⟩ := free_spend h g v w.block r d m₂ sz m₁ q y₀
    exact ⟨Y,t.next f,o⟩
  | true =>
    rcases c with ⟨_,_,e⟩|⟨p,i,_,rfl,e⟩
    · contradiction
    have t₀ := e.mp rfl
    subst p
    obtain ⟨α,f,o⟩ := scan_tie g (ka.trans_le i) k sz
    obtain ⟨Y,r',j⟩ := exact_spend h g v w.block r d m₂ m₁ q f o
    exact ⟨Y,t.next r',j⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.scan_tie
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.run_scan
