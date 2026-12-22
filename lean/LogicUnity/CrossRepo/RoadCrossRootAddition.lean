import LogicUnity.CrossRepo.RoadCrossRootAddDigits

/-!
# Addition on the full chain of names at any supported base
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
variable {r₁ r₂ : Result} {r₃ : Letters}
open RawFrozenSuffixCopy RawIsolatedProduct
variable {ds₁ ds₂ ds₃ : Digits} {ij kl mn : ℕ × ℕ}

def readSum (T : ℕ → Pat) (n : ℕ) (ds : Digits) : Trial (ℕ×ℕ) :=
  let ok := fun p : ℕ×ℕ=>decide (nameChild T (n,p.1)=some (base++sumRows ds))
  (⟨search ok,fun l h=>search_mono l h⟩ : Trial (ℕ×ℕ)).thenDo fun p=>ret (n,p.1)

theorem readSum_hits (g : Jumps T F) (d : Fits (ceilingRows T n) ds x) :
    ∃ ij, Hits (readSum T n ds) ij ∧ ij.1=n ∧ denotes T ij x := by
  obtain ⟨c,w,_⟩ := d.name g
  obtain ⟨k,p,e⟩ := search_halts (p:=fun p : ℕ×ℕ=>
    decide (nameChild T (n,p.1)=some (base++sumRows ds))) (i:=(c,0)) (by simp [w])
  have y : nameChild T (n,p.1)=some (base++sumRows ds) := of_decide_eq_true (search_some e)
  exact ⟨(n,p.1),⟨k,by simp [readSum,thenDo,ret,e]⟩,rfl,childAt_names y d.body.rank⟩

theorem at_higher (g : Jumps T F) (u : denotes T ij x) (l : ij.1≤n) :
    x < ceilingAt (stage F n) :=
  (Successor.Names.lt u (dataAt g ij.1).2).trans_le ((ceiling_strict g).monotone l)

def addTrial (T : ℕ → Pat) (ij kl : ℕ×ℕ) : Trial (ℕ×ℕ) :=
  let n := max ij.1 kl.1
  (findTerms T n ij).thenDo fun ds=>
    (findTerms T n kl).thenDo fun rs=>
      (joinTerms ds rs).thenDo (readSum T n)

theorem addTrial_hits (g : Jumps T F) (p : denotes T ij x) (q : denotes T kl y) :
    ∃ w, Hits (addTrial T ij kl) w ∧ w.1=max ij.1 kl.1 ∧ denotes T w (x+y) := by
  let n := max ij.1 kl.1
  obtain ⟨ds,r,h,_⟩ := findTerms_hits g p (at_higher g p (le_max_left _ kl.1))
  obtain ⟨rs,s,v,o⟩ := findTerms_hits g q (at_higher g q (le_max_right ij.1 _))
  obtain ⟨t,w,l⟩ := joinTerms_hits (ceiling_block (support g n)) h v o
  obtain ⟨m,a,b,c⟩ := readSum_hits g l
  exact ⟨_,r.next (s.next (w.next a)),b,c⟩

theorem Trial.Hits.live {ι : Type} {p : Trial ι} {x : ι} (l : Hits p x) :
    ∃ k, (p.run k).isSome=true := by
  obtain ⟨k,r⟩ := l
  exact ⟨k,Option.isSome_iff_exists.mpr ⟨x,r⟩⟩

def finishTrial {ι : Type} (p : Trial ι) (v : ∃ k, (p.run k).isSome=true) : ι :=
  (p.run (Nat.find v)).get (Nat.find_spec v)

theorem Trial.Hits.done {ι : Type} {p : Trial ι} {x : ι} (l : Hits p x)
    (v : ∃ k, (p.run k).isSome=true) : finishTrial p v=x :=
  Trial.Hits.unique ⟨Nat.find v,(Option.some_get (Nat.find_spec v)).symm⟩ l

abbrev Name (T : ℕ → Pat) := {ij : ℕ×ℕ // accepts T ij=true}

theorem addition_total (g : Jumps T F) (i j : Name T) :
    ∃ k, ((addTrial T i.val j.val).run k).isSome=true := by
  obtain ⟨_,p⟩ := (domain g _).mp i.property
  obtain ⟨_,q⟩ := (domain g _).mp j.property
  obtain ⟨_,l,_⟩ := addTrial_hits g p q
  exact l.live

def addNames (g : Jumps T F) (i j : Name T) :=
  finishTrial (addTrial T i.val j.val) (addition_total g i j)

theorem addNames_spec (g : Jumps T F) (i j : Name T)
    (p : denotes T i.val x) (q : denotes T j.val y) :
    accepts T (addNames g i j)=true ∧ (addNames g i j).1=max i.val.1 j.val.1 ∧
    denotes T (addNames g i j) (x+y) := by
  obtain ⟨w,l,t,b⟩ := addTrial_hits g p q
  rw [addNames,l.done]
  exact ⟨(domain g w).mpr ⟨_,b⟩,t,b⟩

def qiAdd (i j : Name epsStep) :=
  finishTrial (addTrial epsStep i.val j.val) (addition_total epsilon_jump i j)

theorem qiAdd_spec (i j : Name epsStep)
    (p : denotes epsStep i.val x) (q : denotes epsStep j.val y) :
    accepts epsStep (qiAdd i j)=true ∧ (qiAdd i j).1=max i.val.1 j.val.1 ∧
    denotes epsStep (qiAdd i j) (x+y) := addNames_spec epsilon_jump i j p q

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.readSum_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.at_higher
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.addTrial_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.Hits.live
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.Hits.done
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.addition_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.addNames_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qiAdd_spec
