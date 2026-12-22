import LogicUnity.CrossRepo.RoadCrossRootEndpoint

/-!
# Multiplication on the right by omega for all accepted names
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

theorem endpoint_hits (g : Jumps T F) (q : Reaches (family T n) P) (r : HasRankRaw P x) :
    ∃ ij, Hits (endpoint T P) ij ∧ denotes T ij x := by
  obtain ⟨ij,t⟩ := (endpoint_iff g).mpr ⟨n,q⟩
  obtain ⟨_,_,_,w,d⟩ := endpoint_sound g t
  exact ⟨_,t,hasRankRaw_unique w r ▸ d⟩

theorem zero_hits (g : Jumps T F) : ∃ ij, Hits (endpoint T base) ij ∧ denotes T ij 0 :=
  endpoint_hits g (reach_pre (rootAt g 0).1 (rootAt g 0).1.valid.starts (by decide)) (.zero (by decide))

theorem one_hits (g : Jumps T F) : ∃ ij, Hits (endpoint T stem) ij ∧ denotes T ij 1 := by
  have q := Product.unit.rank
  rw [List.append_nil] at q
  exact endpoint_hits g (reach_pre (rootAt g 0).1 (List.prefix_append ..) (by decide)) q

theorem piece_omega (p : Block X x) (d : Fits X ds a) (k : ℕ) (l : 0<k) :
    (x*(k:O)+a)*ω=x*ω := by
  have lo : x ≤ x*(k:O)+a :=
    (Ordinal.le_mul_left _ (show (0:O)<k by exact_mod_cast l)).trans le_self_add
  have hi := (isNormal_add_right (x*(k:O))).strictMono (d.lt p)
  rw [←mul_add_one,←Nat.cast_succ] at hi
  refine le_antisymm ((mul_le_mul_left hi.le ω).trans_eq ?_) (mul_le_mul_left lo _)
  rw [mul_assoc,natCast_mul_omega0 (Nat.succ_pos k)]

def timesOmega (T : ℕ → Pat) (i : ℕ×ℕ) : Trial (ℕ×ℕ) :=
  (findTerms T i.1 i).thenDo fun ds=>
    match ds with
    | [] => endpoint T base
    | (X,_)::_ => endpoint T (stem++initial X)

theorem timesOmega_hits (g : Jumps T F) (p : denotes T ij x) :
    ∃ kl, Hits (timesOmega T ij) kl ∧ denotes T kl (x*ω) := by
  obtain ⟨ds,u,d,h⟩ := findTerms_hits g p (Successor.Names.lt p (rootAt g ij.1).2)
  cases d with
  | nil =>
    obtain ⟨i,s,t⟩ := zero_hits g
    rw [zero_mul]
    exact ⟨i,u.next s,t⟩
  | @cons _ X x a k ds v t r =>
    have b := t.reaches (ceiling_block (support g ij.1))
    obtain ⟨i,f,o⟩ := endpoint_hits g (n:=ij.1) b v.first.rank
    rw [piece_omega v r k (h (X,k) List.mem_cons_self)]
    exact ⟨i,u.next f,o⟩

theorem timesOmega_total (g : Jumps T F) (i : Name T) :
    ∃ k, ((timesOmega T i.val).run k).isSome=true := by
  obtain ⟨_,p⟩ := (domain g _).mp i.property
  obtain ⟨_,t,_⟩ := timesOmega_hits g p
  exact t.live

def qiTimesOmega (i : Name epsStep) :=
  finishTrial (timesOmega epsStep i.val) (timesOmega_total epsilon_jump i)

theorem qiTimesOmega_spec (i : Name epsStep) (p : denotes epsStep i.val x) :
    denotes epsStep (qiTimesOmega i) (x*ω) := by
  obtain ⟨kl,t,q⟩ := timesOmega_hits epsilon_jump p
  rw [qiTimesOmega,t.done];exact q

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.endpoint_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.zero_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.one_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.piece_omega
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.timesOmega_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.timesOmega_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qiTimesOmega_spec
