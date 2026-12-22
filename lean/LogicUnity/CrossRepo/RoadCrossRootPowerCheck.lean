import LogicUnity.CrossRepo.RoadCrossRootCantorCut

/-!
# Verifying multiplication by an arbitrary positive power of omega

Only the leading term of the left argument matters. Equality after multiplying
by omega tests that term without normalizing the exponent itself.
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
open OmegaLinedSeeds
variable {Q : Pat} {h₁ h₂ : Trial (ℕ×ℕ)} {ys₁ : List ℕ}
variable {K₁ K₂ : ℕ×ℕ} {j₀ j₁ j₂ j₃ : ℕ×ℕ}

def childTrial (T : ℕ → Pat) (X : Pat) : Trial (ℕ×ℕ) :=
  ⟨fun n=>literal T n (stem++X),fun l h=>literal_mono l h⟩

theorem childTrial_ok (g : Jumps T F) (p : Block X x) (h : Hits (childTrial T X) ij) :
    denotes T ij x := by
  obtain ⟨n,w⟩ := h
  obtain ⟨_,_,_,e,r,_⟩ := literal_sound g (fuel:=n) (P:=stem++X) w
  rw [hasRankRaw_unique p.rank e]
  exact r

theorem childTrial_hits (r : nameChild T ij=some (stem++X)) :
    ∃ kl, Hits (childTrial T X) kl := by
  obtain ⟨n,i,w⟩ := literal_halts_iff.mpr ⟨ij,r⟩
  exact ⟨i,n,w⟩

theorem Trial.Hits.split {ι κ : Type} {s : Trial ι} {t : ι → Trial κ} {z : κ}
    (h : Hits (s.thenDo t) z) : ∃ a, Hits s a ∧ Hits (t a) z := by
  obtain ⟨n,w⟩ := h
  obtain ⟨a,r,q⟩ := Option.bind_eq_some_iff.mp w
  exact ⟨a,⟨n,r⟩,⟨n,q⟩⟩

theorem Trial.Hits.impossible {ι : Type} {v : ι} (h : Hits (Trial.fail ι) v) : False := by
  obtain ⟨_,w⟩ := h
  cases w

theorem mul_power_of_first (e : x*ω=(ω:O)^a*ω) (p : 0<y) :
    x*(ω:O)^y=(ω:O)^(a+y) := by
  have k := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr p)
  rw [opow_add,←k,opow_add,opow_one,←mul_assoc,←mul_assoc,e]

theorem first_power (p : 0<x) : x*ω=(ω:O)^(Ordinal.log ω x)*ω := by
  let t : O := (ω:O)^(Ordinal.log ω x)
  have v : t≤x := opow_log_le_self _ p.ne'
  have k : x<t*ω := by
    rw [show t=(ω:O)^(Ordinal.log ω x) from rfl,←opow_add_one]
    exact lt_opow_succ_log_self one_lt_omega0 x
  rw [←iSup_mul_natCast] at k
  obtain ⟨n,u⟩ := Ordinal.lt_iSup_iff.mp k
  have l : 0<n := by
    by_contra! w
    rw [Nat.eq_zero_of_le_zero w,Nat.cast_zero,mul_zero] at u
    exact u.not_ge zero_le
  refine le_antisymm ((mul_le_mul_left u.le ω).trans_eq ?_) (mul_le_mul_left v _)
  rw [mul_assoc,natCast_mul_omega0 l]

def confirmPower (T : ℕ → Pat) (x y a d : ℕ×ℕ) (W R : Pat) : Trial (ℕ×ℕ) :=
  (childTrial T W).thenDo fun w=>
    (childTrial T R).thenDo fun r=>
      (timesOmega T x).thenDo fun left=>
        (timesOmega T w).thenDo fun right=>
          (addTrial T a y).thenDo fun sum=>
            if cmpName T left right=.eq ∧ cmpName T sum d=.eq then ret r else Trial.fail _

theorem confirmPower_ok (g : Jumps T F) (u : denotes T ij x) (v : denotes T kl y)
    (p : denotes T mn a) (q : denotes T K₁ b)
    (w : Block W ((ω:O)^a)) (r : Block R ((ω:O)^b)) (l : 0<y)
    (c : Hits (confirmPower T ij kl mn K₁ W R) K₂) : denotes T K₂ (x*(ω:O)^y) := by
  obtain ⟨i,s,c⟩ := c.split
  obtain ⟨j,t,c⟩ := c.split
  obtain ⟨_,k,c⟩ := c.split
  obtain ⟨_,m,c⟩ := c.split
  obtain ⟨_,f,c⟩ := c.split
  obtain ⟨_,d,h⟩ := timesOmega_hits g u
  obtain ⟨_,e,o⟩ := timesOmega_hits g (childTrial_ok g w s)
  obtain ⟨_,z,_,y'⟩ := addTrial_hits g p v
  obtain rfl := d.unique k
  obtain rfl := e.unique m
  obtain rfl := z.unique f
  split at c
  next a =>
    obtain rfl := (ret_hits _).unique c
    rw [mul_power_of_first ((equal_names g h o).mp a.1) l,(equal_names g y' q).mp a.2]
    exact childTrial_ok g r t
  exact c.impossible.elim

theorem confirmPower_hits (g : Jumps T F) (u : denotes T ij x) (v : denotes T kl y)
    (p : denotes T mn a) (q : denotes T K₁ (a+y))
    (w : Block W ((ω:O)^a)) (s : nameChild T j₀=some (stem++W))
    (r : Block R ((ω:O)^(a+y))) (t : nameChild T j₁=some (stem++R))
    (e : x*ω=(ω:O)^a*ω) :
    ∃ K₂, Hits (confirmPower T ij kl mn K₁ W R) K₂ ∧ denotes T K₂ ((ω:O)^(a+y)) := by
  obtain ⟨i,c⟩ := childTrial_hits s
  obtain ⟨j,d⟩ := childTrial_hits t
  obtain ⟨_,h,x'⟩ := timesOmega_hits g u
  obtain ⟨_,k,w'⟩ := timesOmega_hits g (childTrial_ok g w c)
  obtain ⟨_,m,_,a'⟩ := addTrial_hits g p v
  refine ⟨j,c.next (d.next (h.next (k.next (m.next ?_)))),childTrial_ok g r d⟩
  rw [if_pos ⟨(equal_names g x' w').mpr e,(equal_names g a' q).mpr rfl⟩]
  exact ret_hits _

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.childTrial_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.childTrial_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.Hits.split
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.Hits.impossible
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mul_power_of_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.first_power
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.confirmPower_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.confirmPower_hits
