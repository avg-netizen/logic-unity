import LogicUnity.CrossRepo.RoadCrossRootEpsilonInverse

/-!
# The next strictly larger epsilon number throughout the window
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
variable {s₁ s₂ s₃ s₄ : Trial Label} {catalog : Alphabet} {flag : Bool}

theorem indexLimit : Order.IsSuccLimit ((ω:O)^ω) :=
  isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0

theorem index_interval {z : O} (h : ε₀≤x) (q : x<ε_ z) :
    ∃ a, ε_ a≤x ∧ x<ε_ (a+1) := by
  induction z using Ordinal.limitRecOn with
  | zero => exact (q.not_ge h).elim
  | add_one z ih =>
    rcases lt_or_ge x (ε_ z) with l|l
    · exact ih l
    exact ⟨_,l,q⟩
  | limit z m ih =>
    obtain ⟨v,l,r⟩ := (base_step.normal.lt_iff_exists_lt m).mp q
    exact ih v l r

theorem next_small (p : ω≤x) (h : x<ε₀) : endHeight x=ε₀ := by
  rw [end_spec p]
  exact le_antisymm (nfp_le_fp (isNormal_opow one_lt_omega0).monotone
    (Order.succ_le_iff.mpr h) (eps_range 0).le)
    (epsilon_zero_le_of_omega0_opow_le (nfp_fp (isNormal_opow one_lt_omega0) _).le)

theorem next_between (h : ε_ a≤x) (k : x<ε_ (a+1)) : endHeight x=ε_ (a+1) := by
  have l := (omega0_lt_epsilon _).le.trans h
  rw [end_spec l]
  refine le_antisymm (nfp_le_fp (isNormal_opow one_lt_omega0).monotone
    (Order.succ_le_iff.mpr k) (eps_range _).le) ?_
  by_contra! p
  have e := fixed_before_next p (nfp_fp (isNormal_opow one_lt_omega0) _)
  exact (Order.lt_succ x).not_ge ((le_nfp _ _).trans (e.trans h))

theorem index_inside (l : ε_ a≤x) (h : x<powerLimit) : a<(ω:O)^ω :=
  base_step.normal.strictMono.lt_iff_lt.mp (l.trans_lt h)

theorem next_inside (p : ω≤x) (l : x<powerLimit) : endHeight x<powerLimit := by
  rcases lt_or_ge x ε₀ with h|h
  · rw [next_small p h]
    exact base_step.normal.strictMono indexLimit.pos
  obtain ⟨a,u,v⟩ := index_interval h l
  rw [next_between u v]
  exact base_step.normal.strictMono (indexLimit.succ_lt (index_inside u l))

def tryNext (T : ℕ → Pat) (i : ℕ×ℕ) (n : ℕ) : Trial (ℕ×ℕ) :=
  (epsilonGraph T n).thenDo fun p=>
    if ltName T i p.2 then Trial.fail _ else
    (endpoint T stem).thenDo fun j=>
      (addTrial T p.1 j).thenDo fun k=>
        (epsilonTrial T k).thenDo fun b=>if ltName T i b then ret b else Trial.fail _

theorem tryNext_ok (g : Jumps T F) (p : denotes T ij x) (l : x<powerLimit)
    (h : Hits (tryNext T ij n) kl) : denotes T kl (endHeight x) := by
  obtain ⟨_,r,h⟩ := h.split
  obtain ⟨a,u,v⟩ := epsilonGraph_ok g r
  split at h
  · exact h.impossible.elim
  next q =>
    have k := le_of_not_gt (mt (comparison g p v).mpr q)
    obtain ⟨_,w,h⟩ := h.split
    obtain ⟨_,s,b⟩ := one_hits g
    obtain rfl := s.unique w
    obtain ⟨_,d,h⟩ := h.split
    obtain ⟨_,t,_,o⟩ := addTrial_hits g u b
    obtain rfl := t.unique d
    obtain ⟨_,z,h⟩ := h.split
    obtain ⟨_,j,e⟩ := epsilonTrial_hits g o (indexLimit.succ_lt (index_inside k l))
    obtain rfl := j.unique z
    split at h
    next m =>
      obtain rfl := (ret_hits _).unique h
      rw [next_between k ((comparison g p e).mp m)]
      exact e
    exact h.impossible.elim

def nextTrial (T : ℕ → Pat) (i : ℕ×ℕ) : Trial (ℕ×ℕ) :=
  (endpoint T (stem++Product.advance atomRows)).thenDo fun z=>
    if ltName T i z then ret z else dovetail (tryNext T i)

theorem nextTrial_hits (g : Jumps T F) (p : denotes T ij x) (m : ω≤x) (l : x<powerLimit) :
    ∃ k, Hits (nextTrial T ij) k ∧ denotes T k (endHeight x) := by
  obtain ⟨z,w,q⟩ := firstEpsilon_hits g
  rcases lt_or_ge x ε₀ with t|t
  · rw [next_small m t]
    exact ⟨z,w.next (by rw [if_pos ((comparison g p q).mpr t)];exact ret_hits _),q⟩
  obtain ⟨a,h,k⟩ := index_interval t l
  obtain ⟨n,i,j,v,b,d⟩ := epsilonGraph_hits g (index_inside h l)
  obtain ⟨_,u,s⟩ := one_hits g
  obtain ⟨_,o,_,r⟩ := addTrial_hits g b s
  obtain ⟨y,g₁,f⟩ := epsilonTrial_hits g r (indexLimit.succ_lt (index_inside h l))
  have e : Hits (tryNext T ij n) y := by
    refine v.next ?_
    rw [if_neg (mt (comparison g p d).mp h.not_gt)]
    refine u.next (o.next (g₁.next ?_))
    rw [if_pos ((comparison g p f).mpr k)]
    exact ret_hits _
  obtain ⟨i',z'⟩ := dovetail_hits (s:=tryNext T ij) e
  obtain ⟨_,k'⟩ := dovetail_sound z'
  exact ⟨_,w.next (by rw [if_neg (mt (comparison g p q).mp t.not_gt)];exact z'),
    tryNext_ok g p l k'⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexLimit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.index_interval
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.next_small
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.next_between
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.index_inside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.next_inside
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.tryNext_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.nextTrial_hits
