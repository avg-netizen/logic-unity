import LogicUnity.CrossRepo.RoadCrossRootPowerInduction

/-!
# Closing all smaller exponents under products, layers and the stub

These are the relative versions of the small-code cuts. A library
lets the label of a power depend on previously located powers.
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

theorem Library.zero (u : Formula T catalog [] 0) : Library T catalog [] 0 :=
  ⟨u,fun _ h=>(h.not_ge zero_le).elim⟩

theorem Library.mul (p : Library T catalog U x) (q : Library T catalog V y) : Library T catalog (product U V) (x+y) := by
  refine ⟨p.code.mul q.code,?_⟩
  intro z l
  rcases lt_or_ge z x with t|t
  · obtain ⟨W,h,d⟩ := p.cuts t
    exact ⟨W,h,.pre (List.prefix_append ..) d⟩
  have e := Ordinal.add_sub_cancel_of_le t
  have k : z-x<y := (isNormal_add_right x).strictMono.lt_iff_lt.mp (e.trans_lt l)
  obtain ⟨W,h,d⟩ := q.cuts k
  have u := InPlace.layered (pivot:=0) p.block d q.block
  rw [layer_mul,initial_product] at u
  exact ⟨_,e ▸ p.code.mul h,u⟩

theorem Library.repeated (p : Library T catalog U x) (u₀ : Formula T catalog [] 0) (k : ℕ) :
    Library T catalog (RawTransientClosure.copies 4 U k) (x*(k:O)) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies] using (Library.zero u₀)
  | succ k ih =>
    rw [Nat.cast_succ,mul_add_one]
    simpa only [product,BOPath.Above.liftAt,copies_len,RawTransientClosure.copies] using ih.mul p

theorem Library.opow (p : Library T catalog U x) (q : Library T catalog V y) (l : 0<U.length) (u₀ : Formula T catalog [] 0) :
    Library T catalog (layer 1 U V) (x*(ω:O)^y) := by
  induction y using Ordinal.limitRecOn generalizing V with
  | zero =>
    have a := q.block
    rw [opow_zero] at a
    have e : V = [] := by
      by_contra h
      exact (lt_irrefl _ (a.large (List.length_pos_iff.mpr h)))
    rw [e,opow_zero,mul_one]
    simpa only [layer,relabel,List.map_nil,List.append_nil]
  | add_one y ih =>
    refine ⟨p.code.opow q.code l,?_⟩
    intro z h
    obtain ⟨W,t,d⟩ := q.below (lt_add_one y)
    rw [opow_add_one,←mul_assoc,←iSup_mul_natCast] at h
    obtain ⟨k,m⟩ := Ordinal.lt_iSup_iff.mp h
    have u := ih t
    obtain ⟨X,b,r⟩ := (u.repeated u₀ k).cuts m
    have g := InPlace.layered (pivot:=1) p.block d q.block
    rw [pow_initial l] at g
    have a : 0 < (layer 1 U W).length := by simp [layer];omega
    exact ⟨X,b,g.trans ((fourth_copy u.block a k).trans r)⟩
  | limit y lim ih =>
    refine ⟨p.code.opow q.code l,?_⟩
    intro z h
    have ax : 0<x := by
      by_contra! hx
      rw [le_antisymm hx zero_le,zero_mul] at h
      exact h.not_ge zero_le
    have norm := (isNormal_mul_right ax).comp (isNormal_opow one_lt_omega0)
    obtain ⟨ξ,lt,v⟩ := (norm.lt_iff_exists_lt lim).mp h
    obtain ⟨W,t,d⟩ := q.below lt
    obtain ⟨X,b,r⟩ := (ih ξ lt t).cuts v
    exact ⟨X,b,(InPlace.layered p.block d.forget q.block).trans r⟩

theorem Library.diag (p : Library T catalog U x) (l : 0<U.length) (u₀ : Formula T catalog [] 0) :
    Library T catalog (ready U) (x*(ω:O)^x) := by
  refine ⟨p.code.diag l,?_⟩
  intro y h
  obtain ⟨V,b,r⟩ := (p.opow p l u₀).cuts h
  exact ⟨_,b,inplace_stub p.block l r⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Library.zero
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Library.mul
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Library.repeated
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Library.opow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Library.diag
