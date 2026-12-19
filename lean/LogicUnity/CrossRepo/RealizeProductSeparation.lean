import LogicUnity.CrossRepo.RealizeProductDiagonal

/-!
# What the actual list lifts remember

At a fixed input filter two lifts agree exactly for syntactically
equal factor lists. Even when the two transported profiles coincide,
no nonempty action fixes the underlying ultrafilter. Thus the profile
quotient in the transfer cannot simply be removed.
-/

namespace LogicUnity.CrossRepo.RealizeProducts

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

open Proofs.III25 RealizeLaverLimit

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

variable (H : Leveled)
local notation "W" => eval C j
open RealizeRestriction (old seen)

open Filter Topology Hindman RealizeObservers
attribute [local instance] Ultrafilter.semigroup

variable {A B : Stream' Stack} {P Q : Ultrafilter Stack} {p q : Point} {t r : Stack}


open RealizeQiFactors (factors nest spine)
variable {f g : Stack → Stack}

theorem equal_colour {Z : Type*} [_root_.Finite Z] (h : P.map f = P.map g)
    (col : Stack → Z) : ∃ t, col (f t) = col (g t) := by
  obtain ⟨z,e⟩ := Ultrafilter.eq_pure_of_finite ((P.map f).map col)
  have a : ∀ᶠ x in (↑((P.map f).map col) : Filter Z), x = z := by
    rw [e,Ultrafilter.coe_pure];simp
  have b := a
  rw [h] at b
  change ∀ᶠ x in (P : Filter Stack), col (f x) = z at a
  change ∀ᶠ x in (P : Filter Stack), col (g x) = z at b
  obtain ⟨t,u,v⟩ := (a.and b).exists
  exact ⟨t,u.trans v.symm⟩

theorem no_gap (h : P.map f = P.map g) (size : Stack → ℕ) {d} (p : 0 < d)
    (e : ∀ t, size (f t) + d = size (g t)) : False := by
  obtain ⟨t,b⟩ := equal_colour h (fun t => (⟨size t / d % 2,by omega⟩ : Fin 2))
  have q : size (f t) / d % 2 = size (g t) / d % 2 := congrArg Fin.val b
  rw [←e t,Nat.add_div_right _ p] at q
  omega

theorem read_prefix (h : P.map f = P.map g) {xs ys : List LTerm}
    (a : ∀ t, spine (f t).1 = xs ++ spine t.1) (b : ∀ t, spine (g t).1 = ys ++ spine t.1) :
    xs = ys := by
  have len : xs.length = ys.length := by
    rcases lt_trichotomy xs.length ys.length with l|l|l
    · exact (no_gap h (fun t => (spine t.1).length) (Nat.sub_pos_of_lt l)
        (fun t => by simp only [a,b,List.length_append];omega)).elim
    · exact l
    · exact (no_gap h.symm (fun t => (spine t.1).length) (Nat.sub_pos_of_lt l)
        (fun t => by simp only [a,b,List.length_append];omega)).elim
  classical
  obtain ⟨t,r⟩ := equal_colour h (fun t => decide ((spine t.1).take xs.length = xs))
  simp only [a,b,List.take_left,show List.take xs.length (ys ++ spine t.1) = ys from
    len.symm ▸ List.take_left] at r
  exact (of_decide_eq_true (r.symm.trans (decide_eq_true trivial))).symm

theorem front (c : Code) (t : Stack) :
    spine (actList c t).1 = factors c ++ spine t.1 := by
  have u (t : Stack) : (actList c t).1 = nest (factors c) t.1 := by
    induction t using FreeSemigroup.recOnMul with
    | ih1 _ => rfl
    | ih2 _ _ h _ => rw [map_mul];exact h
  rw [u]
  induction factors c with
  | nil => rfl
  | cons _ _ ih => rw [nest,spine,ih,List.cons_append]

theorem recover (P : Ultrafilter Stack) (a b : Code) :
    liftList a P = liftList b P ↔ factors a = factors b := by
  refine ⟨fun e => read_prefix (f:=actList a) (g:=actList b) (P:=P) e (front a) (front b),?_⟩
  intro e
  rw [liftList,liftList,actList,actList,e]

theorem no_fixed (P : Ultrafilter Stack) (a : Code) : liftList a P ≠ P := by
  intro e
  have d : P.map (actList a) = P.map id := by simpa [liftList] using e
  exact RealizeQiFactors.nonempty a (read_prefix d (front a) (ys:=[]) (fun _ => rfl))

theorem no_section (a : Code) (u : Point → Ultrafilter Stack) :
    ¬∀ x, liftList a (u x) = u (app (codePoint a) x) := by
  intro h
  exact no_fixed _ a ((h top).trans (congrArg u (app_top _)))


end LogicUnity.CrossRepo.RealizeProducts

#print axioms LogicUnity.CrossRepo.RealizeProducts.equal_colour
#print axioms LogicUnity.CrossRepo.RealizeProducts.no_gap
#print axioms LogicUnity.CrossRepo.RealizeProducts.read_prefix
#print axioms LogicUnity.CrossRepo.RealizeProducts.front
#print axioms LogicUnity.CrossRepo.RealizeProducts.recover
#print axioms LogicUnity.CrossRepo.RealizeProducts.no_fixed
#print axioms LogicUnity.CrossRepo.RealizeProducts.no_section
