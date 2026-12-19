import LogicUnity.CrossRepo.RealizeObserverLists

/-!
# The unique idempotent giving a comparison

Every left translation, even a nonidempotent one, gives the same
comparison as exactly one idempotent. All the comparisons occur as
experiments on the full model and on nonprincipal idempotents on lists.
-/

namespace LogicUnity.CrossRepo.RealizeObservers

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


variable {p q : Point} (V : Set Y)

theorem successive (n i : ℕ) :
    residue n (numeral i) = residue n (numeral (i+1)) ↔ n ≤ i := by
  have e (v t : ℕ) : residue v (numeral t) = 2^v ↔ v ≤ t := by
    rw [numeral,residue_pure,dyadic_eval,
      positiveResidue_top_iff (Nat.two_pow_pos _) (Nat.two_pow_pos _)]
    exact ⟨fun h => (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
      (Nat.le_of_dvd (Nat.two_pow_pos _) h),fun h => pow_dvd_pow _ h⟩
  refine ⟨fun h => le_of_not_gt fun l => ?_,fun l =>
    ((e _ _).mpr l).trans ((e _ _).mpr (Nat.le_succ_of_le l)).symm⟩
  exact (Nat.not_succ_le_self i) ((e (i+1) i).mp
    ((lower (Nat.succ_le_of_lt l) h).trans ((e _ _).mpr le_rfl)))

theorem sees (p : Point) (i : ℕ) :
    Kernel p (numeral i) (numeral (i+1)) ↔ ∀ n, width p n ≤ i := by
  constructor
  · intro e n
    have r := (app_eq_iff p _ _ n).mp (congrArg (fun t : Point => t.val n) e)
    rwa [read_point,read_point,successive] at r
  intro h
  apply RealizeLaverLimit.ext
  intro n
  rw [app_eq_iff,read_point,read_point,successive]
  exact h n

theorem same_idem (u : Idem p) (v : Idem q) (h : ∀ a b, Kernel p a b ↔ Kernel q a b) :
    p = q := by
  have e (i) := h (numeral i) (numeral (i+1))
  rcases (idempotents p).mp u with rfl|⟨k,rfl⟩ <;>
    rcases (idempotents q).mp v with rfl|⟨l,rfl⟩
  · rfl
  · have t := e l
    rw [kernel_top,kernel_edge,successive] at t
    exact ((Nat.not_succ_le_self l) ((successive _ _).mp (t.mpr le_rfl (l+1)))).elim
  · have t := e k
    rw [kernel_top,kernel_edge,successive] at t
    exact ((Nat.not_succ_le_self k) ((successive _ _).mp (t.mp le_rfl (k+1)))).elim
  rw [edge_inj]
  simp only [kernel_edge,successive] at e
  exact le_antisymm ((e l).mpr le_rfl) ((e k).mp le_rfl)

theorem compress (p : Point) :
    ∃! q, Idem q ∧ ∀ a b, Kernel p a b ↔ Kernel q a b := by
  suffices ∃ q, Idem q ∧ ∀ a b, Kernel p a b ↔ Kernel q a b by
    obtain ⟨q,h,t⟩ := this
    exact ⟨q,⟨h,t⟩,fun r z => same_idem z.1 h fun a b => (z.2 a b).symm.trans (t a b)⟩
  by_cases r : Regular p
  · refine ⟨top,by rw [Idem,top_comp],fun a b => ?_⟩
    rw [Kernel,Kernel,top_app,top_app,r.app_inj.eq_iff]
  unfold Regular at r
  push Not at r
  obtain ⟨k,h⟩ := r
  have b : BddAbove (Set.range (width p)) := ⟨k,by rintro _ ⟨n,rfl⟩; exact h n⟩
  obtain ⟨m,e⟩ := Nat.sSup_mem (Set.range_nonempty (width p)) b
  refine ⟨edge (width p m),idem_edge _,fun a c => ?_⟩
  rw [Kernel,Kernel,edge_test]
  refine ⟨fun g => (app_eq_iff _ _ _ m).mp (congrArg (fun t : Point => t.val m) g),?_⟩
  intro t
  apply RealizeLaverLimit.ext
  intro n
  rw [app_eq_iff]
  exact earlier _ _ (by rw [e];exact le_csSup b ⟨n,rfl⟩) t

include D j in
theorem all_cuts (p : Point) : (∃ V, cut D j V = p) ↔ Idem p := by
  refine ⟨by rintro ⟨V,rfl⟩; exact cut_idem D j V,fun e => ?_⟩
  rcases (idempotents p).mp e with rfl|⟨k,rfl⟩
  · exact ⟨_,cut_all D j⟩
  exact ⟨_,cut_prefix D j k⟩

open Filter
attribute [local instance] Ultrafilter.semigroup

def FreeIdem (P : Ultrafilter Stack) :=
  (P : Filter Stack) ≤ cofinite ∧ P * P = P

theorem realize_idem (p : Point) : (∃ P, FreeIdem P ∧ lim P profile = p) ↔ Idem p := by
  rw [idempotents,←stack_spectrum]
  simp only [FreeIdem,and_assoc]

theorem idem_of {P : Ultrafilter Stack} (h : FreeIdem P) : Idem (lim P profile) :=
  (realize_idem _).mp ⟨P,h,rfl⟩

include L

theorem correspondence {P : Ultrafilter Stack} (h : FreeIdem P) :
    (∀ a b, Tests D V C j a b ↔ Experiments D C j P a b) ↔ cut D j V = lim P profile := by
  simp only [classification D j L,observation D j L]
  exact ⟨same_idem (cut_idem D j V) (idem_of h),fun e _ _ => by rw [e]⟩

theorem to_filter :
    ∃ P, FreeIdem P ∧ ∀ a b, Tests D V C j a b ↔ Experiments D C j P a b := by
  obtain ⟨P,h,e⟩ := (realize_idem _).mpr (cut_idem D j V)
  exact ⟨P,h,(correspondence D j L V h).mpr e.symm⟩

theorem to_model (P : Ultrafilter Stack) :
    ∃ V, ∀ a b, Tests D V C j a b ↔ Experiments D C j P a b := by
  obtain ⟨q,⟨h,t⟩,_⟩ := compress (lim P profile)
  obtain ⟨V,rfl⟩ := (all_cuts D j q).mpr h
  exact ⟨V,fun a b => by rw [classification D j L,observation D j L]; exact (t a b).symm⟩

theorem exact_cut {R : Code → Code → Prop} :
    (∃ V, ∀ a b, R a b ↔ Tests D V C j a b) ↔
      (∃ P, FreeIdem P ∧ ∀ a b, R a b ↔ Experiments D C j P a b) := by
  constructor
  · rintro ⟨V,h⟩
    obtain ⟨P,e,t⟩ := to_filter D j L V
    exact ⟨P,e,fun a b => (h a b).trans (t a b)⟩
  rintro ⟨P,_,h⟩
  obtain ⟨V,t⟩ := to_model D j L P
  exact ⟨V,fun a b => (h a b).trans (t a b).symm⟩

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.successive
#print axioms LogicUnity.CrossRepo.RealizeObservers.sees
#print axioms LogicUnity.CrossRepo.RealizeObservers.same_idem
#print axioms LogicUnity.CrossRepo.RealizeObservers.compress
#print axioms LogicUnity.CrossRepo.RealizeObservers.all_cuts
#print axioms LogicUnity.CrossRepo.RealizeObservers.realize_idem
#print axioms LogicUnity.CrossRepo.RealizeObservers.correspondence
#print axioms LogicUnity.CrossRepo.RealizeObservers.to_filter
#print axioms LogicUnity.CrossRepo.RealizeObservers.to_model
#print axioms LogicUnity.CrossRepo.RealizeObservers.exact_cut
