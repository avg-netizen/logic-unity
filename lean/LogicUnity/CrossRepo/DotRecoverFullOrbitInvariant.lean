import LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
namespace LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant
open Function DotRecoverFullFiniteRoundupCore
variable {K : Type} {α β : Type*} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
variable (S : Core K α) (T : Core K β)

/-- Only finitely many ordinary forward comparisons of ONE
free point. No named parameters at all. -/
def OrbitAgreement : Prop :=
  ∀ (x : α) (V : List (K×K)),∃ y : β,∀ p∈V,
    (S.act p.1 x≤S.act p.2 x↔T.act p.1 y≤T.act p.2 y) ∧
    (S.act p.1 x<S.act p.2 x↔T.act p.1 y<T.act p.2 y)

def foldCap (k : K) (p : Probe K) : K×K :=
  (if p.aSeed then S.comp p.a k else p.a,
   if p.bSeed then S.comp p.b k else p.b)

theorem fold_weak (k : K) (p : Probe K) (x : α) :
    p.weak S x (S.act k x)↔S.act (foldCap S k p).1 x≤S.act (foldCap S k p).2 x := by
  unfold Probe.weak foldCap
  cases p.aSeed <;> cases p.bSeed <;> simp [S.act_comp]
theorem fold_strict (k : K) (p : Probe K) (x : α) :
    p.strict S x (S.act k x)↔S.act (foldCap S k p).1 x<S.act (foldCap S k p).2 x := by
  unfold Probe.strict foldCap
  cases p.aSeed <;> cases p.bSeed <;> simp [S.act_comp]

variable (Comp : S.comp=T.comp) (App : S.app=T.app)
include Comp in
theorem foldCap_eq (k : K) (p : Probe K) : foldCap S k p=foldCap T k p := by simp [foldCap,Comp]

include Comp App in
/-- Cofinality of a moving point's own forward orbit lets
the cap be folded into the one free point's code syntax. -/
theorem moving_transfer {I : Type} (Agree : OrbitAgreement S T)
    (W : List (Edge K I)) (e : Edge K I) (x : I→α)
    (X : ∀ w∈W,Weak S.act x w) (L : Strict S.act x e)
    (k : K) (B : ∀ i,x i≤S.act k (x e.i)) :
    ∃ y : I→β,(∀ w∈W,Weak T.lower y w)∧Strict T.lower y e := by
  apply local_weak_strict_transfer S T Comp App W e x X L (S.act k (x e.i)) B
  intro V
  obtain ⟨y,Y⟩:=Agree (x e.i) (V.map (foldCap S k))
  refine ⟨y,T.act k y,?_⟩
  intro p H
  have Q := Y _ (List.mem_map_of_mem H)
  rw [fold_weak S,fold_weak T,fold_strict S,fold_strict T,←foldCap_eq S T Comp]
  exact Q

/-- Fixed points below a common named cap require no free
point profile matching at all: both variables' images are
either the fixed point or named cap images, with common
name orders and a strict fixed-point/upper-cap gap. -/
theorem fixed_match (N : ℕ→α) (M : ℕ→β) (index : K→ℕ→ℕ)
    (SN : ∀ a n,S.act a (N n)=N (index a n))
    (TN : ∀ a n,T.act a (M n)=M (index a n))
    (NM : StrictMono N) (MM : StrictMono M)
    (x : α) (y : β) (XF : ∀ a,S.act a x=x) (YF : ∀ a,T.act a y=y)
    (n : ℕ) (XL : x<N n) (YL : y<M n) (p : Probe K) :
    (p.weak S x (N n)↔p.weak T y (M n)) ∧
    (p.strict S x (N n)↔p.strict T y (M n)) := by
  have A (a : K) : x<S.act a (N n) := XL.trans_le ((S.act_strict a).le_apply)
  have B (a : K) : y<T.act a (M n) := YL.trans_le ((T.act_strict a).le_apply)
  unfold Probe.weak Probe.strict
  cases p.aSeed <;> cases p.bSeed
  · simp [XF,YF]
  · simp [XF,YF,(A p.b).le,A p.b,(B p.b).le,B p.b]
  · simp [XF,YF,(A p.a).not_ge,(A p.a).not_gt,(B p.a).not_ge,(B p.a).not_gt]
  · simp [SN,TN,NM.le_iff_le,MM.le_iff_le,NM.lt_iff_lt,MM.lt_iff_lt]

include Comp App in
/-- This is the key dichotomy of actual cofinal movers:
every point is either fixed by all words, or its orbit is
cofinal. The fixed case uses only named critical order. -/
theorem orbit_weak_strict_transfer {I : Type} (Agree : OrbitAgreement S T)
    (N : ℕ→α) (M : ℕ→β) (index : K→ℕ→ℕ)
    (SN : ∀ a n,S.act a (N n)=N (index a n))
    (TN : ∀ a n,T.act a (M n)=M (index a n))
    (NM : StrictMono N) (MM : StrictMono M)
    (Cof : ∀ x,∃ n,x<N n)
    (Dichotomy : ∀ x : α,(∀ a,S.act a x=x)∨∀ c : α,∃ a,c≤S.act a x)
    (Fixed : ∃ y : β,(∀ a,T.act a y=y)∧∀ n,y<M n)
    (W : List (Edge K I)) (e : Edge K I) (x : I→α)
    (X : ∀ w∈W,Weak S.act x w) (L : Strict S.act x e)
    (B : ∃ c,∀ i,x i≤c) :
    ∃ y : I→β,(∀ w∈W,Weak T.lower y w)∧Strict T.lower y e := by
  obtain ⟨c,B⟩:=B
  rcases Dichotomy (x e.i) with D|D
  · obtain ⟨n,Nc⟩:=Cof c
    obtain ⟨y,Y,LY⟩:=Fixed
    apply local_weak_strict_transfer S T Comp App W e x X L (N n) (fun i=>(B i).trans Nc.le)
    intro V
    exact ⟨y,M n,fun p _=>fixed_match S T N M index SN TN NM MM (x e.i) y D Y n
      ((B e.i).trans_lt Nc) (LY n) p⟩
  · obtain ⟨k,Kc⟩:=D c
    exact moving_transfer S T Comp App Agree W e x X L k (fun i=>(B i).trans Kc)

#print axioms moving_transfer
#print axioms fixed_match
#print axioms orbit_weak_strict_transfer
end LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant

