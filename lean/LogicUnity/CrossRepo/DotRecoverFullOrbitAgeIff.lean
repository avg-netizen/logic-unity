import LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Lattice.Fold
namespace LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff
open Function DotRecoverFullFiniteRoundupCore DotRecoverFullOrbitInvariant
variable {K : Type} {α β : Type*} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
variable (S : Core K α) (T : Core K β)

def GraphAgeTransfer (f : K→α→α) (g : K→β→β) : Prop :=
  ∀ (I : Type) [Finite I] (W : List K) (x : I→α),∃ y : I→β,
    (∀ i j,x i<x j↔y i<y j) ∧
    ∀ w∈W,∀ i j,f w (x i)=x j↔g w (y i)=y j

/-- Necessity: finite one-point orbit comparisons are themselves
seen by an unlabelled enlarged graph containing all images.
No distinguished critical point needs to be marked. -/
theorem orbit_agreement_of_age (H : GraphAgeTransfer S.act T.act) : OrbitAgreement S T := by
  classical
  intro x V
  let W := V.map Prod.fst ++ V.map Prod.snd
  let C := {k : K // k∈W}
  letI : Finite C := Set.Finite.to_subtype (List.finite_toSet W)
  let t : Option C→α := fun c=>match c with | none => x | some a => S.act a.val x
  obtain ⟨u,O,G⟩:=H (Option C) W t
  let y := u none
  have image (a : C) : T.act a.val y=u (some a) :=
    (G a.val a.prop none (some a)).mp rfl
  refine ⟨y,?_⟩
  intro p P
  let a : C := ⟨p.1,List.mem_append_left _ (List.mem_map_of_mem P)⟩
  let b : C := ⟨p.2,List.mem_append_right _ (List.mem_map_of_mem P)⟩
  have Q : S.act p.1 x<S.act p.2 x↔T.act p.1 y<T.act p.2 y := by
    change t (some a)<t (some b)↔T.act a.val y<T.act b.val y
    rw [image,image]
    exact O (some a) (some b)
  have R : S.act p.2 x<S.act p.1 x↔T.act p.2 y<T.act p.1 y := by
    change t (some b)<t (some a)↔T.act b.val y<T.act a.val y
    rw [image,image]
    exact O (some b) (some a)
  exact ⟨not_lt.symm.trans ((not_congr R).trans not_lt),Q⟩

/-- The actual lower→original age transfer suffices also for
weak systems with one strict constraint, since their two
outputs may be added to the finite tuple as graph vertices. -/
theorem comparison_transfer {f : K→α→α} {g : K→β→β} (H : GraphAgeTransfer f g)
    {I : Type} [Finite I] (W : List (Edge K I)) (e : Edge K I)
    (X : ∃ x, (∀ w∈W,Weak f x w)∧Strict f x e) :
    ∃ y,(∀ w∈W,Weak g y w)∧Strict g y e := by
  classical
  obtain ⟨x,X,L⟩:=X
  let V := e::W
  let U := V.map Edge.a ++ V.map Edge.b
  let C := {k : K // k∈U}
  letI : Finite C := Set.Finite.to_subtype (List.finite_toSet U)
  letI : Fintype I := Fintype.ofFinite I
  letI : Fintype C := Fintype.ofFinite C
  let J := I×Option C
  letI : Fintype J := inferInstanceAs (Fintype (I×Option C))
  letI : Finite J := Fintype.finite inferInstance
  let t : J→α := fun p=>match p.2 with | none => x p.1 | some a => f a.val (x p.1)
  obtain ⟨u,O,G⟩:=H J U t
  let y (i : I) := u (i,none)
  have image (a : C) (i : I) : g a.val (y i)=u (i,some a) :=
    (G a.val a.prop (i,none) (i,some a)).mp rfl
  have compare (w : Edge K I) (P : w∈V) :
      (Weak f x w↔Weak g y w) ∧ (Strict f x w↔Strict g y w) := by
    let a : C := ⟨w.a,List.mem_append_left _ (List.mem_map_of_mem P)⟩
    let b : C := ⟨w.b,List.mem_append_right _ (List.mem_map_of_mem P)⟩
    unfold Weak Strict
    change (t (w.i,some a)≤t (w.j,some b)↔g a.val (y w.i)≤g b.val (y w.j)) ∧
      (t (w.i,some a)<t (w.j,some b)↔g a.val (y w.i)<g b.val (y w.j))
    rw [image,image]
    exact ⟨not_lt.symm.trans ((not_congr (O (w.j,some b) (w.i,some a))).trans not_lt),
      O (w.i,some a) (w.j,some b)⟩
  exact ⟨y,fun w M=>(compare w (List.mem_cons_of_mem _ M)).1.mp (X w M),(compare e (by simp [V])).2.mp L⟩

/-- A binary merge operation preserves all weak comparisons
and keeps a strict one from either input under the common
weak system. This is realized by ordinal (x+1)*(y+1). -/
structure Pairing (S : Core K α) where
  pair : α→α→α
  left : ∀ y,StrictMono (fun x=>pair x y)
  right : ∀ x,StrictMono (pair x)
  image : ∀ a x y,S.act a (pair x y)=pair (S.act a x) (S.act a y)
namespace Pairing
variable {S} (P : Pairing S) {I : Type}
def merge (x y : I→α) (i : I) := P.pair (x i) (y i)
theorem weak_merge {x y : I→α} {e : Edge K I} (X : Weak S.act x e) (Y : Weak S.act y e) :
    Weak S.act (P.merge x y) e := by
  unfold Weak merge
  rw [P.image,P.image]
  exact ((P.left _).monotone X).trans ((P.right _).monotone Y)
theorem strict_left {x y : I→α} {e : Edge K I} (X : Strict S.act x e) (Y : Weak S.act y e) :
    Strict S.act (P.merge x y) e := by
  unfold Strict merge
  rw [P.image,P.image]
  exact ((P.left _) X).trans_le ((P.right _).monotone Y)
theorem strict_right {x y : I→α} {e : Edge K I} (X : Weak S.act x e) (Y : Strict S.act y e) :
    Strict S.act (P.merge x y) e := by
  unfold Strict merge
  rw [P.image,P.image]
  exact ((P.left _).monotone X).trans_lt ((P.right _) Y)
include P in
theorem superpose (W L : List (Edge K I)) (Sub : ∀ e∈L,e∈W)
    (Base : ∃ x,∀ e∈W,Weak S.act x e)
    (H : ∀ e∈L,∃ x,(∀ d∈W,Weak S.act x d)∧Strict S.act x e) :
    ∃ x,(∀ e∈W,Weak S.act x e)∧∀ e∈L,Strict S.act x e := by
  induction L with
  | nil =>
    obtain ⟨x,X⟩:=Base
    exact ⟨x,X,by simp⟩
  | cons e l IH =>
    obtain ⟨x,X,A⟩:=IH (fun d D=>Sub d (List.mem_cons_of_mem _ D)) (fun d D=>H d (List.mem_cons_of_mem _ D))
    obtain ⟨y,Y,B⟩:=H e (by simp)
    refine ⟨P.merge x y,fun d D=>P.weak_merge (X d D) (Y d D),?_⟩
    intro d D
    rcases List.mem_cons.mp D with rfl|D
    · exact P.strict_right (X d (Sub d (by simp))) B
    · exact P.strict_left (A d D) (Y d (Sub d (List.mem_cons_of_mem _ D)))
end Pairing

def flip {I : Type} (w : Edge K I) : Edge K I := ⟨w.b,w.j,w.a,w.i⟩
noncomputable def orient {I : Type} (x : I→α) (w : Edge K I) : Edge K I := by
  classical exact if Weak S.act x w then w else flip w
noncomputable def weakList {I : Type} (x : I→α) (V : List (Edge K I)) : List (Edge K I) :=
  (V++V.map flip).map (orient S x)
noncomputable def strictList {I : Type} (x : I→α) (V : List (Edge K I)) : List (Edge K I) := by
  classical exact (weakList S x V).filter (fun w=>decide (Strict S.act x w))
theorem source_weak {I : Type} (x : I→α) (V : List (Edge K I)) : ∀ w∈weakList S x V,Weak S.act x w := by
  classical
  intro w H
  obtain ⟨v,V',rfl⟩:=List.mem_map.mp H
  unfold orient
  split
  · assumption
  · exact le_of_not_ge (by assumption)
theorem source_strict {I : Type} (x : I→α) (V : List (Edge K I)) :
    ∀ w∈strictList S x V,Strict S.act x w := by
  classical
  intro w H
  unfold strictList at H
  have A := (List.mem_filter.mp H).2
  simpa only [decide_eq_true_eq] using A
theorem strict_subset {I : Type} (x : I→α) (V : List (Edge K I)) :
    ∀ w∈strictList S x V,w∈weakList S x V := by
  classical
  intro w H
  exact (List.mem_filter.mp H).1

theorem compare_of_constraints {I : Type} (x : I→α) (y : I→β) (V : List (Edge K I))
    (W : ∀ w∈weakList S x V,Weak T.act y w)
    (L : ∀ w∈strictList S x V,Strict T.act y w) :
    ∀ e∈V,(Weak S.act x e↔Weak T.act y e)∧(Strict S.act x e↔Strict T.act y e) := by
  classical
  have H (e : Edge K I) (E : orient S x e∈weakList S x V) :
      Weak S.act x e↔Weak T.act y e := by
    by_cases P : Weak S.act x e
    · have Q : orient S x e=e := by simp [orient,P]
      exact iff_of_true P (W _ (Q▸E))
    · have Q : orient S x e=flip e := by simp [orient,P]
      have F : Strict S.act x (flip e) := lt_of_not_ge P
      have G : flip e∈strictList S x V := List.mem_filter.mpr ⟨Q▸E,decide_eq_true F⟩
      exact iff_of_false P (not_le_of_gt (L _ G))
  intro e E
  have A : orient S x e∈weakList S x V := List.mem_map.mpr ⟨e,List.mem_append_left _ E,rfl⟩
  have B : orient S x (flip e)∈weakList S x V :=
    List.mem_map.mpr ⟨flip e,List.mem_append_right _ (List.mem_map_of_mem E),rfl⟩
  refine ⟨H e A,?_⟩
  have Q := not_congr (H (flip e) B)
  simpa only [Weak,Strict,flip,not_le] using Q

variable (Comp : S.comp=T.comp) (App : S.app=T.app) (One : S.one=T.one)

include Comp App One in
/-- EXACT iff: the finite unlabelled graph age is equivalent
to the finite one-point forward-order age, under independently
verified local action interfaces, fixed/moving dichotomy,
lower-age lift, and elementary pairing. All named bounds and
all infinite profile/path quantification have disappeared. -/
theorem orbit_age_iff
    (N : ℕ→α) (M : ℕ→β) (index : K→ℕ→ℕ)
    (SN : ∀ a n,S.act a (N n)=N (index a n))
    (TN : ∀ a n,T.act a (M n)=M (index a n))
    (NM : StrictMono N) (MM : StrictMono M)
    (Cof : ∀ x,∃ n,x<N n)
    (Dichotomy : ∀ x : α,(∀ a,S.act a x=x)∨∀ c : α,∃ a,c≤S.act a x)
    (Fixed : ∃ y : β,(∀ a,T.act a y=y)∧∀ n,y<M n)
    (Lower : GraphAgeTransfer T.lower T.act) (Pair : Pairing T) :
    GraphAgeTransfer S.act T.act↔OrbitAgreement S T := by
  classical
  constructor
  · exact orbit_agreement_of_age S T
  · intro Agree I FI W x
    letI : Fintype I := Fintype.ofFinite I
    let V : List (Edge K I) :=
      (Finset.univ.toList.flatMap fun i=>Finset.univ.toList.map fun j=>⟨S.one,i,S.one,j⟩)++
      (W.flatMap fun a=>Finset.univ.toList.flatMap fun i=>Finset.univ.toList.map fun j=>⟨a,i,S.one,j⟩)
    let Q := weakList S x V
    let L := strictList S x V
    have Fix := Fixed
    obtain ⟨t,FT,_⟩:=Fix
    have TId (z : β) : T.act S.one z=z := by rw [One,T.act_id]
    have Base : ∃ y : I→β,∀ w∈Q,Weak T.act y w :=
      ⟨fun _=>t,fun w _=>by unfold Weak;rw [FT,FT]⟩
    have Bound : ∃ c,∀ i,x i≤c := by
      choose n H using fun i=>Cof (x i)
      exact ⟨N (Finset.univ.sup n),fun i=>(H i).le.trans (NM.monotone (Finset.le_sup (f:=n) (Finset.mem_univ i)))⟩
    have Witness (e : Edge K I) (E : e∈L) :
        ∃ y : I→β,(∀ w∈Q,Weak T.act y w)∧Strict T.act y e := by
      apply comparison_transfer Lower Q e
      exact orbit_weak_strict_transfer S T Comp App Agree N M index SN TN NM MM Cof Dichotomy Fixed Q e x
        (source_weak S x V) (source_strict S x V e E) Bound
    obtain ⟨y,Y,Z⟩:=Pair.superpose Q L (strict_subset S x V) Base Witness
    have A := compare_of_constraints S T x y V Y Z
    refine ⟨y,?_ ,?_⟩
    · intro i j
      have H : (⟨S.one,i,S.one,j⟩ : Edge K I)∈V := by
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
      have P := (A _ H).2
      unfold Strict at P
      simpa only [S.act_id,TId] using P
    · intro w wW i j
      have H : (⟨w,i,S.one,j⟩ : Edge K I)∈V := by
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨w,wW,List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩⟩
      obtain ⟨P,Q⟩:=A _ H
      unfold Weak at P
      unfold Strict at Q
      simp only [S.act_id,TId] at P Q
      constructor
      · intro E
        exact le_antisymm (P.mp E.le) (le_of_not_gt (fun H=> (Q.mpr H).ne E))
      · intro E
        exact le_antisymm (P.mpr E.le) (le_of_not_gt (fun H=> (Q.mp H).ne E))

#print axioms orbit_agreement_of_age
#print axioms comparison_transfer
#print axioms orbit_age_iff
end LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff

