import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirTheta

/-!
# The iterates are iterated ultrapowers, δ a closed limit of closed ordinals

`iter_isIter`, `iter_iterOf`: **the structures `dS` along the initial parts of a linear order are an iterated ultrapower of (L_δ[V], ∈, V) in the
sense of `IsIter`**: ultrapowers by the predicate at successors, formed inside the structure before, and direct limits at limits. By `IterOf.unique` each
iterated ultrapower along a well-order is isomorphic to `dS`.
`ultrapower_theta`, `compare_theta`: so the theorems of `DirTheta` hold for each iterated ultrapower of length θ.
`exists_not_ample`: a normal measure on κ gives, above each ordinal, a δ that is not an epsilon number and for which all this applies.

The proofs of the successor step and of the last coordinate follow `CoitStepSec`, `CoitStepSucc` and `CoitStepIter`; the functions are now sets of
L_δ[V] and not sets of numbers.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
namespace Dir
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Functions
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n : ℕ} (hL : Lims (typeLT A))
include hL

theorem kap_lev : (place c).toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (typein_lt_type _ c)

theorem sfun_tupl (n : ℕ) : SFun V fun s : Fin n → Iio c => otup (pl c s) := by
  obtain ⟨b, b1, b2, b3⟩ := hL _ (typein_lt_type _ c)
  exact (FB.tup (hb := b1) b3).sfun b3 b2 (hL.limit (pos_type c))

/-- **Separation.** -/
theorem sep_fun {k : ℕ} {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {B : (Fin n → Iio c) → ZFSet.{u}} (hB : SFun V B)
    {R : ∀ S : Str.{u+1}, (Fin (k+1) → S.M) → Prop} (hR : Bd (k+1) R) :
    ∃ g : (Fin n → Iio c) → ZFSet.{u}, SFun V g ∧ ∀ s z, z ∈ g s ↔ z ∈ B s ∧ R (ZV V) (Fin.snoc (fun i => F i s) z : Fin (k+1) → ZFSet.{u}) := by
  let F' : Fin (k+1) → (Fin n → Iio c) → ZFSet.{u} := Fin.snoc F B
  have fc (i : Fin k) : F' i.castSucc = F i := Fin.snoc_castSucc ..
  have fl : F' (Fin.last k) = B := Fin.snoc_last ..
  have hF' : ∀ i, SFun V (F' i) := by
    refine Fin.lastCases ?_ fun i => ?_
    · rw [fl]; exact hB
    · rw [fc]; exact hF i
  obtain ⟨d, -, d2, -, hb, hd⟩ := fb_all hL hF' (pos_type c)
  have LE := hL.limit (pos_type c)
  have hd : ∀ i s, F' i s ∈ Lev V d := fun i => (hd i).1
  have t := lev_transitive (V := V) d
  have mB (s) : B s ∈ Lev V d := by have := hd (Fin.last k) s; rwa [fl] at this
  have mF (i) (s) : F i s ∈ Lev V d := by have := hd (Fin.castSucc i) s; rwa [fc] at this
  have ex (s) : ∃ y ∈ Lev V (Order.succ d), ∀ z, z ∈ y ↔ z ∈ B s ∧ R (ZV V) (Fin.snoc (fun i => F i s) z : Fin (k+1) → ZFSet.{u}) := by
    have hP : Dl V (Lev V d) 1 fun v => (v 0).1 ∈ B s ∧ R (ZV V) (Fin.snoc (fun i => F i s) (v 0).1 : Fin (k+1) → ZFSet.{u}) := by
      refine (Dl.memc (mB s) 0).and ?_
      refine (Df.fixN (n := 1) (k := k) (R := fun v => R (ZV V) (Fin.snoc (fun i => (v (Fin.natAdd 1 i)).1) (v (Fin.castAdd k 0)).1 : Fin (k+1) → ZFSet.{u}))
        ?_ fun i => ⟨F i s, mF i s⟩).congr fun v => ?_
      · refine ((hR.dl (V := V) d).rename (Fin.snoc (fun i => Fin.natAdd 1 i) (Fin.castAdd k 0) : Fin (k+1) → Fin (1+k))).congr
          fun v => iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last, Function.comp_apply]
        · simp only [Fin.snoc_castSucc, Function.comp_apply]
      · simp only [Fin.append_left, Fin.append_right]
    obtain ⟨y, hy, ky⟩ := Dl.cut (Q := fun z => z ∈ B s ∧ R (ZV V) (Fin.snoc (fun i => F i s) z : Fin (k+1) → ZFSet.{u})) hP
    exact ⟨y, hy, fun z => (ky z).trans ⟨fun h => h.2, fun h => ⟨t _ (mB s) _ h.1, h⟩⟩⟩
  choose g hg kg using ex
  refine ⟨g, ?_, kg⟩
  let R1 (S : Str.{u+1}) (x : Fin (k+2) → S.M) (y : S.M) : Prop := R S (Fin.snoc (fun i => x i.castSucc.castSucc) y : Fin (k+1) → S.M)
  have hQ : Bd.{u+1} (k+2) fun S x => (∀ z, S.E z (x (Fin.last _)) → S.E z (x (Fin.last k).castSucc) ∧ R1 S x z) ∧
    ∀ z, S.E z (x (Fin.last k).castSucc) → R1 S x z → S.E z (x (Fin.last _)) := by
    refine Bd.and (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.and (Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨(Fin.last k).castSucc.castSucc, fun _ _ => rfl⟩)
      (hR.sub_snoc (fun i => ⟨i.castSucc.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩)))
      (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.imp (hR.sub_snoc (fun i => ⟨i.castSucc.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩)
        (Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨(Fin.last (k+1)).castSucc, fun _ _ => rfl⟩)))
  refine sfun_of hL hF' (LE.succ_lt d2) hg (Q := fun _ x => (∀ z, z ∈ x (Fin.last _) → z ∈ x (Fin.last k).castSucc ∧ R1 (ZV V) x z) ∧
    ∀ z, z ∈ x (Fin.last k).castSucc → R1 (ZV V) x z → z ∈ x (Fin.last _)) (fun b _ _ => hQ.dl b) fun b _ _ s y _ => ?_
  · let x : Fin (k+2) → ZFSet.{u} := Fin.snoc (fun i => F' i s) y
    have xl : x (Fin.last _) = y := Fin.snoc_last ..
    have xB : x (Fin.last k).castSucc = B s := by simp only [x, Fin.snoc_castSucc, fl]
    have xR (z : ZFSet.{u}) : R1 (ZV V) x z ↔ R (ZV V) (Fin.snoc (fun i => F i s) z : Fin (k+1) → ZFSet.{u}) := by
      refine iff_of_eq (congrArg (R (ZV V)) (congrArg (fun w => (Fin.snoc w z : Fin (k+1) → ZFSet.{u})) (funext fun i => ?_)))
      simp only [x, Fin.snoc_castSucc, fc]
    change (∀ z, z ∈ x (Fin.last _) → z ∈ x (Fin.last k).castSucc ∧ R1 (ZV V) x z) ∧ (∀ z, z ∈ x (Fin.last k).castSucc → R1 (ZV V) x z → z ∈ x (Fin.last _)) ↔ _
    rw [xl, xB]
    constructor
    · rintro ⟨h1, h2⟩
      ext z
      rw [kg]
      exact ⟨fun h => ⟨(h1 z h).1, (xR z).mp (h1 z h).2⟩, fun h => h2 z h.1 ((xR z).mpr h.2)⟩
    · rintro rfl
      exact ⟨fun z h => ⟨((kg s z).mp h).1, (xR z).mpr ((kg s z).mp h).2⟩, fun z h h' => (kg s z).mpr ⟨h, (xR z).mp h'⟩⟩

/-- **The graph in the last coordinate.** -/
theorem graph_fun {f : (Fin (n+1) → Iio c) → ZFSet.{u}} (hf : SFun V f) : ∃ g : (Fin n → Iio c) → ZFSet.{u}, SFun V g ∧
    ∀ t z, z ∈ g t ↔ ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (f (sn t x)) := by
  obtain ⟨Y, hY, kY⟩ := id hf
  cases n with
  | zero =>
    refine ⟨fun _ => Y, sfun_cst hL hY, fun t z => (kY z).trans ⟨fun ⟨s, e⟩ => ⟨s 0, ?_⟩, fun ⟨x, e⟩ => ⟨sn t x, e⟩⟩⟩
    have : sn t (s 0) = s := funext fun i => Fin.lastCases (motive := fun i => sn t (s 0) i = s i) (Fin.snoc_last ..) (fun i => i.elim0) i
    rw [e, this]; rfl
  | succ n =>
    have LE := hL.limit (pos_type c)
    obtain ⟨d₀, h0, mY⟩ := lev_lt LE hY
    obtain ⟨d, h1, h2, lim⟩ := hL _ (max_lt h0 (typein_lt_type _ c))
    have hcd : place c < d := (le_max_right _ _).trans_lt h1
    have mY : Y ∈ Lev V d := lev_mono ((le_max_left _ _).trans h1.le) mY
    have t := lev_transitive (V := V) d
    obtain ⟨B, hB, kB⟩ := Dl.cut (V := V) (a := d) (Q := fun _ => True) (Df.false.not.congr fun _ => by simp)
    have hB' : B ∈ Lev V (typeLT A) := lev_mono (LE.succ_lt h2).le hB
    have hF : ∀ i, SFun V ((![fun _ => Y, fun _ => (place c).toZFSet, fun s => otup (pl c s)] : Fin 3 → (Fin (n+1) → Iio c) → ZFSet.{u}) i) := by
      intro i
      match i with
      | 0 => exact sfun_cst hL hY
      | 1 => exact sfun_cst hL (kap_lev hL)
      | 2 => exact sfun_tupl hL (n+1)
    obtain ⟨g, hg, kg⟩ := sep_fun hL hF (sfun_cst hL hB') (R := fun S x => ∃ y, S.E y (x 1) ∧ S.So (x 0) fun q w => S.Pr q (x 2) y ∧ S.Pr (x 3) y w) (by
      refine Bd.ex ⟨1, fun _ _ => rfl⟩ (bd_so ⟨0, fun _ _ => rfl⟩ (Bd.and ?_ ?_))
      · exact bd_pr ⟨Fin.natAdd 5 (2 : Fin 4), fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩
      · exact bd_pr ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩ ⟨Fin.natAdd 5 (3 : Fin 4), fun _ _ => rfl⟩)
    refine ⟨g, hg, fun s z => (kg s z).trans ?_⟩
    change z ∈ B ∧ (∃ y, y ∈ (place c).toZFSet ∧ (ZV V).So Y fun q w => (ZV V).Pr q (otup (pl c s)) y ∧ (ZV V).Pr z y w) ↔ _
    have tup (x : Iio c) : otup (pl c (sn s x)) = ZFSet.pair (otup (pl c s)) (place x.1).toZFSet := by
      have e1 : pl c (sn s x) = Fin.snoc (pl c s) (place x.1) := by
        funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [pl]
      rw [e1]
      refine (rfl : otup (Fin.snoc (pl c s) (place x.1) : Fin (n+2) → Ordinal.{u}) = ZFSet.pair (ztup (n := n+1) (Fin.init fun i =>
        ((Fin.snoc (pl c s) (place x.1) : Fin (n+2) → Ordinal.{u}) i).toZFSet)) _).trans ?_
      refine congrArg₂ ZFSet.pair (congrArg ztup (funext fun i => ?_)) ?_
      · simp [Fin.init]
      · simp
    constructor
    · rintro ⟨-, y, hy, h⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp hy
      obtain ⟨q, w, h1, h2, h3⟩ := Str.so_iff.mp h
      obtain ⟨s', e⟩ := (kY _).mp (vlZ.mp h1)
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
      rw [show q = _ from prZ.mp h2, ← tup] at e1
      have : sn s x = s' := funext fun j => Subtype.ext (place_inj (congrFun (otup_inj e1) j))
      exact ⟨x, by rw [show z = _ from prZ.mp h3, e2, this]⟩
    · rintro ⟨x, rfl⟩
      have h1 := (kY _).mpr ⟨sn s x, rfl⟩
      refine ⟨(kB _).mpr ⟨pair_lim lim (place_lev hcd x) (right_mem t (t _ mY _ h1)), trivial⟩, _, mem_kap.mpr ⟨x, rfl⟩, Str.so_iff.mpr ⟨_, _, vlZ.mpr h1, ?_, prZ.mpr rfl⟩⟩
      exact prZ.mpr (tup x)

end Functions

section Step
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- κ and the points κ_i. -/
noncomputable def kap (I : Type u) [LinearOrder I] : DIter hE.lims H I := cst hE H I (kp V c)
noncomputable def pt (i : I) : DIter hE.lims H I := cl hE.lims H ⟨fun s => (place (s i).1).toZFSet, pt_mem_name hE.lims i⟩
theorem pt_kap (i : I) : mem hE.lims H I (pt hE H i) (kap hE H I) := ae_of_forall _ fun s => zmem.mpr (place_lt.mpr (s i).2)
include hE in
theorem kname_mem (I : Type u) [LinearOrder I] : (fun _ => (place c).toZFSet) ∈ SName c V I := cst_mem_name hE.lims (kp V c).2
noncomputable def kname (I : Type u) [LinearOrder I] : SName c V I := ⟨fun _ => (place c).toZFSet, kname_mem hE I⟩

include hE in
/-- Increasing coordinates are enough. -/
theorem incr {F : (I → Iio c) → ZFSet.{u}} (h : F ∈ SName c V I) :
    ∃ (n : ℕ) (f : (Fin n → Iio c) → ZFSet.{u}) (a : Fin n → I), StrictMono a ∧ SFun V f ∧ F = fun s => f (s ∘ a) := by
  classical
  obtain ⟨n, f, a, hf, rfl⟩ := h
  let K := Finset.univ.image a
  let b := K.orderEmbOfFin rfl
  have ex (j : Fin n) : ∃ k, b k = a j := by
    have : a j ∈ Set.range b := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem a (Finset.mem_univ j)
    exact this
  choose ρ hρ using ex
  refine ⟨K.card, fun s => f (s ∘ ρ), b, b.strictMono, hf.re hE.lims ρ, ?_⟩
  funext s
  exact congrArg f (funext fun j => (congrArg s (hρ j)).symm)

section Maps
variable {σ : I → J} (hσ : StrictMono σ)
theorem map_bd {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (x : Fin n → DIter hE.lims H I) :
    Q (dS hE.lims H J) (fun i => map hE H hσ (x i)) ↔ Q (dS hE.lims H I) x := by
  obtain ⟨φ, e⟩ := hQ
  rw [e, map_sat, ← e]
theorem map_mem (x y : DIter hE.lims H I) : mem hE.lims H J (map hE H hσ x) (map hE H hσ y) ↔ mem hE.lims H I x y :=
  (map_sat hE H hσ (.mem 0 1 : Fm 2) ![x, y])
theorem map_big (x : DIter hE.lims H I) : big hE.lims H J (map hE H hσ x) ↔ big hE.lims H I x :=
  (map_sat hE H hσ (.big 0 : Fm 1) ![x])
theorem map_inj : Function.Injective (map hE H hσ) := fun x y e => (map_sat hE H hσ (.eq 0 1 : Fm 2) ![x, y]).mp e
end Maps

section LastC
variable {σ : I → J} (hσ : StrictMono σ) {l : J} (hl : ∀ i, σ i < l)
include hl

/-- **The last coordinate.** -/
theorem last_large {n : ℕ} (φ : Fm (n+1)) (p : Fin n → DIter hE.lims H I) :
    φ.Sat (dS hE.lims H J) (Fin.snoc (fun i => map hE H hσ (p i)) (pt hE H l) : Fin (n+1) → DIter hE.lims H J) ↔
      (dS hE.lims H I).Large (kap hE H I) fun x => φ.Sat (dS hE.lims H I) (Fin.snoc p x : Fin (n+1) → DIter hE.lims H I) := by
  let M := dm hE.lims H
  choose F hF using fun i => exists_cl (p i)
  obtain rfl : (fun i => cl hE.lims H (F i)) = p := funext hF
  obtain ⟨k, a, f, hf, e⟩ := common hE.lims F
  -- the relation on κ^{k+1}
  let R : Set (Fin (k+1) → Iio c) := {t | φ.Sat (ZV V) (Fin.snoc (fun i => f i (t ∘ Fin.castSucc)) (place (t (Fin.last k)).1).toZFSet : Fin (n+1) → ZFSet.{u})}
  have hR : R ∈ M.rel (k+1) := by
    have h1 : ∀ i, SFun V ((Fin.snoc (fun i t => f i (t ∘ Fin.castSucc)) (fun t => (place (t (Fin.last k)).1).toZFSet) : Fin (n+1) → (Fin (k+1) → Iio c) → ZFSet.{u}) i) := by
      refine Fin.lastCases ?_ fun i => ?_
      · rw [Fin.snoc_last]; exact sfun_co hE.lims _
      · rw [Fin.snoc_castSucc]; exact (hf i).re hE.lims _
    have h2 := rl_of hE.lims h1 (Q := φ.Sat (ZV V)) fun b => φ.dl b
    refine cast (congrArg (RL V) (Set.ext fun t => ?_)) h2
    refine iff_of_eq (congrArg (φ.Sat (ZV V)) (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  have inR (t : Fin k → Iio c) (x : Iio c) : sn t x ∈ R ↔ φ.Sat (ZV V) (Fin.snoc (fun i => f i t) (place x.1).toZFSet : Fin (n+1) → ZFSet.{u}) := by
    have e1 : sn t x ∘ Fin.castSucc = t := funext fun i => Fin.snoc_castSucc (α := fun _ => Iio c) x t i
    have e2 : sn t x (Fin.last k) = x := Fin.snoc_last ..
    change φ.Sat (ZV V) (Fin.snoc (fun i => f i (sn t x ∘ Fin.castSucc)) (place (sn t x (Fin.last k)).1).toZFSet : Fin (n+1) → ZFSet.{u}) ↔ _
    rw [e1, e2]
  -- the left side
  have left : φ.Sat (dS hE.lims H J) (Fin.snoc (fun i => map hE H hσ (cl hE.lims H (F i))) (pt hE H l) : Fin (n+1) → DIter hE.lims H J) ↔
      M.ae {s : I → Iio c | {x | sn (s ∘ a) x ∈ R} ∈ M.D} := by
    let pt : SName c V J := ⟨fun s => (place (s l).1).toZFSet, 1, _, fun _ => l, sfun_co hE.lims 0, rfl⟩
    have e1 : (Fin.snoc (fun i => map hE H hσ (cl hE.lims H (F i))) (Dir.pt hE H l) : Fin (n+1) → DIter hE.lims H J) =
        fun i => cl hE.lims H ((Fin.snoc (fun i => sname σ (F i)) pt : Fin (n+1) → SName c V J) i) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]; rfl
      · simp only [Fin.snoc_castSucc]; rfl
    rw [e1, los hE H]
    have e2 : {s : J → Iio c | φ.Sat (ZV V) fun i => ((Fin.snoc (fun i => sname σ (F i)) pt : Fin (n+1) → SName c V J) i).1 s} =
        {s : J → Iio c | sn (s ∘ (σ ∘ a)) (s l) ∈ R} := by
      ext s
      rw [mem_setOf_eq, mem_setOf_eq, inR]
      refine iff_of_eq (congrArg (φ.Sat (ZV V)) (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]; rfl
      · simp only [Fin.snoc_castSucc]
        exact congrFun (e i) (s ∘ σ)
    rw [e2]
    exact (M.ae_last hR (a := σ ∘ a) (i := l) fun i => hl _).trans (M.ae_map_iff hσ (T := {s : I → Iio c | {x | sn (s ∘ a) x ∈ R} ∈ M.D}) ⟨k, _, a, M.amen hR, rfl⟩)
  -- the element {x : φ}
  obtain ⟨g, hg, kg⟩ := sep_fun hE.lims hf (sfun_cst hE.lims (kap_lev hE.lims)) (R := fun S x => φ.Sat S x) ⟨φ, fun _ _ => Iff.rfl⟩
  let U : SName c V I := ⟨fun s => g (s ∘ a), k, g, a, hg, rfl⟩
  let kn : SName c V I := ⟨fun _ => (place c).toZFSet, 0, fun _ => (place c).toZFSet, Fin.elim0, sfun_cst hE.lims (kap_lev hE.lims), rfl⟩
  have fs (s : I → Iio c) : (fun i => (F i).1 s) = fun i => f i (s ∘ a) := funext fun i => congrFun (e i) s
  have big (s : I → Iio c) : {x | sn (s ∘ a) x ∈ R} ∈ M.D ↔ U.1 s ∈ V := by
    refine (mem_dfil hE.lims H (RL.sec hE.lims hR (s ∘ a))).trans (iff_of_eq (congrArg (· ∈ V) (ZFSet.ext fun z => ?_)))
    rw [mem_zs]
    refine Iff.trans ?_ (kg _ z).symm
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_kap.mpr ⟨x, rfl⟩, (inR _ _).mp hx⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp h1
      exact ⟨x, (inR _ _).mpr h2, rfl⟩
  -- the sentence "u = {x ∈ K : φ}"
  let Q (S : Str.{u+1}) (x : Fin (n+2) → S.M) : Prop := (∀ z, S.E z (x (Fin.last _)) → S.E z (x (Fin.last n).castSucc) ∧ φ.Sat S (Fin.snoc (fun i => x i.castSucc.castSucc) z)) ∧
    ∀ z, S.E z (x (Fin.last n).castSucc) → φ.Sat S (Fin.snoc (fun i => x i.castSucc.castSucc) z) → S.E z (x (Fin.last _))
  have hφ : Bd.{u+1} (n+1) fun S x => φ.Sat S x := ⟨φ, fun _ _ => Iff.rfl⟩
  have hQ : Bd (n+2) Q := by
    refine Bd.and (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.and (Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨(Fin.last n).castSucc.castSucc, fun _ _ => rfl⟩)
      (hφ.sub_snoc (fun i => ⟨i.castSucc.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩)))
      (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.imp (hφ.sub_snoc (fun i => ⟨i.castSucc.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩)
        (Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨(Fin.last (n+1)).castSucc, fun _ _ => rfl⟩)))
  have set_iff (W : SName c V I) : (∀ x, mem hE.lims H I x (cl hE.lims H W) ↔ mem hE.lims H I x (kap hE H I) ∧
      φ.Sat (dS hE.lims H I) (Fin.snoc (fun i => cl hE.lims H (F i)) x : Fin (n+1) → DIter hE.lims H I)) ↔ Lg hE.lims H I {s | W.1 s = U.1 s} := by
    have h1 := los_bd hE H hQ (Fin.snoc (Fin.snoc F kn : Fin (n+1) → SName c V I) W : Fin (n+2) → SName c V I)
    simp only [Q, Fin.snoc_last, Fin.snoc_castSucc] at h1
    refine Iff.trans ⟨fun h => ⟨fun z hz => (h z).mp hz, fun z hz hz' => (h z).mpr ⟨hz, hz'⟩⟩, fun h z => ⟨h.1 z, fun hz => h.2 z hz.1 hz.2⟩⟩ (h1.trans ?_)
    refine iff_of_eq (congrArg (Lg hE.lims H I) ?_)
    ext s
    rw [mem_setOf_eq, mem_setOf_eq, fs]
    constructor
    · rintro ⟨h2, h3⟩
      ext z
      rw [show U.1 s = g (s ∘ a) from rfl, kg]
      exact ⟨h2 z, fun hz => h3 z hz.1 hz.2⟩
    · intro h2
      rw [h2]
      exact ⟨fun z hz => (kg _ z).mp hz, fun z hz hz' => (kg _ z).mpr ⟨hz, hz'⟩⟩
  rw [left]
  simp only [big]
  constructor
  · intro h
    exact ⟨cl hE.lims H U, (set_iff U).mpr (ae_of_forall _ fun _ => rfl), h⟩
  · rintro ⟨w, h1, h2⟩
    obtain ⟨W, rfl⟩ := exists_cl w
    have h2 : Lg hE.lims H I {s | W.1 s ∈ V} := h2
    refine AE.mono (AE.inter h2 ((set_iff W).mp h1)) fun s hs => ?_
    have e1 : W.1 s = U.1 s := hs.2
    have e2 : W.1 s ∈ V := hs.1
    change U.1 s ∈ V
    rwa [← e1]

/-- The same for a relation given by a bounded formula. -/
theorem last_bd {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin (n+1) → S.M) → Prop} (hQ : Bd (n+1) Q) (p : Fin n → DIter hE.lims H I) :
    Q (dS hE.lims H J) (Fin.snoc (fun i => map hE H hσ (p i)) (pt hE H l) : Fin (n+1) → DIter hE.lims H J) ↔
      (dS hE.lims H I).Large (kap hE H I) fun x => Q (dS hE.lims H I) (Fin.snoc p x : Fin (n+1) → DIter hE.lims H I) := by
  obtain ⟨φ, e⟩ := hQ
  simp only [e]
  exact last_large hE H hσ hl φ p

end LastC

include H in
/-- **A function of one more coordinate, as a function to functions on κ.** -/
theorem graph_name {n : ℕ} (b : Fin n → I) {f : (Fin (n+1) → Iio c) → ZFSet.{u}} (hf : SFun V f) : ∃ G : SName c V I,
    (∀ s z, z ∈ G.1 s ↔ ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (f (sn (s ∘ b) x))) ∧
      (dS hE.lims H I).Fn (cl hE.lims H G) (kap hE H I) := by
  obtain ⟨g, hg, kg⟩ := graph_fun hE.lims hf
  let G : SName c V I := ⟨fun s => g (s ∘ b), n, g, b, hg, rfl⟩
  refine ⟨G, fun s z => kg _ z, ?_⟩
  refine (los_bd hE H bd_fn ![G, kname hE I]).mpr (ae_of_forall _ fun s => ?_)
  change (ZV V).Fn (g (s ∘ b)) (place c).toZFSet
  rw [fnZ]
  constructor
  · intro x hx
    obtain ⟨x, rfl⟩ := mem_kap.mp hx
    refine ⟨_, (kg _ _).mpr ⟨x, rfl⟩, fun y hy => ?_⟩
    obtain ⟨x', e⟩ := (kg _ _).mp hy
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
    rw [show x = x' from Subtype.ext (place_inj (Ordinal.toZFSet_injective e1))]; exact e2
  · intro p hp
    obtain ⟨x, rfl⟩ := (kg _ _).mp hp
    exact ⟨_, mem_kap.mpr ⟨x, rfl⟩, _, rfl⟩

section Succ
variable {σ : I → J} (hσ : StrictMono σ) {l : J} (hl : ∀ i, σ i < l)

include hl in
/-- A name along J, in the coordinates of I and the last one. -/
theorem split_last (cov : ∀ j, j = l ∨ ∃ i, σ i = j) (F : SName c V J) (hE : LimC (typeLT A)) :
    ∃ (n : ℕ) (b : Fin n → I) (f : (Fin (n+1) → Iio c) → ZFSet.{u}), SFun V f ∧ ∀ s, F.1 s = f (sn (s ∘ σ ∘ b) (s l)) := by
  obtain ⟨n, f, a, ha, hf, e⟩ := incr hE F.2
  have all (k : ∀ i, a i ≠ l) : ∃ (n : ℕ) (b : Fin n → I) (f : (Fin (n+1) → Iio c) → ZFSet.{u}), SFun V f ∧ ∀ s, F.1 s = f (sn (s ∘ σ ∘ b) (s l)) := by
    choose b hb using fun i => (cov (a i)).resolve_left (k i)
    refine ⟨n, b, fun t => f (t ∘ Fin.castSucc), hf.re hE.lims _, fun s => ?_⟩
    rw [e]
    refine congrArg f (funext fun i => ?_)
    change s (a i) = Fin.snoc (α := fun _ => Iio c) (s ∘ σ ∘ b) (s l) i.castSucc
    rw [Fin.snoc_castSucc, ← hb]; rfl
  cases n with
  | zero => exact all fun i => i.elim0
  | succ n =>
    by_cases k : a (Fin.last n) = l
    · have k' (i : Fin n) : a i.castSucc ≠ l := fun h => (ha (Fin.castSucc_lt_last i)).ne (h.trans k.symm)
      choose b hb using fun i => (cov (a (Fin.castSucc i))).resolve_left (k' i)
      refine ⟨n, b, f, hf, fun s => ?_⟩
      rw [e]
      change f (s ∘ a) = _
      rw [← sn_comp s a, k]
      refine congrArg f (congrArg (fun t => sn t (s l)) (funext fun i => ?_))
      exact congrArg s (hb i).symm
    · refine all fun i h => ?_
      obtain ⟨i', hi'⟩ := (cov (a (Fin.last n))).resolve_left k
      have : l ≤ a (Fin.last n) := h ▸ ha.monotone (Fin.le_last i)
      exact absurd (hi' ▸ hl i') (not_lt.mpr this)

include hl

/-- **The successor step.** -/
theorem iter_succ (cov : ∀ j, j = l ∨ ∃ i, σ i = j) : ∃ ev : {f : DIter hE.lims H I // (dS hE.lims H I).Fn f (kap hE H I)} → DIter hE.lims H J,
    (dS hE.lims H I).IsUlt (kap hE H I) (dS hE.lims H J) (map hE H hσ) (pt hE H l) ev ∧
      ∀ f, (dS hE.lims H J).Vl (map hE H hσ f.1) (pt hE H l) (ev f) := by
  have fnJ (f : {f : DIter hE.lims H I // (dS hE.lims H I).Fn f (kap hE H I)}) : (dS hE.lims H J).Fn (map hE H hσ f.1) (kap hE H J) :=
    (map_bd hE H hσ bd_fn ![f.1, kap hE H I]).mpr f.2
  choose ev hev uniq using fun f => (fnJ f).1 (pt hE H l) (pt_kap hE H l)
  -- a function f of M_I such that all f(x) = q(x) in M_I for a bounded formula
  have val {f : DIter hE.lims H I} (hf : (dS hE.lims H I).Fn f (kap hE H I)) {p : DIter hE.lims H J}
      (h : (dS hE.lims H J).Vl (map hE H hσ f) (pt hE H l) p) : ev ⟨f, hf⟩ = p := (uniq ⟨f, hf⟩ p h).symm
  refine ⟨ev, ⟨fun p => ?_, fun f g => ?_, fun f g => ?_, fun f => ?_, fun p => ?_, ?_⟩, hev⟩
  · obtain ⟨F, rfl⟩ := exists_cl p
    obtain ⟨n, b, f, hf, e⟩ := split_last hl cov F hE
    obtain ⟨G, kG, fG⟩ := graph_name hE H b hf
    refine ⟨⟨_, fG⟩, val fG ?_⟩
    let pt : SName c V J := ⟨fun s => (place (s l).1).toZFSet, 1, _, fun _ => l, sfun_co hE.lims 0, rfl⟩
    refine (los_bd hE H (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![sname σ G, pt, F]).mpr (ae_of_forall _ fun s => ?_)
    change (ZV V).Vl (G.1 (s ∘ σ)) (place (s l).1).toZFSet (F.1 s)
    rw [vlZ, kG, e]
    exact ⟨s l, rfl⟩
  · have key : ev f = ev g ↔ ∃ y, (dS hE.lims H J).Vl (map hE H hσ f.1) (pt hE H l) y ∧ (dS hE.lims H J).Vl (map hE H hσ g.1) (pt hE H l) y :=
      ⟨fun e => ⟨_, hev f, e ▸ hev g⟩, fun ⟨y, h1, h2⟩ => (uniq f y h1).symm.trans (uniq g y h2)⟩
    exact key.trans (last_bd hE H hσ hl bd_eq₂ ![f.1, g.1])
  · have key : mem hE.lims H J (ev f) (ev g) ↔ ∃ y, (dS hE.lims H J).Vl (map hE H hσ f.1) (pt hE H l) y ∧
        ∃ z, (dS hE.lims H J).Vl (map hE H hσ g.1) (pt hE H l) z ∧ (dS hE.lims H J).E y z :=
      ⟨fun e => ⟨_, hev f, _, hev g, e⟩, fun ⟨y, h1, z, h2, h3⟩ => by rw [uniq f y h1, uniq g z h2] at h3; exact h3⟩
    exact key.trans (last_bd hE H hσ hl bd_mem₂ ![f.1, g.1])
  · have key : big hE.lims H J (ev f) ↔ ∃ y, (dS hE.lims H J).Vl (map hE H hσ f.1) (pt hE H l) y ∧ (dS hE.lims H J).P y :=
      ⟨fun e => ⟨_, hev f, e⟩, fun ⟨y, h1, h2⟩ => by rw [uniq f y h1] at h2; exact h2⟩
    exact key.trans (last_bd hE H hσ hl bd_big₁ ![f.1])
  · -- constants
    obtain ⟨F, rfl⟩ := exists_cl p
    obtain ⟨n, f, a, hf, e⟩ := F.2
    obtain ⟨G, kG, fG⟩ := graph_name hE H a (hf.re hE.lims Fin.castSucc)
    have hQ : Bd.{u+1} 3 fun S x => ∀ y, S.E y (x 1) → S.Vl (x 0) y (x 2) :=
      Bd.all ⟨1, fun _ _ => rfl⟩ (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)
    have h1 : ∀ x, mem hE.lims H I x (kap hE H I) → (dS hE.lims H I).Vl (cl hE.lims H G) x (cl hE.lims H F) := by
      refine (los_bd hE H hQ ![G, kname hE I, F]).mpr (ae_of_forall _ fun s => ?_)
      change ∀ y, y ∈ (place c).toZFSet → (ZV V).Vl (G.1 s) y (F.1 s)
      intro y hy
      obtain ⟨x, rfl⟩ := mem_kap.mp hy
      rw [vlZ, kG, e]
      refine ⟨x, congrArg (ZFSet.pair _) (congrArg f (funext fun i => ?_))⟩
      change _ = Fin.snoc (α := fun _ => Iio c) (s ∘ a) x i.castSucc
      rw [Fin.snoc_castSucc]
    refine ⟨⟨_, fG⟩, h1, val fG ?_⟩
    exact (map_bd hE H hσ hQ ![cl hE.lims H G, kap hE H I, cl hE.lims H F]).mpr h1 _ (pt_kap hE H l)
  · -- the identity
    obtain ⟨G, kG, fG⟩ := graph_name hE H (Fin.elim0 : Fin 0 → I) (sfun_co hE.lims (Fin.last 0))
    have hQ : Bd.{u+1} 2 fun S x => ∀ y, S.E y (x 1) → S.Vl (x 0) y y :=
      Bd.all ⟨1, fun _ _ => rfl⟩ (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)
    have h1 : ∀ x, mem hE.lims H I x (kap hE H I) → (dS hE.lims H I).Vl (cl hE.lims H G) x x := by
      refine (los_bd hE H hQ ![G, kname hE I]).mpr (ae_of_forall _ fun s => ?_)
      change ∀ y, y ∈ (place c).toZFSet → (ZV V).Vl (G.1 s) y y
      intro y hy
      obtain ⟨x, rfl⟩ := mem_kap.mp hy
      rw [vlZ, kG]
      refine ⟨x, congrArg (ZFSet.pair _) ?_⟩
      change _ = (place (Fin.snoc (α := fun _ => Iio c) (s ∘ Fin.elim0) x (Fin.last 0)).1).toZFSet
      rw [Fin.snoc_last]
    refine ⟨⟨_, fG⟩, h1, val fG ?_⟩
    exact (map_bd hE H hσ hQ ![cl hE.lims H G, kap hE H I]).mpr h1 _ (pt_kap hE H l)

end Succ

section Limit
variable {σ : I → J} (hσ : StrictMono σ)

/-- An element of M_J is in the image of M_I if its coordinates are. -/
theorem map_range {n : ℕ} (F : SName c V J) (f : (Fin n → Iio c) → ZFSet.{u}) (a : Fin n → J) (hf : SFun V f) (e : F.1 = fun s => f (s ∘ a))
    (h : ∀ i, ∃ k, σ k = a i) : ∃ x, map hE H hσ x = cl hE.lims H F := by
  choose b hb using h
  refine ⟨cl hE.lims H ⟨fun s => f (s ∘ b), n, f, b, hf, rfl⟩, cl_eq.mpr (ae_of_forall _ fun s => ?_)⟩
  change f ((s ∘ σ) ∘ b) = F.1 s
  rw [e]
  exact congrArg f (funext fun i => congrArg s (hb i))

/-- An isomorphism of the orders gives an isomorphism of the iterates. -/
theorem iso_of_surj (hs : Function.Surjective σ) : ∃ i : Iso (dS hE.lims H I) (dS hE.lims H J), ∀ x, i.e x = map hE H hσ x :=
  ⟨⟨Equiv.ofBijective (map hE H hσ) ⟨map_inj hE H hσ, fun p => by
    obtain ⟨F, rfl⟩ := exists_cl p
    obtain ⟨n, f, a, hf, e⟩ := F.2
    exact map_range hE H hσ F f a hf e fun i => hs _⟩, fun x y => (map_mem hE H hσ x y).symm, fun x => (map_big hE H hσ x).symm⟩, fun _ => rfl⟩

end Limit
end Step

/-! ### The iteration -/

section Main
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (W : Type u) [LinearOrder W]

/-- **The structures M_a along the initial parts of W**, with the maps given by the inclusions and with the points κ_a. -/
noncomputable def iterD : IterData (levS A V) W where
  S a := dS hE.lims H (Iio a)
  map h := map hE H (incl_mono h)
  j₀ a := cst hE H (Iio a)
  pt {a b} h := pt hE H (⟨a, h.lt⟩ : Iio b)

/-- **The iterates are an iterated ultrapower of (L_δ[V], ∈, V).** -/
theorem iter_isIter : IsIter (S₀ := levS A V) (kp V c) (iterD hE H W) where
  map_refl a x := by obtain ⟨F, rfl⟩ := exists_cl x; rfl
  map_trans h k x := by obtain ⟨F, rfl⟩ := exists_cl x; rfl
  map_j₀ h x := rfl
  zero a h := by
    have : IsEmpty (Iio a) := ⟨fun i => h.not_lt i.2⟩
    exact ⟨cst_bijective hE H (Iio a), fun x y => (lg_const hE.lims H (x.1 ∈ y.1)).symm, fun x => (lg_const hE.lims H (x.1 ∈ V)).symm⟩
  succ {a b} h := by
    obtain ⟨ev, k, -⟩ := iter_succ hE H (I := Iio a) (J := Iio b) (σ := fun i => ⟨i.1, i.2.trans h.lt⟩) (fun _ _ k => k) (l := ⟨a, h.lt⟩)
      (fun i => i.2) fun j => by
        rcases (not_lt.mp fun k => h.2 k j.2 : j.1 ≤ a).eq_or_lt with e | l
        · exact .inl (Subtype.ext e)
        · exact .inr ⟨⟨j.1, l⟩, rfl⟩
    exact ⟨ev, k⟩
  lim_onto b mn sc z := by
    obtain ⟨a₀, h₀⟩ := not_isMin_iff.mp mn
    obtain ⟨F, rfl⟩ := exists_cl z
    obtain ⟨n, f, a, hf, e⟩ := F.2
    have bd : ∀ {n : ℕ} (a : Fin n → Iio b), ∃ d < b, ∀ i, (a i).1 < d := by
      intro n a
      induction n with
      | zero => exact ⟨a₀, h₀, fun i => i.elim0⟩
      | succ n ih =>
        obtain ⟨d, h1, h2⟩ := ih fun i => a i.castSucc
        obtain ⟨d', h3, h4⟩ : ∃ d', (a (Fin.last n)).1 < d' ∧ d' < b := by
          by_contra k; push Not at k
          exact sc _ ⟨(a (Fin.last n)).2, fun x hx => not_lt.mpr (k x hx)⟩
        exact ⟨max d d', max_lt h1 h4, Fin.forall_fin_succ'.mpr ⟨fun i => (h2 i).trans_le (le_max_left _ _), h3.trans_le (le_max_right _ _)⟩⟩
    obtain ⟨d, h1, h2⟩ := bd a
    obtain ⟨x, hx⟩ := map_range hE H (σ := fun i : Iio d => (⟨i.1, i.2.trans h1⟩ : Iio b)) (fun _ _ k => k) F f a hf e fun i => ⟨⟨(a i).1, h2 i⟩, rfl⟩
    exact ⟨d, h1, x, hx⟩
  lim_eq b mn sc a h x y := ⟨fun k => ⟨a, le_rfl, h, congrArg _ (map_inj hE H (incl_mono h.le) k)⟩,
    fun ⟨d, h1, h2, k⟩ => congrArg _ (map_inj hE H (incl_mono h1) k)⟩
  lim_mem b mn sc a h x y := (map_mem hE H (incl_mono h.le) x y).trans
    ⟨fun k => ⟨a, le_rfl, h, (map_mem hE H (incl_mono le_rfl) x y).mpr k⟩, fun ⟨d, h1, h2, k⟩ => (map_mem hE H (incl_mono h1) x y).mp k⟩
  lim_big b mn sc a h x := (map_big hE H (incl_mono h.le) x).trans
    ⟨fun k => ⟨a, le_rfl, h, (map_big hE H (incl_mono le_rfl) x).mpr k⟩, fun ⟨d, h1, h2, k⟩ => (map_big hE H (incl_mono h1) x).mp k⟩

/-- **M_I is the iterated ultrapower of (L_δ[V], ∈, V) of length I.** -/
theorem iter_iterOf : IterOf (S₀ := levS A V) (kp V c) W (dS hE.lims H W) := by
  obtain ⟨i, -⟩ := iso_of_surj hE H (I := W) (J := Iio (⊤ : WithTop W)) (σ := fun i => ⟨(i : WithTop W), WithTop.coe_lt_top i⟩)
    (fun _ _ k => WithTop.coe_lt_coe.mpr k) fun j => by
      obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp (show j.1 < ⊤ from j.2).ne
      exact ⟨i, Subtype.ext hi⟩
  exact ⟨iterD hE H (WithTop W), iter_isIter hE H _, ⟨i.symm⟩⟩

/-- **Characterization.** For a well-order W. -/
theorem iter_iff [WellFoundedLT W] (N : Str.{u+1}) : IterOf (S₀ := levS A V) (kp V c) W N ↔ Nonempty (Iso (dS hE.lims H W) N) :=
  ⟨fun h => (iter_iterOf hE H W).unique h, fun ⟨i⟩ => (iter_iterOf hE H W).iso i⟩

end Main

/-! ### The theorems for iterated ultrapowers -/

section Theorems
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
/-- **Theorem.** δ is a closed limit of closed ordinals, V is normal on κ for the sets and functions in L_δ[V], and N is a well-founded iterated ultrapower
of (L_δ[V], ∈, V) along a well-order W. Then N is isomorphic to (L_δ'[V'], ∈, V'), where δ' ≥ δ is again a closed limit of closed ordinals and V' is
normal on κ' for the sets and functions in L_δ'[V']. -/
theorem ultrapower_level (W : Type u) [LinearOrder W] [WellFoundedLT W] {N : Str.{u+1}} (hN : IterOf (S₀ := levS A V) (kp V c) W N) (wf : WellFounded N.E) :
    ∃ (δ' κ' : Ordinal.{u}) (V' : Set ZFSet.{u}), LimC δ' ∧ typeLT A ≤ δ' ∧ κ' < δ' ∧ NormalAt V' κ' δ' ∧ Nonempty (Iso N (levZ V' δ')) := by
  obtain ⟨i⟩ := (iter_iff hE H W N).mp hN
  obtain ⟨δ', κ', V', e, h1, h2, h3, -, h4, h5, h6, -⟩ := iterate_map hE H W (i.wf wf)
  exact ⟨δ', κ', V', h1, h2, h3, h4, ⟨i.symm.trans ⟨e, h5, h6⟩⟩⟩

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

include hE H r h in
/-- **Theorem.** The same for length θ, θ regular, uncountable and larger than |δ|: N is isomorphic to (L_δ'[C_θ], ∈, C_θ), where C_θ is the family of
the subsets of θ that contain a club. -/
theorem ultrapower_theta (hA : #A < θ) {N : Str.{u+1}} (hN : IterOf (S₀ := levS A V) (kp V c) (Stage θ) N) (wf : WellFounded N.E) :
    ∃ δ' : Ordinal.{u}, LimC δ' ∧ typeLT A ≤ δ' ∧ θ.ord < δ' ∧ NormalAt (clubZ θ) θ.ord δ' ∧ Nonempty (Iso N (levZ (clubZ θ) δ')) := by
  obtain ⟨i⟩ := (iter_iff hE H (Stage θ) N).mp hN
  obtain ⟨δ', h1, h2, h3, h4, ⟨k⟩⟩ := theta_level hE H r h (dm_size hE H h hA) (i.wf wf)
  exact ⟨δ', h1, h2, h3, h4, ⟨i.symm.trans k⟩⟩

include hE H r h in
/-- **Comparison.** -/
theorem compare_theta {B : Type u} [LinearOrder B] [WellFoundedLT B] {d : B} {V' : Set ZFSet.{u}} (hE' : LimC (typeLT B)) (H' : NormalAt V' (place d) (typeLT B))
    (hA : #A < θ) (hB : #B < θ) {N N' : Str.{u+1}} (hN : IterOf (S₀ := levS A V) (kp V c) (Stage θ) N) (hN' : IterOf (S₀ := levS B V') (kp V' d) (Stage θ) N')
    (wf : WellFounded N.E) (wf' : WellFounded N'.E) : (∃ j : N.M → N'.M, Str.Init j) ∨ ∃ j : N'.M → N.M, Str.Init j := by
  obtain ⟨E, -, -, -, -, ⟨i⟩⟩ := ultrapower_theta hE H r h hA hN wf
  obtain ⟨E', -, -, -, -, ⟨i'⟩⟩ := ultrapower_theta hE' H' r h hB hN' wf'
  rcases le_total E E' with l | l
  · exact .inl ⟨_, (levZ_init (clubZ θ) l).comp i i'.symm⟩
  · exact .inr ⟨_, (levZ_init (clubZ θ) l).comp i' i.symm⟩

include hE in
/-- For a normal measure on all subsets of κ each iterated ultrapower along a well-order is well-founded. -/
theorem wf_measure (U : SubtleOmega.NormalMeasure (Iio c)) (W : Type u) [LinearOrder W] [WellFoundedLT W] {N : Str.{u+1}}
    (hN : IterOf (S₀ := levS A (ofZ U)) (kp (ofZ U) c) W N) : WellFounded N.E := by
  obtain ⟨i⟩ := (iter_iff hE (normalAt_ofZ U (typeLT A)) W N).mp hN
  refine i.symm.wf (wf_of_common hE _ fun G hG => ?_)
  choose Y _ h2 h3 using hG
  have k (n) : Y n ∈ U.U := by
    have := (h2 n).2
    simpa only [ord_zs, setOf_mem_eq] using this
  exact (U.U.nonempty_of_mem (U.countable Y k)).mono (iInter_mono h3)

/-- A normal measure on an isomorphic order. -/
def mapU {Ω Ω' : Type u} [LinearOrder Ω] [LinearOrder Ω'] (U : SubtleOmega.NormalMeasure Ω) (e : Ω ≃o Ω') : SubtleOmega.NormalMeasure Ω' where
  U := U.U.map e
  tail a := by
    change e ⁻¹' Ioi a ∈ U.U
    exact Filter.mem_of_superset (U.tail (e.symm a)) fun x hx => e.symm_apply_lt.mp hx
  countable G hG := by
    have := U.countable (fun n => e ⁻¹' G n) hG
    rwa [← preimage_iInter] at this
  diag G hG := by
    change e ⁻¹' {x | ∀ a < x, x ∈ G a} ∈ U.U
    refine Filter.mem_of_superset (U.diag (fun a => e ⁻¹' G (e a)) fun a => hG (e a)) fun x hx a ha => ?_
    have := hx (e.symm a) (e.symm_apply_lt.mpr ha)
    simpa using this

/-- **Example.** From a normal measure on Ω: above each ordinal a there is a closed limit δ of closed ordinals that is not an epsilon number, with a V that is
normal on κ = type(Ω) for the sets and functions in L_δ[V], such that all iterated ultrapowers of (L_δ[V], ∈, V) along well-orders are well-founded. -/
theorem exists_not_ample {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : SubtleOmega.NormalMeasure Ω) (a : Ordinal.{u}) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (V : Set ZFSet.{u}), a < typeLT A ∧ LimC (typeLT A) ∧ ¬ Ample (typeLT A) ∧
      place c = typeLT Ω ∧ NormalAt V (place c) (typeLT A) ∧
      ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], ∃ N : Str.{u+1}, IterOf (S₀ := levS A V) (kp V c) W N ∧ WellFounded N.E := by
  obtain ⟨h1, h2, h3⟩ := limC_not_ample (max a (typeLT Ω))
  let δ : Ordinal.{u} := ω ^ (ω ^ (max a (typeLT Ω) + ω))
  let A := δ.ToType
  have eA : typeLT A = δ := type_toType δ
  have hE : LimC (typeLT A) := by rw [eA]; exact h2
  have hΩ : typeLT Ω < typeLT A := by rw [eA]; exact (le_max_right _ _).trans_lt h1
  obtain ⟨c, hc⟩ := place_onto hΩ
  have iso : Nonempty (Ω ≃o Iio c) := by
    have : typeLT Ω = typeLT (Iio c) := hc.symm.trans (by rfl)
    obtain ⟨i⟩ := type_eq.mp this
    exact ⟨OrderIso.ofRelIsoLT i⟩
  obtain ⟨i⟩ := iso
  let U' := mapU U i
  refine ⟨A, inferInstance, inferInstance, c, ofZ U', ?_, hE, ?_, hc, normalAt_ofZ U' _, fun W _ _ => ?_⟩
  · rw [eA]; exact (le_max_left _ _).trans_lt h1
  · rw [eA]; exact h3
  · have k := iter_iterOf hE (normalAt_ofZ U' (typeLT A)) W
    exact ⟨_, k, wf_measure hE U' W k⟩

end Theorems
end Dir
end LogicUnity.CrossRepo.MainCoitPart
