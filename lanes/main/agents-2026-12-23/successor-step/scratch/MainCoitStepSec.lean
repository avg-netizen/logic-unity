import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepLos

/-!
# Sections in the last coordinate

`sfun_sep`: s ↦ {z ∈ B(s) : R(F(s), z)} is a function in L_δ[V], for R given by a bounded formula. `sfun_graph`: for f : κⁿ⁺¹ → L_δ[V] in L_δ[V] the
function t ↦ {(x, f(t, x)) : x < κ} is in L_δ[V]. `sec_mem`: for y ⊆ κ in L_δ[V], y ∈ V iff the set of its elements is large.

`last_large`: σ : I → J is strictly increasing and l ∈ J is above all σ(i). **A bounded formula holds in M_J of the images of p₁, …, pₙ ∈ M_I and of
the point κ_l iff M_I has an element {x ∈ κ_I : φ(p₁, …, pₙ, x)} with the predicate**, where κ_I is the image of κ in M_I.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-- **{x ∈ K : R(x)} is an element of S with the predicate.** -/
def Str.Large (S : Str.{v}) (K : S.M) (R : S.M → Prop) : Prop := ∃ u, (∀ x, S.E x u ↔ S.E x K ∧ R x) ∧ S.P u

section Functions
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n : ℕ}
variable (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : Ample (typeLT A)) (m : IsMeasure c (low (place c) V))

include hE in
/-- Finitely many functions in L_δ[V] have their values in one level at a closed element of A. -/
theorem sfun_bound {k : ℕ} {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) (a : A) :
    ∃ d : A, Closed (place d) ∧ place a < place d ∧ ∀ i s, F i s ∈ Lev V (place d) := by
  choose y hy ky using hF
  obtain ⟨d, h1, h2, h3⟩ := lev_place (V := V) hE y hy a
  have t := lev_transitive (V := V) (place d)
  exact ⟨d, h1, h2, fun i s => right_mem t (t _ (h3 i) _ ((ky i _).mpr ⟨s, rfl⟩))⟩

include hE in
/-- **Separation.** -/
theorem sfun_sep {k : ℕ} {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {B : (Fin n → Iio c) → ZFSet.{u}} (hB : SFun V B)
    {R : ∀ S : Str.{u+1}, (Fin (k+1) → S.M) → Prop} (hR : Bd (k+1) R) :
    ∃ g : (Fin n → Iio c) → ZFSet.{u}, SFun V g ∧ ∀ s z, z ∈ g s ↔ z ∈ B s ∧ R (ZV V) (Fin.snoc (fun i => F i s) z : Fin (k+1) → ZFSet.{u}) := by
  let F' : Fin (k+1) → (Fin n → Iio c) → ZFSet.{u} := Fin.snoc F B
  have fc (i : Fin k) : F' i.castSucc = F i := Fin.snoc_castSucc ..
  have fl : F' (Fin.last k) = B := Fin.snoc_last ..
  have hF' : ∀ i, SFun V (F' i) := by
    refine Fin.lastCases ?_ fun i => ?_
    · rw [fl]; exact hB
    · rw [fc]; exact hF i
  obtain ⟨d, cd, hcd, hd⟩ := sfun_bound hE hF' c
  obtain ⟨d', cd', hdd, -⟩ := lev_place (V := V) hE (k := 0) Fin.elim0 (fun i => i.elim0) d
  have t := lev_transitive (V := V) (place d)
  have mB (s) : B s ∈ Lev V (place d) := by have := hd (Fin.last k) s; rwa [fl] at this
  have mF (i) (s) : F i s ∈ Lev V (place d) := by have := hd (Fin.castSucc i) s; rwa [fc] at this
  have ex (s) : ∃ y ∈ Lev V (place d'), ∀ z, z ∈ y ↔ z ∈ B s ∧ R (ZV V) (Fin.snoc (fun i => F i s) z : Fin (k+1) → ZFSet.{u}) := by
    have hP : Dl V (Lev V (place d)) 1 fun v => (v 0).1 ∈ B s ∧ R (ZV V) (Fin.snoc (fun i => F i s) (v 0).1 : Fin (k+1) → ZFSet.{u}) := by
      refine (Dl.memc (mB s) 0).and ?_
      refine (Df.fixN (n := 1) (k := k) (R := fun v => R (ZV V) (Fin.snoc (fun i => (v (Fin.natAdd 1 i)).1) (v (Fin.castAdd k 0)).1 : Fin (k+1) → ZFSet.{u}))
        ?_ fun i => ⟨F i s, mF i s⟩).congr fun v => ?_
      · refine ((hR.dl (V := V) (place d)).rename (Fin.snoc (fun i => Fin.natAdd 1 i) (Fin.castAdd k 0) : Fin (k+1) → Fin (1+k))).congr
          fun v => iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last, Function.comp_apply]
        · simp only [Fin.snoc_castSucc, Function.comp_apply]
      · simp only [Fin.append_left, Fin.append_right]
    obtain ⟨y, hy, ky⟩ := Dl.cut (Q := fun z => z ∈ B s ∧ R (ZV V) (Fin.snoc (fun i => F i s) z : Fin (k+1) → ZFSet.{u})) hP
    exact ⟨y, lev_mono (Order.succ_le_of_lt hdd) hy, fun z => (ky z).trans ⟨fun h => h.2, fun h => ⟨t _ (mB s) _ h.1, h⟩⟩⟩
  choose g hg kg using ex
  refine ⟨g, ?_, kg⟩
  let R1 (S : Str.{u+1}) (x : Fin (k+2) → S.M) (y : S.M) : Prop := R S (Fin.snoc (fun i => x i.castSucc.castSucc) y : Fin (k+1) → S.M)
  refine sfun_def hE hF' hg (Q := fun S x => (∀ z, S.E z (x (Fin.last _)) → S.E z (x (Fin.last k).castSucc) ∧ R1 S x z) ∧
    ∀ z, S.E z (x (Fin.last k).castSucc) → R1 S x z → S.E z (x (Fin.last _))) ?_ fun s y => ?_
  · refine Bd.and (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.and (Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨(Fin.last k).castSucc.castSucc, fun _ _ => rfl⟩)
      (hR.sub_snoc (fun i => ⟨i.castSucc.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩)))
      (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.imp (hR.sub_snoc (fun i => ⟨i.castSucc.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩)
        (Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨(Fin.last (k+1)).castSucc, fun _ _ => rfl⟩)))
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

include hV hE m in
/-- **The graph in the last coordinate.** -/
theorem sfun_graph {f : (Fin (n+1) → Iio c) → ZFSet.{u}} (hf : SFun V f) : ∃ g : (Fin n → Iio c) → ZFSet.{u}, SFun V g ∧
    ∀ t z, z ∈ g t ↔ ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (f (sn t x)) := by
  obtain ⟨Y, hY, kY⟩ := id hf
  cases n with
  | zero =>
    refine ⟨fun _ => Y, sfun_const hV hE m hY, fun t z => (kY z).trans ⟨fun ⟨s, e⟩ => ⟨s 0, ?_⟩, fun ⟨x, e⟩ => ⟨sn t x, e⟩⟩⟩
    have : sn t (s 0) = s := funext fun i => Fin.lastCases (motive := fun i => sn t (s 0) i = s i) (Fin.snoc_last ..) (fun i => i.elim0) i
    rw [e, this]; rfl
  | succ n =>
    obtain ⟨d, cd, hcd, hd⟩ := lev_place (V := V) hE (k := 1) (fun _ => Y) (fun _ => hY) c
    have mY : Y ∈ Lev V (place d) := hd 0
    have t := lev_transitive (V := V) (place d)
    obtain ⟨B, hB, kB⟩ := Dl.cut (V := V) (a := place d) (Q := fun _ => True) (Df.false.not.congr fun _ => by simp)
    have hB' : B ∈ Lev V (typeLT A) := lev_mono (Order.succ_le_of_lt (typein_lt_type _ d)) hB
    have hF : ∀ i, SFun V ((![fun _ => Y, fun _ => (place c).toZFSet, fun s => otup (pl c s)] : Fin 3 → (Fin (n+1) → Iio c) → ZFSet.{u}) i) := by
      intro i
      match i with
      | 0 => exact sfun_const hV hE m hY
      | 1 => exact sfun_const hV hE m (lev_kap hE)
      | 2 => exact sfun_tup hV hE m (n+1)
    obtain ⟨g, hg, kg⟩ := sfun_sep hE hF (sfun_const hV hE m hB') (R := fun S x => ∃ y, S.E y (x 1) ∧ S.So (x 0) fun q w => S.Pr q (x 2) y ∧ S.Pr (x 3) y w) (by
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
      refine ⟨(kB _).mpr ⟨pair_lim cd.limit (place_lev hcd x) (right_mem t (t _ mY _ h1)), trivial⟩, _, mem_kap.mpr ⟨x, rfl⟩, Str.so_iff.mpr ⟨_, _, vlZ.mpr h1, ?_, prZ.mpr rfl⟩⟩
      exact prZ.mpr (tup x)

include hV hE in
/-- A subset of κ in L_δ[V] is in V iff the set of its elements is large. -/
theorem sec_mem {y : ZFSet.{u}} (hy : y ∈ Lev V (typeLT A)) {X : Set (Iio c)} (e : ∀ z, z ∈ y ↔ ∃ x ∈ X, z = (place x.1).toZFSet) :
    X ∈ (inner (hE.limC (pos_type c)) m).D ↔ y ∈ V := by
  have ey : os (place c) (im c X) = y := by ext z; rw [mem_oim, e]
  have hX : Numb c (low (place c) V) X := (numb_lev hV hE X).mpr (by rw [ey]; exact hy)
  refine (m.mem_D (hE.limC (pos_type c)) hX).trans ?_
  change os (place c) (im c X) ∈ V ↔ _
  rw [ey]

end Functions

section Last
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) {l : J} (hl : ∀ i, σ i < l)
include hl

/-- **The last coordinate.** -/
theorem last_large {n : ℕ} (φ : Fm (n+1)) (p : Fin n → SIter hE H I) :
    φ.Sat (siterS hE H J) (Fin.snoc (fun i => SIter.map hE H hσ (p i)) (SIter.pt hE H l) : Fin (n+1) → SIter hE H J) ↔
      (siterS hE H I).Large (SIter.kap hE H I) fun x => φ.Sat (siterS hE H I) (Fin.snoc p x : Fin (n+1) → SIter hE H I) := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let M := inner (hE.limC (pos_type c)) m
  choose F hF using fun i => exists_cl hE H (p i)
  obtain rfl : (fun i => SIter.cl hE H (F i)) = p := funext hF
  obtain ⟨k, a, f, hf, e⟩ := sname_common hV hE m (fun i => (F i).1) fun i => (F i).2
  -- the relation on κ^{k+1}
  let R : Set (Fin (k+1) → Iio c) := {t | φ.Sat (ZV V) (Fin.snoc (fun i => f i (t ∘ Fin.castSucc)) (place (t (Fin.last k)).1).toZFSet : Fin (n+1) → ZFSet.{u})}
  have hR : R ∈ M.rel (k+1) := by
    have h1 : ∀ i, SFun V ((Fin.snoc (fun i t => f i (t ∘ Fin.castSucc)) (fun t => (place (t (Fin.last k)).1).toZFSet) : Fin (n+1) → (Fin (k+1) → Iio c) → ZFSet.{u}) i) := by
      refine Fin.lastCases ?_ fun i => ?_
      · rw [Fin.snoc_last]; exact sfun_coord hV hE m _
      · rw [Fin.snoc_castSucc]; exact (hf i).reindex hV hE m _
    have h2 := sfun_rel hV hE h1 (Q := φ.Sat (ZV V)) fun b => φ.dl b
    refine cast (congrArg (fun X => NumR c (low (place c) V) X) (Set.ext fun t => ?_)) h2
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
  have left : φ.Sat (siterS hE H J) (Fin.snoc (fun i => SIter.map hE H hσ (SIter.cl hE H (F i))) (SIter.pt hE H l) : Fin (n+1) → SIter hE H J) ↔
      M.ae {s : I → Iio c | {x | sn (s ∘ a) x ∈ R} ∈ M.D} := by
    let pt : SName c V J := ⟨fun s => (place (s l).1).toZFSet, 1, _, fun _ => l, sfun_coord hV hE m 0, rfl⟩
    have e1 : (Fin.snoc (fun i => SIter.map hE H hσ (SIter.cl hE H (F i))) (SIter.pt hE H l) : Fin (n+1) → SIter hE H J) =
        fun i => SIter.cl hE H ((Fin.snoc (fun i => sname σ (F i)) pt : Fin (n+1) → SName c V J) i) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]; rfl
      · simp only [Fin.snoc_castSucc]; rfl
    rw [e1, los]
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
  obtain ⟨g, hg, kg⟩ := sfun_sep hE hf (sfun_const hV hE m (lev_kap hE)) (R := fun S x => φ.Sat S x) ⟨φ, fun _ _ => Iff.rfl⟩
  let U : SName c V I := ⟨fun s => g (s ∘ a), k, g, a, hg, rfl⟩
  let kn : SName c V I := ⟨fun _ => (place c).toZFSet, 0, fun _ => (place c).toZFSet, Fin.elim0, sfun_const₀ hE (lev_kap hE), rfl⟩
  have fs (s : I → Iio c) : (fun i => (F i).1 s) = fun i => f i (s ∘ a) := funext fun i => congrFun (e i) s
  have big (s : I → Iio c) : {x | sn (s ∘ a) x ∈ R} ∈ M.D ↔ U.1 s ∈ V := by
    refine sec_mem hV hE m (hg.into _) fun z => (kg _ z).trans ?_
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp h1
      exact ⟨x, (inR _ _).mpr h2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_kap.mpr ⟨x, rfl⟩, (inR _ _).mp hx⟩
  -- the sentence "u = {x ∈ K : φ}"
  let Q (S : Str.{u+1}) (x : Fin (n+2) → S.M) : Prop := (∀ z, S.E z (x (Fin.last _)) → S.E z (x (Fin.last n).castSucc) ∧ φ.Sat S (Fin.snoc (fun i => x i.castSucc.castSucc) z)) ∧
    ∀ z, S.E z (x (Fin.last n).castSucc) → φ.Sat S (Fin.snoc (fun i => x i.castSucc.castSucc) z) → S.E z (x (Fin.last _))
  have hφ : Bd.{u+1} (n+1) fun S x => φ.Sat S x := ⟨φ, fun _ _ => Iff.rfl⟩
  have hQ : Bd (n+2) Q := by
    refine Bd.and (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.and (Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨(Fin.last n).castSucc.castSucc, fun _ _ => rfl⟩)
      (hφ.sub_snoc (fun i => ⟨i.castSucc.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩)))
      (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.imp (hφ.sub_snoc (fun i => ⟨i.castSucc.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩)
        (Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨(Fin.last (n+1)).castSucc, fun _ _ => rfl⟩)))
  have set_iff (W : SName c V I) : (∀ x, SIter.mem hE H I x (SIter.cl hE H W) ↔ SIter.mem hE H I x (SIter.kap hE H I) ∧
      φ.Sat (siterS hE H I) (Fin.snoc (fun i => SIter.cl hE H (F i)) x : Fin (n+1) → SIter hE H I)) ↔ Lg hE H I {s | W.1 s = U.1 s} := by
    have h1 := los_bd hE H hQ (Fin.snoc (Fin.snoc F kn : Fin (n+1) → SName c V I) W : Fin (n+2) → SName c V I)
    simp only [Q, Fin.snoc_last, Fin.snoc_castSucc] at h1
    refine Iff.trans ⟨fun h => ⟨fun z hz => (h z).mp hz, fun z hz hz' => (h z).mpr ⟨hz, hz'⟩⟩, fun h z => ⟨h.1 z, fun hz => h.2 z hz.1 hz.2⟩⟩ (h1.trans ?_)
    refine iff_of_eq (congrArg (Lg hE H I) ?_)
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
    exact ⟨SIter.cl hE H U, (set_iff U).mpr (ae_of_forall _ fun _ => rfl), h⟩
  · rintro ⟨w, h1, h2⟩
    obtain ⟨W, rfl⟩ := exists_cl hE H w
    have h2 : Lg hE H I {s | W.1 s ∈ V} := h2
    refine AE.mono (AE.inter h2 ((set_iff W).mp h1)) fun s hs => ?_
    have e1 : W.1 s = U.1 s := hs.2
    have e2 : W.1 s ∈ V := hs.1
    change U.1 s ∈ V
    rwa [← e1]

/-- The same for a relation given by a bounded formula. -/
theorem last_bd {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin (n+1) → S.M) → Prop} (hQ : Bd (n+1) Q) (p : Fin n → SIter hE H I) :
    Q (siterS hE H J) (Fin.snoc (fun i => SIter.map hE H hσ (p i)) (SIter.pt hE H l) : Fin (n+1) → SIter hE H J) ↔
      (siterS hE H I).Large (SIter.kap hE H I) fun x => Q (siterS hE H I) (Fin.snoc p x : Fin (n+1) → SIter hE H I) := by
  obtain ⟨φ, e⟩ := hQ
  simp only [e]
  exact last_large hE H hσ hl φ p

end Last
end LogicUnity.CrossRepo.MainCoitPart
