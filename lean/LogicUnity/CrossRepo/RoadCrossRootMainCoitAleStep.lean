import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleTheta

/-!
# The iterates are iterated ultrapowers, for each limit δ

`iter_iterOf`: the iterate along W is the iterated ultrapower of (L_δ[V], ∈, V) along W with functions in L_δ[V], in the sense of `IterOf`. `ultrapower_level`: **a well-founded iterated
ultrapower is a level (L_δ'[V'], ∈, V')** with δ' a limit. `ultrapower_theta`: along a regular θ > |δ| it is (L_δ'[C_θ], ∈, C_θ); for δ = κ + ω it is L_{θ+ω}[C_θ]. `compare_theta`: **two iterated
ultrapowers along the same θ are comparable.** The proofs are those of `CoitDirStep`; `sep_fun` and `graph_fun` come from `BF`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs ClubIn)
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Functions -/

section Functions
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n : ℕ} (hL : Order.IsSuccLimit (typeLT A))
include hL

theorem kap_lev : (place c).toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (typein_lt_type _ c)

/-- **Separation.** -/
theorem sep_fun {k : ℕ} {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {B : (Fin n → Iio c) → ZFSet.{u}} (hB : SFun V B)
    {R : ∀ S : Str.{u+1}, (Fin (k+1) → S.M) → Prop} (hR : Bd (k+1) R) :
    ∃ g : (Fin n → Iio c) → ZFSet.{u}, SFun V g ∧ ∀ s z, z ∈ g s ↔ z ∈ B s ∧ R (ZV V) (Fin.snoc (fun i => F i s) z : Fin (k+1) → ZFSet.{u}) := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  refine ⟨fun s => ZFSet.sep (fun z => R (ZV V) (Fin.snoc (fun i => F i s) z : Fin (k+1) → ZFSet.{u})) (B s), ?_, fun s z => ZFSet.mem_sep⟩
  have hG : ∀ i, SFun V ((Fin.snoc F B : Fin (k+1) → (Fin n → Iio c) → ZFSet.{u}) i) := by
    refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last]; exact hB
    · rw [Fin.snoc_castSucc]; exact hF i
  have h := sfun_bf hL hG (g := fun v => ZFSet.sep (fun z => R (ZV V) (Fin.snoc (fun i : Fin k => v i.castSucc) z : Fin (k+1) → ZFSet.{u})) (v (Fin.last k)))
    (.sep (Q := fun v z => R (ZV V) (Fin.snoc (fun i : Fin k => v i.castSucc) z : Fin (k+1) → ZFSet.{u})) (.vr _) ((Bq.bd hR).sn (F := fun i v => v i.castSucc.castSucc) (fun i => .vr _) (.vr _)))
  simpa only [Fin.snoc_last, Fin.snoc_castSucc] using h

/-- **The graph in the last coordinate.** -/
theorem graph_fun {f : (Fin (n+1) → Iio c) → ZFSet.{u}} (hf : SFun V f) : ∃ g : (Fin n → Iio c) → ZFSet.{u}, SFun V g ∧
    ∀ t z, z ∈ g t ↔ ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (f (sn t x)) := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  obtain ⟨g, hg, e⟩ := (sfun_iff hL).mp hf
  let h (y x : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair x (g (ztup (Fin.snoc (fun i => cd n i y) x : Fin (n+1) → ZFSet.{u})))
  have hh : BF V (typeLT A) 2 fun v => h (v 0) (v 1) := .pair vb (hg.one (bf_sn hL))
  refine ⟨fun t => im (h (otup (pl c t))) (place c).toZFSet, ?_, fun t z => ?_⟩
  · exact sfun_bf hL (k := 1) (F := fun _ s => otup (pl c s)) (fun _ => sfun_tupl hL n) (g := fun v => im (h (v 0)) (place c).toZFSet) (.im (h := fun v => h (v 0)) (.cst kap_mem) hh)
  · rw [mem_im]
    have k (x : Iio c) : h (otup (pl c t)) (place x.1).toZFSet = ZFSet.pair (place x.1).toZFSet (f (sn t x)) := by
      change ZFSet.pair _ (g _) = _
      rw [otup_sn hL, e]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp hy
      exact ⟨x, k x⟩
    · rintro ⟨x, rfl⟩; exact ⟨_, mem_kap.mpr ⟨x, rfl⟩, (k x).symm⟩
end Functions

section Step
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- κ and the points κ_i. -/
noncomputable def kap (I : Type u) [LinearOrder I] : DIter hE H I := cst hE H I (kp V c)
noncomputable def pt (i : I) : DIter hE H I := cl hE H ⟨fun s => (place (s i).1).toZFSet, pt_mem_name hE i⟩
theorem pt_kap (i : I) : mem hE H I (pt hE H i) (kap hE H I) := ae_of_forall _ fun s => zmem.mpr (place_lt.mpr (s i).2)
include hE in
theorem kname_mem (I : Type u) [LinearOrder I] : (fun _ => (place c).toZFSet) ∈ SName c V I := cst_mem_name hE (kp V c).2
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
  refine ⟨K.card, fun s => f (s ∘ ρ), b, b.strictMono, SFun.re hE hf ρ, ?_⟩
  funext s
  exact congrArg f (funext fun j => (congrArg s (hρ j)).symm)

section Maps
variable {σ : I → J} (hσ : StrictMono σ)
theorem map_bd {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (x : Fin n → DIter hE H I) :
    Q (dS hE H J) (fun i => map hE H hσ (x i)) ↔ Q (dS hE H I) x := by
  obtain ⟨φ, e⟩ := hQ
  rw [e, map_sat, ← e]
theorem map_mem (x y : DIter hE H I) : mem hE H J (map hE H hσ x) (map hE H hσ y) ↔ mem hE H I x y :=
  (map_sat hE H hσ (.mem 0 1 : Fm 2) ![x, y])
theorem map_big (x : DIter hE H I) : big hE H J (map hE H hσ x) ↔ big hE H I x :=
  (map_sat hE H hσ (.big 0 : Fm 1) ![x])
theorem map_inj : Function.Injective (map hE H hσ) := fun x y e => (map_sat hE H hσ (.eq 0 1 : Fm 2) ![x, y]).mp e
end Maps

section LastC
variable {σ : I → J} (hσ : StrictMono σ) {l : J} (hl : ∀ i, σ i < l)
include hl

/-- **The last coordinate.** -/
theorem last_large {n : ℕ} (φ : Fm (n+1)) (p : Fin n → DIter hE H I) :
    φ.Sat (dS hE H J) (Fin.snoc (fun i => map hE H hσ (p i)) (pt hE H l) : Fin (n+1) → DIter hE H J) ↔
      (dS hE H I).Large (kap hE H I) fun x => φ.Sat (dS hE H I) (Fin.snoc p x : Fin (n+1) → DIter hE H I) := by
  let M := dm hE H
  choose F hF using fun i => exists_cl (p i)
  obtain rfl : (fun i => cl hE H (F i)) = p := funext hF
  obtain ⟨k, a, f, hf, e⟩ := common hE F
  -- the relation on κ^{k+1}
  let R : Set (Fin (k+1) → Iio c) := {t | φ.Sat (ZV V) (Fin.snoc (fun i => f i (t ∘ Fin.castSucc)) (place (t (Fin.last k)).1).toZFSet : Fin (n+1) → ZFSet.{u})}
  have hR : R ∈ M.rel (k+1) := by
    have h1 : ∀ i, SFun V ((Fin.snoc (fun i t => f i (t ∘ Fin.castSucc)) (fun t => (place (t (Fin.last k)).1).toZFSet) : Fin (n+1) → (Fin (k+1) → Iio c) → ZFSet.{u}) i) := by
      refine Fin.lastCases ?_ fun i => ?_
      · rw [Fin.snoc_last]; exact sfun_co hE _
      · rw [Fin.snoc_castSucc]; exact SFun.re hE (hf i) _
    have h2 := rl_of hE h1 (Q := φ.Sat (ZV V)) (haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hE⟩; Bq.fm φ)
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
  have left : φ.Sat (dS hE H J) (Fin.snoc (fun i => map hE H hσ (cl hE H (F i))) (pt hE H l) : Fin (n+1) → DIter hE H J) ↔
      M.ae {s : I → Iio c | {x | sn (s ∘ a) x ∈ R} ∈ M.D} := by
    let pt : SName c V J := ⟨fun s => (place (s l).1).toZFSet, 1, _, fun _ => l, sfun_co hE 0, rfl⟩
    have e1 : (Fin.snoc (fun i => map hE H hσ (cl hE H (F i))) (Ale.pt hE H l) : Fin (n+1) → DIter hE H J) =
        fun i => cl hE H ((Fin.snoc (fun i => sname σ (F i)) pt : Fin (n+1) → SName c V J) i) := by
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
  obtain ⟨g, hg, kg⟩ := sep_fun hE hf (sfun_cst hE (kap_lev hE)) (R := fun S x => φ.Sat S x) ⟨φ, fun _ _ => Iff.rfl⟩
  let U : SName c V I := ⟨fun s => g (s ∘ a), k, g, a, hg, rfl⟩
  let kn : SName c V I := ⟨fun _ => (place c).toZFSet, 0, fun _ => (place c).toZFSet, Fin.elim0, sfun_cst hE (kap_lev hE), rfl⟩
  have fs (s : I → Iio c) : (fun i => (F i).1 s) = fun i => f i (s ∘ a) := funext fun i => congrFun (e i) s
  have big (s : I → Iio c) : {x | sn (s ∘ a) x ∈ R} ∈ M.D ↔ U.1 s ∈ V := by
    refine (mem_dfil hE H (RL.sec hE hR (s ∘ a))).trans (iff_of_eq (congrArg (· ∈ V) (ZFSet.ext fun z => ?_)))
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
  have set_iff (W : SName c V I) : (∀ x, mem hE H I x (cl hE H W) ↔ mem hE H I x (kap hE H I) ∧
      φ.Sat (dS hE H I) (Fin.snoc (fun i => cl hE H (F i)) x : Fin (n+1) → DIter hE H I)) ↔ Lg hE H I {s | W.1 s = U.1 s} := by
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
    exact ⟨cl hE H U, (set_iff U).mpr (ae_of_forall _ fun _ => rfl), h⟩
  · rintro ⟨w, h1, h2⟩
    obtain ⟨W, rfl⟩ := exists_cl w
    have h2 : Lg hE H I {s | W.1 s ∈ V} := h2
    refine AE.mono (AE.inter h2 ((set_iff W).mp h1)) fun s hs => ?_
    have e1 : W.1 s = U.1 s := hs.2
    have e2 : W.1 s ∈ V := hs.1
    change U.1 s ∈ V
    rwa [← e1]

/-- The same for a relation given by a bounded formula. -/
theorem last_bd {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin (n+1) → S.M) → Prop} (hQ : Bd (n+1) Q) (p : Fin n → DIter hE H I) :
    Q (dS hE H J) (Fin.snoc (fun i => map hE H hσ (p i)) (pt hE H l) : Fin (n+1) → DIter hE H J) ↔
      (dS hE H I).Large (kap hE H I) fun x => Q (dS hE H I) (Fin.snoc p x : Fin (n+1) → DIter hE H I) := by
  obtain ⟨φ, e⟩ := hQ
  simp only [e]
  exact last_large hE H hσ hl φ p

end LastC

include H in
/-- **A function of one more coordinate, as a function to functions on κ.** -/
theorem graph_name {n : ℕ} (b : Fin n → I) {f : (Fin (n+1) → Iio c) → ZFSet.{u}} (hf : SFun V f) : ∃ G : SName c V I,
    (∀ s z, z ∈ G.1 s ↔ ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (f (sn (s ∘ b) x))) ∧
      (dS hE H I).Fn (cl hE H G) (kap hE H I) := by
  obtain ⟨g, hg, kg⟩ := graph_fun hE hf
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
theorem split_last (cov : ∀ j, j = l ∨ ∃ i, σ i = j) (F : SName c V J) (hE : Order.IsSuccLimit (typeLT A)) :
    ∃ (n : ℕ) (b : Fin n → I) (f : (Fin (n+1) → Iio c) → ZFSet.{u}), SFun V f ∧ ∀ s, F.1 s = f (sn (s ∘ σ ∘ b) (s l)) := by
  obtain ⟨n, f, a, ha, hf, e⟩ := incr hE F.2
  have all (k : ∀ i, a i ≠ l) : ∃ (n : ℕ) (b : Fin n → I) (f : (Fin (n+1) → Iio c) → ZFSet.{u}), SFun V f ∧ ∀ s, F.1 s = f (sn (s ∘ σ ∘ b) (s l)) := by
    choose b hb using fun i => (cov (a i)).resolve_left (k i)
    refine ⟨n, b, fun t => f (t ∘ Fin.castSucc), SFun.re hE hf _, fun s => ?_⟩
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
theorem iter_succ (cov : ∀ j, j = l ∨ ∃ i, σ i = j) : ∃ ev : {f : DIter hE H I // (dS hE H I).Fn f (kap hE H I)} → DIter hE H J,
    (dS hE H I).IsUlt (kap hE H I) (dS hE H J) (map hE H hσ) (pt hE H l) ev ∧
      ∀ f, (dS hE H J).Vl (map hE H hσ f.1) (pt hE H l) (ev f) := by
  have fnJ (f : {f : DIter hE H I // (dS hE H I).Fn f (kap hE H I)}) : (dS hE H J).Fn (map hE H hσ f.1) (kap hE H J) :=
    (map_bd hE H hσ bd_fn ![f.1, kap hE H I]).mpr f.2
  choose ev hev uniq using fun f => (fnJ f).1 (pt hE H l) (pt_kap hE H l)
  -- a function f of M_I such that all f(x) = q(x) in M_I for a bounded formula
  have val {f : DIter hE H I} (hf : (dS hE H I).Fn f (kap hE H I)) {p : DIter hE H J}
      (h : (dS hE H J).Vl (map hE H hσ f) (pt hE H l) p) : ev ⟨f, hf⟩ = p := (uniq ⟨f, hf⟩ p h).symm
  refine ⟨ev, ⟨fun p => ?_, fun f g => ?_, fun f g => ?_, fun f => ?_, fun p => ?_, ?_⟩, hev⟩
  · obtain ⟨F, rfl⟩ := exists_cl p
    obtain ⟨n, b, f, hf, e⟩ := split_last hl cov F hE
    obtain ⟨G, kG, fG⟩ := graph_name hE H b hf
    refine ⟨⟨_, fG⟩, val fG ?_⟩
    let pt : SName c V J := ⟨fun s => (place (s l).1).toZFSet, 1, _, fun _ => l, sfun_co hE 0, rfl⟩
    refine (los_bd hE H (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![sname σ G, pt, F]).mpr (ae_of_forall _ fun s => ?_)
    change (ZV V).Vl (G.1 (s ∘ σ)) (place (s l).1).toZFSet (F.1 s)
    rw [vlZ, kG, e]
    exact ⟨s l, rfl⟩
  · have key : ev f = ev g ↔ ∃ y, (dS hE H J).Vl (map hE H hσ f.1) (pt hE H l) y ∧ (dS hE H J).Vl (map hE H hσ g.1) (pt hE H l) y :=
      ⟨fun e => ⟨_, hev f, e ▸ hev g⟩, fun ⟨y, h1, h2⟩ => (uniq f y h1).symm.trans (uniq g y h2)⟩
    exact key.trans (last_bd hE H hσ hl bd_eq₂ ![f.1, g.1])
  · have key : mem hE H J (ev f) (ev g) ↔ ∃ y, (dS hE H J).Vl (map hE H hσ f.1) (pt hE H l) y ∧
        ∃ z, (dS hE H J).Vl (map hE H hσ g.1) (pt hE H l) z ∧ (dS hE H J).E y z :=
      ⟨fun e => ⟨_, hev f, _, hev g, e⟩, fun ⟨y, h1, z, h2, h3⟩ => by rw [uniq f y h1, uniq g z h2] at h3; exact h3⟩
    exact key.trans (last_bd hE H hσ hl bd_mem₂ ![f.1, g.1])
  · have key : big hE H J (ev f) ↔ ∃ y, (dS hE H J).Vl (map hE H hσ f.1) (pt hE H l) y ∧ (dS hE H J).P y :=
      ⟨fun e => ⟨_, hev f, e⟩, fun ⟨y, h1, h2⟩ => by rw [uniq f y h1] at h2; exact h2⟩
    exact key.trans (last_bd hE H hσ hl bd_big₁ ![f.1])
  · -- constants
    obtain ⟨F, rfl⟩ := exists_cl p
    obtain ⟨n, f, a, hf, e⟩ := F.2
    obtain ⟨G, kG, fG⟩ := graph_name hE H a (SFun.re hE hf Fin.castSucc)
    have hQ : Bd.{u+1} 3 fun S x => ∀ y, S.E y (x 1) → S.Vl (x 0) y (x 2) :=
      Bd.all ⟨1, fun _ _ => rfl⟩ (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)
    have h1 : ∀ x, mem hE H I x (kap hE H I) → (dS hE H I).Vl (cl hE H G) x (cl hE H F) := by
      refine (los_bd hE H hQ ![G, kname hE I, F]).mpr (ae_of_forall _ fun s => ?_)
      change ∀ y, y ∈ (place c).toZFSet → (ZV V).Vl (G.1 s) y (F.1 s)
      intro y hy
      obtain ⟨x, rfl⟩ := mem_kap.mp hy
      rw [vlZ, kG, e]
      refine ⟨x, congrArg (ZFSet.pair _) (congrArg f (funext fun i => ?_))⟩
      change _ = Fin.snoc (α := fun _ => Iio c) (s ∘ a) x i.castSucc
      rw [Fin.snoc_castSucc]
    refine ⟨⟨_, fG⟩, h1, val fG ?_⟩
    exact (map_bd hE H hσ hQ ![cl hE H G, kap hE H I, cl hE H F]).mpr h1 _ (pt_kap hE H l)
  · -- the identity
    obtain ⟨G, kG, fG⟩ := graph_name hE H (Fin.elim0 : Fin 0 → I) (sfun_co hE (Fin.last 0))
    have hQ : Bd.{u+1} 2 fun S x => ∀ y, S.E y (x 1) → S.Vl (x 0) y y :=
      Bd.all ⟨1, fun _ _ => rfl⟩ (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)
    have h1 : ∀ x, mem hE H I x (kap hE H I) → (dS hE H I).Vl (cl hE H G) x x := by
      refine (los_bd hE H hQ ![G, kname hE I]).mpr (ae_of_forall _ fun s => ?_)
      change ∀ y, y ∈ (place c).toZFSet → (ZV V).Vl (G.1 s) y y
      intro y hy
      obtain ⟨x, rfl⟩ := mem_kap.mp hy
      rw [vlZ, kG]
      refine ⟨x, congrArg (ZFSet.pair _) ?_⟩
      change _ = (place (Fin.snoc (α := fun _ => Iio c) (s ∘ Fin.elim0) x (Fin.last 0)).1).toZFSet
      rw [Fin.snoc_last]
    refine ⟨⟨_, fG⟩, h1, val fG ?_⟩
    exact (map_bd hE H hσ hQ ![cl hE H G, kap hE H I]).mpr h1 _ (pt_kap hE H l)

end Succ

section Limit
variable {σ : I → J} (hσ : StrictMono σ)

/-- An element of M_J is in the image of M_I if its coordinates are. -/
theorem map_range {n : ℕ} (F : SName c V J) (f : (Fin n → Iio c) → ZFSet.{u}) (a : Fin n → J) (hf : SFun V f) (e : F.1 = fun s => f (s ∘ a))
    (h : ∀ i, ∃ k, σ k = a i) : ∃ x, map hE H hσ x = cl hE H F := by
  choose b hb using h
  refine ⟨cl hE H ⟨fun s => f (s ∘ b), n, f, b, hf, rfl⟩, cl_eq.mpr (ae_of_forall _ fun s => ?_)⟩
  change f ((s ∘ σ) ∘ b) = F.1 s
  rw [e]
  exact congrArg f (funext fun i => congrArg s (hb i))

/-- An isomorphism of the orders gives an isomorphism of the iterates. -/
theorem iso_of_surj (hs : Function.Surjective σ) : ∃ i : Iso (dS hE H I) (dS hE H J), ∀ x, i.e x = map hE H hσ x :=
  ⟨⟨Equiv.ofBijective (map hE H hσ) ⟨map_inj hE H hσ, fun p => by
    obtain ⟨F, rfl⟩ := exists_cl p
    obtain ⟨n, f, a, hf, e⟩ := F.2
    exact map_range hE H hσ F f a hf e fun i => hs _⟩, fun x y => (map_mem hE H hσ x y).symm, fun x => (map_big hE H hσ x).symm⟩, fun _ => rfl⟩

end Limit
end Step

/-! ### The iteration -/

section Main
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (W : Type u) [LinearOrder W]

/-- **The structures M_a along the initial parts of W**, with the maps given by the inclusions and with the points κ_a. -/
noncomputable def iterD : IterData (levS A V) W where
  S a := dS hE H (Iio a)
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
    exact ⟨cst_bijective hE H (Iio a), fun x y => (lg_const hE H (x.1 ∈ y.1)).symm, fun x => (lg_const hE H (x.1 ∈ V)).symm⟩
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
theorem iter_iterOf : IterOf (S₀ := levS A V) (kp V c) W (dS hE H W) := by
  obtain ⟨i, -⟩ := iso_of_surj hE H (I := W) (J := Iio (⊤ : WithTop W)) (σ := fun i => ⟨(i : WithTop W), WithTop.coe_lt_top i⟩)
    (fun _ _ k => WithTop.coe_lt_coe.mpr k) fun j => by
      obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp (show j.1 < ⊤ from j.2).ne
      exact ⟨i, Subtype.ext hi⟩
  exact ⟨iterD hE H (WithTop W), iter_isIter hE H _, ⟨i.symm⟩⟩

/-- **Characterization.** For a well-order W. -/
theorem iter_iff [WellFoundedLT W] (N : Str.{u+1}) : IterOf (S₀ := levS A V) (kp V c) W N ↔ Nonempty (Iso (dS hE H W) N) :=
  ⟨fun h => (iter_iterOf hE H W).unique h, fun ⟨i⟩ => (iter_iterOf hE H W).iso i⟩

end Main

/-! ### The theorems for iterated ultrapowers -/

section Theorems
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
/-- **Theorem.** δ a limit, V is normal on κ for the sets and functions in L_δ[V], and N is a well-founded iterated ultrapower
of (L_δ[V], ∈, V) along a well-order W. Then N is isomorphic to (L_δ'[V'], ∈, V'), where δ' ≥ δ has δ' a limit and V' is
normal on κ' for the sets and functions in L_δ'[V']. -/
theorem ultrapower_level (W : Type u) [LinearOrder W] [WellFoundedLT W] {N : Str.{u+1}} (hN : IterOf (S₀ := levS A V) (kp V c) W N) (wf : WellFounded N.E) :
    ∃ (δ' κ' : Ordinal.{u}) (V' : Set ZFSet.{u}), Order.IsSuccLimit δ' ∧ typeLT A ≤ δ' ∧ κ' < δ' ∧ NormalAt V' κ' δ' ∧ Nonempty (Iso N (levZ V' δ')) := by
  obtain ⟨i⟩ := (iter_iff hE H W N).mp hN
  obtain ⟨δ', κ', V', e, h1, h2, h3, -, h4, h5, h6, -, -⟩ := iterate_map hE H W (i.wf wf)
  exact ⟨δ', κ', V', h1, h2, h3, h4, ⟨i.symm.trans ⟨e, h5, h6⟩⟩⟩

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

include hE H r h in
/-- **Theorem.** The same for length θ, θ regular, uncountable and larger than |δ|: N is isomorphic to (L_δ'[C_θ], ∈, C_θ), where C_θ is the family of
the subsets of θ that contain a club. -/
theorem ultrapower_theta (hA : #A < θ) {N : Str.{u+1}} (hN : IterOf (S₀ := levS A V) (kp V c) (Stage θ) N) (wf : WellFounded N.E) :
    ∃ δ' : Ordinal.{u}, Order.IsSuccLimit δ' ∧ typeLT A ≤ δ' ∧ θ.ord < δ' ∧ NormalAt (clubZ θ) θ.ord δ' ∧ Nonempty (Iso N (levZ (clubZ θ) δ')) ∧
      (typeLT A = place c + ω → δ' = θ.ord + ω) := by
  obtain ⟨i⟩ := (iter_iff hE H (Stage θ) N).mp hN
  obtain ⟨δ', h1, h2, h3, h4, ⟨k⟩, h5⟩ := theta_level hE H r h (dm_size hE H h hA) (i.wf wf)
  exact ⟨δ', h1, h2, h3, h4, ⟨i.symm.trans k⟩, h5⟩

include hE H r h in
/-- **Comparison.** -/
theorem compare_theta {B : Type u} [LinearOrder B] [WellFoundedLT B] {d : B} {V' : Set ZFSet.{u}} (hE' : Order.IsSuccLimit (typeLT B)) (H' : NormalAt V' (place d) (typeLT B))
    (hA : #A < θ) (hB : #B < θ) {N N' : Str.{u+1}} (hN : IterOf (S₀ := levS A V) (kp V c) (Stage θ) N) (hN' : IterOf (S₀ := levS B V') (kp V' d) (Stage θ) N')
    (wf : WellFounded N.E) (wf' : WellFounded N'.E) : (∃ j : N.M → N'.M, Str.Init j) ∨ ∃ j : N'.M → N.M, Str.Init j := by
  obtain ⟨E, -, -, -, -, ⟨i⟩, -⟩ := ultrapower_theta hE H r h hA hN wf
  obtain ⟨E', -, -, -, -, ⟨i'⟩, -⟩ := ultrapower_theta hE' H' r h hB hN' wf'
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

end Theorems

end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
