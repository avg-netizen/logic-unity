import LogicUnity.CrossRepo.RoadCrossRootMainPlainIterUnique
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMoreProof

/-!
# The iterates of the library are iterates by the plain definition

δ is a closed limit (`LimC`, that is ω^(ω^a) for a limit a), V is normal for L_δ[V], W is any linear order.

`fun_name`: a function f of n variables on κ in L_δ[V], in curried form, is a function G : κⁿ → L_δ[V] whose graph is in L_δ[V]; its value at the points κ_b₁, …, κ_bₙ, computed in the
iterate, is the class of s ↦ G(s(b₁), …, s(bₙ)). `name_fun`: each such G comes from an f. `largeN_iff`: "for almost all x₁, …, for almost all xₙ" is the product measure of the library.
`dsit_at`: **the iterate of the library along W is an iterate**. `iterD_at`: the same for the system.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_lt place_inj NormalAt LimC SFun SName ZV Bd mem_kap vlZ prZ bd_vl bd_pr mem_zs zs ZL dm RL sfun_of sfun_co sfun_cst sfun_bounded rl_of rl_sect mem_dfil)
open MainCoitPart.Rel (Lev lev_transitive lev_mono right_mem Dl)
open MainCoitPart.Dir (kp cst cl pt cl_eq exists_cl los_bd graph_fun Lg lg_const)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Level
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

/-! ### Pairs and values in a transitive level -/

/-- L_δ[V] as a structure. -/
abbrev levA (A : Type u) [LinearOrder A] [WellFoundedLT A] (V : Set ZFSet.{u}) : Str.{u+1} := on (Lev V (typeLT A)) V

theorem levA_bd {n : ℕ} {Q : ∀ S : MainCoitPart.Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (x : Fin n → Lev V (typeLT A)) :
    Q (lib (levA A V)) x ↔ Q (ZV V) fun i => (x i).1 := by
  obtain ⟨φ, e⟩ := hQ
  rw [e, e]
  exact MainCoitPart.Stg.trans_sat (lev_transitive (V := V) (typeLT A)) φ x

theorem levA_pair (p x y : Lev V (typeLT A)) : (levA A V).Pair p x y ↔ p.1 = ZFSet.pair x.1 y.1 :=
  (pair_iff.trans (levA_bd (bd_pr ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![p, x, y])).trans prZ

theorem levA_val (f x y : Lev V (typeLT A)) : (levA A V).Val f x y ↔ ZFSet.pair x.1 y.1 ∈ f.1 :=
  (val_iff.trans (levA_bd (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![f, x, y])).trans vlZ

variable (V) in
/-- An element of κ as an element of L_δ[V]. -/
noncomputable def elK (x : Iio c) : Lev V (typeLT A) := MainCoitPart.Dir.od V (typein_lt_type _ x.1)

theorem elK_mem (x : Iio c) : (levA A V).E (elK V x) (kp V c) := mem_kap.mpr ⟨x, rfl⟩
theorem of_mem {x : Lev V (typeLT A)} (h : (levA A V).E x (kp V c)) : ∃ y : Iio c, x = elK V y := by
  obtain ⟨y, e⟩ := mem_kap.mp h
  exact ⟨y, Subtype.ext e⟩
theorem of_mems {n : ℕ} {x : Fin n → Lev V (typeLT A)} (h : ∀ i, (levA A V).E (x i) (kp V c)) : ∃ t : Fin n → Iio c, x = fun i => elK V (t i) := by
  choose t ht using fun i => of_mem (h i)
  exact ⟨t, funext ht⟩

/-! ### Curried functions and functions with a graph in the level -/

variable (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (W : Type u) [LinearOrder W]

/-- The class of s ↦ G(s ∘ b). -/
def nameAt {n : ℕ} {G : (Fin n → Iio c) → ZFSet.{u}} (hG : SFun V G) (b : Fin n → W) : (dsit hE H W).M := cl hE.lims H ⟨fun s => G (s ∘ b), n, G, b, hG, rfl⟩

theorem dsit_val (F X Y : SName c V W) : (dsit hE H W).Val (cl hE.lims H F) (cl hE.lims H X) (cl hE.lims H Y) ↔
    Lg hE.lims H W {s | ZFSet.pair (X.1 s) (Y.1 s) ∈ F.1 s} := by
  have h := los_bd hE H (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![F, X, Y]
  refine (val_iff (S := dsit hE H W)).trans (Iff.trans h (iff_of_eq (congrArg _ (Set.ext fun s => ?_))))
  exact vlZ

include hE H in
/-- **A curried function in the level, as a function of tuples and as a name.** -/
theorem fun_name (n : ℕ) (f : Lev V (typeLT A)) (hf : (levA A V).FunN n f (kp V c)) : ∃ (G : (Fin n → Iio c) → ZFSet.{u}) (hG : SFun V G),
    (∀ (t : Fin n → Iio c) (y : Lev V (typeLT A)), (levA A V).ValN f (fun i => elK V (t i)) y ↔ y.1 = G t) ∧
      ∀ (W : Type u) [LinearOrder W] (b : Fin n → W) (y : (dsit hE H W).M), (dsit hE H W).ValN (cst hE H W f) (fun i => pt hE H (b i)) y ↔ y = nameAt hE H W hG b := by
  induction n with
  | zero =>
    refine ⟨fun _ => f.1, sfun_cst hE.lims f.2, fun t y => ?_, fun W _ b y => ?_⟩
    · exact ⟨fun e => congrArg Subtype.val (Eq.symm e), fun e => Subtype.ext (Eq.symm e)⟩
    · exact ⟨fun e => Eq.symm e, fun e => Eq.symm e⟩
  | succ n ih =>
    obtain ⟨G, hG, h1, h2⟩ := ih hf.1
    have fn (t : Fin n → Iio c) : (levA A V).Fun ⟨G t, hG.into t⟩ (kp V c) := hf.2 _ (fun i => elK_mem _) _ ((h1 t _).mpr rfl)
    choose F hF uF using fun t : Fin (n+1) → Iio c => (fn (t ∘ Fin.castSucc)).1 (elK V (t (Fin.last n))) (elK_mem _)
    have hF' (t) : ZFSet.pair (place (t (Fin.last n)).1).toZFSet (F t).1 ∈ G (t ∘ Fin.castSucc) := (levA_val _ _ _).mp (hF t)
    have uF' (t) (y : ZFSet.{u}) (hy : ZFSet.pair (place (t (Fin.last n)).1).toZFSet y ∈ G (t ∘ Fin.castSucc)) : y = (F t).1 := by
      have my : y ∈ Lev V (typeLT A) := right_mem (lev_transitive (V := V) _) (lev_transitive (V := V) _ _ (hG.into _) _ hy)
      exact congrArg Subtype.val (uF t ⟨y, my⟩ ((levA_val _ _ _).mpr hy))
    have sF : SFun V fun t => (F t).1 := by
      obtain ⟨a, ha, bd⟩ := sfun_bounded hE.lims hG
      refine sfun_of hE.lims (F := ![fun t => (place (t (Fin.last n)).1).toZFSet, fun t => G (t ∘ Fin.castSucc)])
        (Fin.forall_fin_two.mpr ⟨sfun_co hE.lims _, hG.re hE.lims _⟩) ha (fun t => right_mem (lev_transitive (V := V) a) (lev_transitive (V := V) a _ (bd _) _ (hF' t)))
        (Q := fun _ v => ZFSet.pair (v 0) (v 2) ∈ v 1) (fun b _ _ => Dl.at (lev_transitive b) 1 0 2) fun b _ _ t y _ => ?_
      exact ⟨uF' t y, fun e => by rw [e]; exact hF' t⟩
    refine ⟨fun t => (F t).1, sF, fun t y => ?_, fun W _ b y => ?_⟩
    · constructor
      · rintro ⟨g, hg, hy⟩
        have e := (h1 (t ∘ Fin.castSucc) g).mp hg
        refine uF' t y.1 ?_
        rw [← e]; exact (levA_val _ _ _).mp hy
      · intro e
        refine ⟨⟨G (t ∘ Fin.castSucc), hG.into _⟩, (h1 (t ∘ Fin.castSucc) _).mpr rfl, (levA_val _ _ _).mpr ?_⟩
        rw [e]; exact hF' t
    · constructor
      · rintro ⟨g, hg, hy⟩
        obtain rfl := (h2 W (b ∘ Fin.castSucc) g).mp hg
        obtain ⟨Y, rfl⟩ := exists_cl y
        refine cl_eq.mpr (MainCoitPart.AE.mono ((dsit_val hE H W _ _ _).mp hy) fun s hs => ?_)
        exact uF' (s ∘ b) _ hs
      · rintro rfl
        refine ⟨nameAt hE H W hG (b ∘ Fin.castSucc), (h2 W (b ∘ Fin.castSucc) _).mpr rfl, (dsit_val hE H W _ _ _).mpr (MainCoitPart.ae_of_forall _ fun s => ?_)⟩
        exact hF' (s ∘ b)
include hE in
/-- **Each function of tuples in the level has a curried form.** -/
theorem name_fun (n : ℕ) {G : (Fin n → Iio c) → ZFSet.{u}} (hG : SFun V G) : ∃ f : Lev V (typeLT A), (levA A V).FunN n f (kp V c) ∧
    ∀ (t : Fin n → Iio c) (y : Lev V (typeLT A)), (levA A V).ValN f (fun i => elK V (t i)) y ↔ y.1 = G t := by
  induction n with
  | zero =>
    refine ⟨⟨G Fin.elim0, hG.into _⟩, trivial, fun t y => ?_⟩
    rw [show t = Fin.elim0 from Subsingleton.elim _ _]
    exact ⟨fun e => congrArg Subtype.val (Eq.symm e), fun e => Subtype.ext (Eq.symm e)⟩
  | succ n ih =>
    obtain ⟨g, hg, kg⟩ := graph_fun hE.lims hG
    obtain ⟨f, hf, kf⟩ := ih hg
    have at_ (t : Fin n → Iio c) (x : Iio c) (y : ZFSet.{u}) : ZFSet.pair (place x.1).toZFSet y ∈ g t ↔ y = G (MainCoitPart.sn t x) := by
      rw [kg]
      constructor
      · rintro ⟨x', e⟩
        obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
        rw [show x = x' from Subtype.ext (place_inj (Ordinal.toZFSet_injective e1))]; exact e2
      · rintro rfl; exact ⟨x, rfl⟩
    refine ⟨f, ⟨hf, fun x hx g' hg' => ?_⟩, fun t y => ?_⟩
    · obtain ⟨t, rfl⟩ := of_mems hx
      have e : g'.1 = g t := (kf t g').mp hg'
      refine ⟨fun x hx => ?_, fun p hp => ?_⟩
      · obtain ⟨x, rfl⟩ := of_mem hx
        refine ⟨⟨G (MainCoitPart.sn t x), hG.into _⟩, (levA_val _ _ _).mpr (by rw [e]; exact (at_ t x _).mpr rfl), fun y hy => Subtype.ext ?_⟩
        have := (levA_val _ _ _).mp hy
        rw [e] at this; exact (at_ t x _).mp this
      · have hp : p.1 ∈ g'.1 := hp
        rw [e, kg] at hp
        obtain ⟨x, hp⟩ := hp
        exact ⟨elK V x, elK_mem x, ⟨G (MainCoitPart.sn t x), hG.into _⟩, (levA_pair _ _ _).mpr hp⟩
    · constructor
      · rintro ⟨g', hg', hy⟩
        have e : g'.1 = g (t ∘ Fin.castSucc) := (kf (t ∘ Fin.castSucc) g').mp hg'
        have := (levA_val _ _ _).mp hy
        rw [e] at this
        rw [(at_ _ _ _).mp this]; exact congrArg G (MainCoitPart.sn_init t)
      · intro e
        refine ⟨⟨g (t ∘ Fin.castSucc), hg.into _⟩, (kf (t ∘ Fin.castSucc) _).mpr rfl, (levA_val _ _ _).mpr ((at_ _ _ _).mpr ?_)⟩
        rw [e]; exact (congrArg G (MainCoitPart.sn_init t)).symm

include hE H in
/-- The names of the library are the values of the curried functions. -/
theorem name_val (n : ℕ) {G : (Fin n → Iio c) → ZFSet.{u}} (hG : SFun V G) : ∃ f : Lev V (typeLT A), (levA A V).FunN n f (kp V c) ∧
    ∀ (W : Type u) [LinearOrder W] (b : Fin n → W) (y : (dsit hE H W).M), (dsit hE H W).ValN (cst hE H W f) (fun i => pt hE H (b i)) y ↔ y = nameAt hE H W hG b := by
  obtain ⟨f, hf, kf⟩ := name_fun hE n hG
  obtain ⟨G', hG', h1, h2⟩ := fun_name hE H n f hf
  obtain rfl : G = G' := funext fun t => (h1 t ⟨G t, hG.into t⟩).mp ((kf t _).mpr rfl)
  exact ⟨f, hf, h2⟩

/-! ### The product measure -/

include H in
theorem large_iff' {X : Set (Iio c)} (hX : ZL V X) {P : Lev V (typeLT A) → Prop} (e : ∀ x : Iio c, P (elK V x) ↔ x ∈ X) : (levA A V).Large (kp V c) P ↔ zs c X ∈ V := by
  constructor
  · rintro ⟨u, h1, h2⟩
    have : u.1 = zs c X := by
      ext z
      rw [mem_zs]
      constructor
      · intro hz
        obtain ⟨hk, hp⟩ := (h1 ⟨z, lev_transitive (V := V) _ _ u.2 _ hz⟩).mp hz
        obtain ⟨x, ex⟩ := of_mem hk
        rw [ex] at hp
        exact ⟨x, (e x).mp hp, congrArg Subtype.val ex⟩
      · rintro ⟨x, hx, rfl⟩
        exact (h1 (elK V x)).mpr ⟨elK_mem x, (e x).mpr hx⟩
    rw [← this]; exact h2
  · intro h
    refine ⟨⟨zs c X, hX⟩, fun z => ?_, h⟩
    constructor
    · intro hz
      obtain ⟨x, hx, ex⟩ := mem_zs.mp hz
      obtain rfl : z = elK V x := Subtype.ext ex
      exact ⟨elK_mem x, (e x).mpr hx⟩
    · rintro ⟨hk, hp⟩
      obtain ⟨x, rfl⟩ := of_mem hk
      exact mem_zs.mpr ⟨x, (e x).mp hp, rfl⟩

/-- **"For almost all x₁, …, for almost all xₙ" is the product measure**, for relations in L_δ[V]. -/
theorem largeN_iff (n : ℕ) {R : Set (Fin n → Iio c)} (hR : RL V R) {P : (Fin n → Lev V (typeLT A)) → Prop} (e : ∀ t : Fin n → Iio c, P (fun i => elK V (t i)) ↔ t ∈ R)
    {a : Fin n → W} (ha : StrictMono a) : (levA A V).LargeN (kp V c) n P ↔ Lg hE.lims H W {s | s ∘ a ∈ R} := by
  induction n with
  | zero =>
    have q : {s : W → Iio c | s ∘ a ∈ R} = {_s | P Fin.elim0} := Set.ext fun s => by
      refine (e (s ∘ a)).symm.trans (iff_of_eq (congrArg P (Subsingleton.elim _ _)))
    rw [q, lg_const]; exact Iff.rfl
  | succ n ih =>
    have sec := rl_sect hE.lims hR
    refine (ih (P := fun x => (levA A V).Large (kp V c) fun y => P (Fin.snoc x y)) sec.2 (fun t => ?_) (a := a ∘ Fin.castSucc) (ha.comp (Fin.strictMono_castSucc))).trans ?_
    · refine large_iff' H (hR.sec hE.lims t) fun x => (iff_of_eq (congrArg P (funext fun i => ?_))).trans (e (MainCoitPart.sn t x))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    · have h1 := (dm hE.lims H).ae_last (R := R) hR (a := a ∘ Fin.castSucc) (i := a (Fin.last n)) fun i => ha (Fin.castSucc_lt_last i)
      have q1 : {s : W → Iio c | MainCoitPart.sn (s ∘ a ∘ Fin.castSucc) (s (a (Fin.last n))) ∈ R} = {s | s ∘ a ∈ R} := Set.ext fun s => by
        change MainCoitPart.sn _ _ ∈ R ↔ _; rw [MainCoitPart.sn_comp]; exact Iff.rfl
      have q2 : {s : W → Iio c | {x | MainCoitPart.sn (s ∘ a ∘ Fin.castSucc) x ∈ R} ∈ (dm hE.lims H).D} =
          {s | s ∘ a ∘ Fin.castSucc ∈ {t : Fin n → Iio c | zs c {x | MainCoitPart.sn t x ∈ R} ∈ V}} := Set.ext fun s => mem_dfil hE.lims H (hR.sec hE.lims _)
      rw [q1, q2] at h1
      exact h1.symm

/-! ### The theorem -/

/-- **The iterate of the library is an iterate by the plain definition**, along every linear order. -/
theorem dsit_at : IsIterateAt (S₀ := levA A V) (kp V c) W (dsit hE H W) (cst hE H W) (pt hE H) := by
  have two {n p q : ℕ} {a : Fin n → W} {d : Fin p → Fin n} {e : Fin q → Fin n} {f g : Lev V (typeLT A)} {y z : (dsit hE H W).M} (ha : StrictMono a)
      (hf : (levA A V).FunN p f (kp V c)) (hg : (levA A V).FunN q g (kp V c)) (hy : (dsit hE H W).ValN (cst hE H W f) (fun i => pt hE H (a (d i))) y)
      (hz : (dsit hE H W).ValN (cst hE H W g) (fun i => pt hE H (a (e i))) z) {Q : (Fin 2 → ZFSet.{u}) → Prop} (hQ : ∀ b, Dl V (Lev V b) 2 fun v => Q fun i => (v i).1) :
      ∃ (Y Z : SName c V W), y = cl hE.lims H Y ∧ z = cl hE.lims H Z ∧ (Lg hE.lims H W {s | Q ![Y.1 s, Z.1 s]} ↔ (levA A V).LargeN (kp V c) n fun x =>
        ∃ y z : Lev V (typeLT A), (levA A V).ValN f (fun i => x (d i)) y ∧ (levA A V).ValN g (fun i => x (e i)) z ∧ Q ![y.1, z.1]) := by
    obtain ⟨F, hF, f1, f2⟩ := fun_name hE H p f hf
    obtain ⟨G, hG, g1, g2⟩ := fun_name hE H q g hg
    refine ⟨_, _, (f2 W (a ∘ d) y).mp hy, (g2 W (a ∘ e) z).mp hz, ?_⟩
    have hR : RL V {t : Fin n → Iio c | Q ![F (t ∘ d), G (t ∘ e)]} := by
      have := rl_of hE.lims (F := ![fun t => F (t ∘ d), fun t => G (t ∘ e)]) (Fin.forall_fin_two.mpr ⟨hF.re hE.lims d, hG.re hE.lims e⟩) hQ
      refine cast (congrArg (RL V) (Set.ext fun t => iff_of_eq (congrArg Q (funext fun i => ?_)))) this
      match i with
      | 0 => rfl
      | 1 => rfl
    refine (largeN_iff hE H W n hR (fun t => ?_) ha).symm
    constructor
    · rintro ⟨y, z, h1, h2, h3⟩
      rw [(f1 (t ∘ d) y).mp h1, (g1 (t ∘ e) z).mp h2] at h3; exact h3
    · intro h
      exact ⟨⟨F (t ∘ d), hF.into _⟩, ⟨G (t ∘ e), hG.into _⟩, (f1 (t ∘ d) _).mpr rfl, (g1 (t ∘ e) _).mpr rfl, h⟩
  refine ⟨fun n f b hf => ?_, fun y => ?_, ?_, fun n p q a d e f g y z ha hf hg hy hz => ?_, fun n p q a d e f g y z ha hf hg hy hz => ?_, fun n p a d f y ha hf hy => ?_⟩
  · obtain ⟨G, hG, -, h2⟩ := fun_name hE H n f hf
    exact ⟨_, (h2 W b _).mpr rfl⟩
  · obtain ⟨⟨F, n, G, b, hG, rfl⟩, rfl⟩ := exists_cl y
    obtain ⟨f, hf, kf⟩ := name_val hE H n hG
    exact ⟨n, f, b, hf, (kf W b _).mpr rfl⟩
  · obtain ⟨f, hf, kf⟩ := name_fun hE 1 (sfun_co hE.lims (V := V) (c := c) (0 : Fin 1))
    obtain ⟨G, hG, g1, g2⟩ := fun_name hE H 1 f hf
    have eG (t) : G t = (place (t 0).1).toZFSet := ((g1 t ⟨G t, hG.into t⟩).mp ((g1 t _).mpr rfl)) ▸ (kf t _).mp ((g1 t ⟨G t, hG.into t⟩).mpr rfl)
    refine ⟨f, hf.2 Fin.elim0 (fun i => i.elim0) f rfl, fun x hx => ?_, fun a => ?_⟩
    · obtain ⟨x, rfl⟩ := of_mem hx
      exact valN_one.mp ((kf (fun _ => x) (elK V x)).mpr rfl)
    · refine valN_one.mp ((g2 W (fun _ => a) _).mpr ?_)
      exact cl_eq.mpr (MainCoitPart.ae_of_forall _ fun s => (eG (s ∘ fun _ => a)).symm)
  · obtain ⟨Y, Z, rfl, rfl, h⟩ := two ha hf hg hy hz (Q := fun v => v 0 = v 1) fun b => Dl.eq 0 1
    refine cl_eq.trans (h.trans (iff_of_eq (congrArg _ (funext fun x => ?_))))
    exact propext (exists_congr fun y => exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => Subtype.ext_iff.symm)
  · obtain ⟨Y, Z, rfl, rfl, h⟩ := two ha hf hg hy hz (Q := fun v => v 0 ∈ v 1) fun b => Dl.mem 0 1
    exact h
  · obtain ⟨Y, Z, rfl, -, h⟩ := two ha hf hf hy hy (Q := fun v => v 0 ∈ V) fun b => Dl.big 0
    refine Iff.trans h (iff_of_eq (congrArg _ (funext fun x => ?_)))
    exact propext ⟨fun ⟨y, _, h1, _, h3⟩ => ⟨y, h1, h3⟩, fun ⟨y, h1, h3⟩ => ⟨y, y, h1, h1, h3⟩⟩

/-- The system of the library along W, in the plain form. -/
noncomputable def dsys : System (levA A V) W := ofD (MainCoitPart.Dir.iterD hE H W)

theorem dsys_iter : IsIteration (S₀ := levA A V) (kp V c) (dsys hE H W) := iter_of (MainCoitPart.Dir.iter_isIter hE H W)

/-- **The same for the system.** -/
theorem dsys_at : IsIterationAt (S₀ := levA A V) (kp V c) (dsys hE H W) fun _ i => pt hE H i where
  at_ b := dsit_at hE H (Iio b)
  maps a b l n f d y hf hy := by
    obtain ⟨G, hG, -, h2⟩ := fun_name hE H n f hf
    obtain rfl := (h2 (Iio a) d y).mp hy
    exact (h2 (Iio b) (fun i => ⟨(d i).1, lt_of_lt_of_le (d i).2 l⟩) _).mpr rfl

/-- **No point is a constant.** -/
theorem pt_ne_cst (a : W) (x : Lev V (typeLT A)) : pt hE H a ≠ cst hE H W x := fun e => by
  have h : (dm hE.lims H).ae {s : W → Iio c | (place (s a).1).toZFSet = x.1} := cl_eq.mp e
  obtain ⟨s, hs⟩ := (dm hE.lims H).ae_ne h
  have hs : (place (s a).1).toZFSet = x.1 := hs
  have t : (dm hE.lims H).ae {s' : W → Iio c | s' a ∈ Ioi (s a)} :=
    (dm hE.lims H).ae_snoc (a := (Fin.elim0 : Fin 0 → W)) (i := a) (fun i => i.elim0) (fun _ => Ioi (s a)) (MainCoitPart.ae_of_forall _ fun _ => (dm hE.lims H).tail _)
  obtain ⟨s', h1, h2⟩ := (dm hE.lims H).ae_ne (MainCoitPart.AE.inter h t)
  have h1 : (place (s' a).1).toZFSet = x.1 := h1
  have h2 : s a < s' a := h2
  exact h2.ne (Subtype.ext (place_inj (Ordinal.toZFSet_injective (hs.trans h1.symm))))
end Level
end LogicUnity.CrossRepo.PlainMeas
