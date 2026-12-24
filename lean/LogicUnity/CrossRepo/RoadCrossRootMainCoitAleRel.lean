import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleBase

/-!
# The functions and relations on κ that are elements of L_δ[V], for each limit δ

`RL V R`, `SFun V f`, `KF V f` are the notions of `CoitDirRel`. There δ is a limit of limit ordinals; here δ is any limit ordinal, for example κ + ω.
`rl_iff`, `sfun_iff`: R is an element of L_δ[V] if and only if it is given at the tuples by a relation in `Bq`, and f by a function in `BF`. So closure of L_δ[V] under the
operations of logic is closure of `Bq` and `BF`.

`dm`: **the functions κⁿ → κ and the relations on κ in L_δ[V], with the filter of V, are a structure `Measured`**, for V normal at δ and any limit δ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open Rel
open PlainMeas.Jh (p1 p2 p1_pair p2_pair p1_not p2_not)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Parts of pairs, tuples -/

section Tuples
variable {V : Set ZFSet.{u}} {δ : Ordinal.{u}} {k : ℕ} [LE : Fact (Order.IsSuccLimit δ)] {f g : (Fin k → ZFSet.{u}) → ZFSet.{u}}

theorem pair_uu {a b s : ZFSet.{u}} (h : ZFSet.pair a b ∈ s) : a ∈ s.sUnion.sUnion ∧ b ∈ s.sUnion.sUnion := by
  have h1 : ({a, b} : ZFSet.{u}) ∈ s.sUnion := ZFSet.mem_sUnion.mpr ⟨_, h, by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inr rfl⟩
  exact ⟨ZFSet.mem_sUnion.mpr ⟨_, h1, ZFSet.mem_pair.mpr (.inl rfl)⟩, ZFSet.mem_sUnion.mpr ⟨_, h1, ZFSet.mem_pair.mpr (.inr rfl)⟩⟩
theorem pair_u (a b : ZFSet.{u}) : a ∈ (ZFSet.pair a b).sUnion ∧ b ∈ (ZFSet.pair a b).sUnion := by
  have h1 : ({a, b} : ZFSet.{u}) ∈ ZFSet.pair a b := by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inr rfl
  exact ⟨ZFSet.mem_sUnion.mpr ⟨_, h1, ZFSet.mem_pair.mpr (.inl rfl)⟩, ZFSet.mem_sUnion.mpr ⟨_, h1, ZFSet.mem_pair.mpr (.inr rfl)⟩⟩

theorem left_mem {X : Set ZFSet.{u}} (t : Trans' X) {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ X) : a ∈ X := by
  obtain ⟨y, hy, h'⟩ := ZFSet.mem_sUnion.mp (pair_u a b).1
  exact t _ (t _ h _ hy) _ h'

theorem mem_p1 {s z : ZFSet.{u}} : z ∈ p1 s ↔ ∃ a ∈ s.sUnion, ∃ b ∈ s.sUnion, s = ZFSet.pair a b ∧ z ∈ a := by
  by_cases c : ∃ a b, s = ZFSet.pair a b
  · obtain ⟨a, b, rfl⟩ := c
    rw [p1_pair]
    exact ⟨fun h => ⟨a, (pair_u a b).1, b, (pair_u a b).2, rfl, h⟩, fun ⟨a', _, b', _, e, h⟩ => by rw [(ZFSet.pair_inj.mp e).1]; exact h⟩
  · rw [p1_not c]; exact ⟨fun h => absurd h (ZFSet.notMem_empty _), fun ⟨a, _, b, _, e, _⟩ => absurd ⟨a, b, e⟩ c⟩
theorem mem_p2 {s z : ZFSet.{u}} : z ∈ p2 s ↔ ∃ a ∈ s.sUnion, ∃ b ∈ s.sUnion, s = ZFSet.pair a b ∧ z ∈ b := by
  by_cases c : ∃ a b, s = ZFSet.pair a b
  · obtain ⟨a, b, rfl⟩ := c
    rw [p2_pair]
    exact ⟨fun h => ⟨a, (pair_u a b).1, b, (pair_u a b).2, rfl, h⟩, fun ⟨a', _, b', _, e, h⟩ => by rw [(ZFSet.pair_inj.mp e).2]; exact h⟩
  · rw [p2_not c]; exact ⟨fun h => absurd h (ZFSet.notMem_empty _), fun ⟨a, _, b, _, e, _⟩ => absurd ⟨a, b, e⟩ c⟩

theorem BF.fst (hf : BF V δ k f) : BF V δ k fun v => p1 (f v) := by
  refine .cut ((bq_ex (Q := fun v a => ∃ b ∈ (f (Fin.init v)).sUnion, f (Fin.init v) = ZFSet.pair a b ∧ v (Fin.last k) ∈ a) hf.up.sU
    (bq_ex (Q := fun v b => f (Fin.init (Fin.init v)) = ZFSet.pair (v (Fin.last (k+1))) b ∧ Fin.init v (Fin.last k) ∈ v (Fin.last (k+1))) hf.up.up.sU
      ((bq_eq hf.up.up.up (.pair vb vb)).and (bq_mem vb vb)))).congr fun v => mem_p1) fun a ha => ?_
  obtain ⟨a', ha', k1⟩ := hf.1 a ha
  refine ⟨a', ha', fun v hv z hz => ?_⟩
  obtain ⟨x, _, y, _, e, hz⟩ := mem_p1.mp hz
  have t := lev_transitive (V := V) a'
  exact t _ (left_mem t (e ▸ k1 v hv)) _ hz
theorem BF.snd (hf : BF V δ k f) : BF V δ k fun v => p2 (f v) := by
  refine .cut ((bq_ex (Q := fun v a => ∃ b ∈ (f (Fin.init v)).sUnion, f (Fin.init v) = ZFSet.pair a b ∧ v (Fin.last k) ∈ b) hf.up.sU
    (bq_ex (Q := fun v b => f (Fin.init (Fin.init v)) = ZFSet.pair (v (Fin.last (k+1))) b ∧ Fin.init v (Fin.last k) ∈ b) hf.up.up.sU
      ((bq_eq hf.up.up.up (.pair vb vb)).and (bq_mem vb vb)))).congr fun v => mem_p2) fun a ha => ?_
  obtain ⟨a', ha', k1⟩ := hf.1 a ha
  refine ⟨a', ha', fun v hv z hz => ?_⟩
  obtain ⟨x, _, y, _, e, hz⟩ := mem_p2.mp hz
  have t := lev_transitive (V := V) a'
  exact t _ (right_mem t (e ▸ k1 v hv)) _ hz

theorem BF.prod (hf : BF V δ k f) (hg : BF V δ k g) : BF V δ k fun v => ZFSet.prod (f v) (g v) := by
  refine .cut ((bq_ex (Q := fun v a => ∃ b ∈ g (Fin.init v), v (Fin.last k) = ZFSet.pair a b) hf.up (bq_ex (Q := fun v b => Fin.init v (Fin.last k) = ZFSet.pair (v (Fin.last (k+1))) b) hg.up.up
    (bq_eq vb (.pair vb vb)))).congr fun v => ZFSet.mem_prod) fun a ha => ?_
  obtain ⟨a1, h1, k1⟩ := hf.1 a ha
  obtain ⟨a2, h2, k2⟩ := hg.1 a ha
  refine ⟨_, lsucc (lsucc (max_lt h1 h2)), fun v hv z hz => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hz
  exact pair_two (lev_mono (le_max_left _ _) (lev_transitive (V := V) _ _ (k1 v hv) _ hx)) (lev_mono (le_max_right _ _) (lev_transitive (V := V) _ _ (k2 v hv) _ hy))

/-- The set of the values g(y), y ∈ x. -/
noncomputable def im (g : ZFSet.{u} → ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} := ZFSet.range fun y : {y : ZFSet.{u} // y ∈ x} => g y.1
theorem mem_im {g : ZFSet.{u} → ZFSet.{u}} {x z : ZFSet.{u}} : z ∈ im g x ↔ ∃ y ∈ x, z = g y := by
  rw [im, ZFSet.mem_range]
  exact ⟨fun ⟨y, e⟩ => ⟨y.1, y.2, e.symm⟩, fun ⟨y, h, e⟩ => ⟨⟨y, h⟩, e.symm⟩⟩
theorem BF.im {h : (Fin k → ZFSet.{u}) → ZFSet.{u} → ZFSet.{u}} (hf : BF V δ k f) (hh : BF V δ (k+1) fun v => h (Fin.init v) (v (Fin.last k))) : BF V δ k fun v => im (h v) (f v) := by
  refine .cut ((bq_ex (Q := fun v y => v (Fin.last k) = h (Fin.init v) y) hf.up (bq_eq vb ?_)).congr fun v => mem_im) fun a ha => ?_
  · refine (hh.ren (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (k+1)) : Fin (k+1) → Fin (k+2))).congr fun v => ?_
    beta_reduce; rw [Fin.snoc_last]
    exact congrArg (fun w => h w (v (Fin.last (k+1)))) (funext fun i => by simp [Fin.init])
  · obtain ⟨a1, h1, k1⟩ := hf.1 a ha
    obtain ⟨a2, h2, k2⟩ := hh.1 _ (max_lt ha h1)
    refine ⟨a2, h2, fun v hv z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_im.mp hz
    have := k2 (Fin.snoc v y) (Fin.lastCases (by rw [Fin.snoc_last]; exact lev_mono (le_max_right _ _) (lev_transitive (V := V) _ _ (k1 v hv) _ hy))
      fun i => by rw [Fin.snoc_castSucc]; exact lev_mono (le_max_left _ _) (hv i))
    simpa only [Fin.init_snoc, Fin.snoc_last] using this

theorem BF.ztup : ∀ {n : ℕ} {F : Fin n → (Fin k → ZFSet.{u}) → ZFSet.{u}}, (∀ i, BF V δ k (F i)) → BF V δ k fun v => ztup fun i => F i v
  | 0, _, _ => .emp
  | 1, _, h => h 0
  | _+2, _, h => (BF.ztup fun i => h i.castSucc).pair (h (Fin.last _))

/-- The entries of a tuple. -/
noncomputable def cd : ∀ (n : ℕ), Fin n → ZFSet.{u} → ZFSet.{u}
  | 0, i, _ => i.elim0
  | 1, _, z => z
  | n+2, i, z => (Fin.lastCases (motive := fun _ => ZFSet.{u}) (p2 z) (fun j => cd (n+1) j (p1 z)) i : ZFSet.{u})
theorem cd_ztup : ∀ {n : ℕ} (w : Fin n → ZFSet.{u}) (i : Fin n), cd n i (MainCoitPart.ztup w) = w i
  | 0, _, i => i.elim0
  | 1, w, i => by rw [Subsingleton.elim i 0]; rfl
  | n+2, w, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [cd, Fin.lastCases_last, MainCoitPart.ztup, p2_pair]
    · simp only [cd, Fin.lastCases_castSucc, MainCoitPart.ztup, p1_pair, cd_ztup]; rfl
theorem BF.cd : ∀ {n : ℕ} (i : Fin n) {f : (Fin k → ZFSet.{u}) → ZFSet.{u}}, BF V δ k f → BF V δ k fun v => cd n i (f v)
  | 0, i, _, _ => i.elim0
  | 1, _, _, h => h
  | n+2, i, f, h => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact h.snd.congr fun v => by simp only [Ale.cd, Fin.lastCases_last]
    · exact (BF.cd i h.fst).congr fun v => by simp only [Ale.cd, Fin.lastCases_castSucc]

theorem Bq.one {P : ZFSet.{u} → Prop} (h : Bq V δ 1 fun v => P (v 0)) (hf : BF V δ k f) : Bq V δ k fun v => P (f v) := h.comp (F := fun _ => f) fun _ => hf
theorem BF.one {g : ZFSet.{u} → ZFSet.{u}} (h : BF V δ 1 fun v => g (v 0)) (hf : BF V δ k f) : BF V δ k fun v => g (f v) := h.comp (F := fun _ => f) fun _ => hf
theorem set_mem {P : ZFSet.{u} → Prop} (h : Bq V δ 1 fun v => P (v 0)) {w : ZFSet.{u}} (hw : w ∈ Lev V δ) : ZFSet.sep P w ∈ Lev V δ :=
  (BF.sep (k := 0) (Q := fun _ z => P z) (.cst hw) (h.one vb)).into (v := Fin.elim0) fun i => i.elim0
end Tuples

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n k : ℕ}

theorem kap_mem : (place c).toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (typein_lt_type _ c)

section Large
variable (hL : Order.IsSuccLimit (typeLT A))
include hL

variable (c V) in
/-- The set of all tuples of length n. -/
theorem exists_ts : ∀ n : ℕ, ∃ y ∈ Lev V (typeLT A), ∀ z, z ∈ y ↔ ∃ s : Fin n → Iio c, z = otup (pl c s)
  | 0 => by
    haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
    refine ⟨{∅}, (BF.sing (k := 0) .emp).into (v := Fin.elim0) fun i => i.elim0, fun z => ZFSet.mem_singleton.trans ⟨fun e => ⟨Fin.elim0, e⟩, fun ⟨_, e⟩ => e⟩⟩
  | 1 => ⟨_, kap_mem (c := c), fun z => mem_kap.trans ⟨fun ⟨x, e⟩ => ⟨fun _ => x, e⟩, fun ⟨s, e⟩ => ⟨s 0, e⟩⟩⟩
  | n+2 => by
    haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
    obtain ⟨y, hy, ky⟩ := exists_ts (n+1)
    refine ⟨ZFSet.prod y (place c).toZFSet, (BF.prod (k := 0) (.cst hy) (.cst (kap_mem (c := c)))).into (v := Fin.elim0) fun i => i.elim0, fun z => ZFSet.mem_prod.trans ⟨?_, ?_⟩⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨s, rfl⟩ := (ky a).mp ha
      obtain ⟨x, rfl⟩ := mem_kap.mp hb
      refine ⟨sn s x, ?_⟩
      change _ = ZFSet.pair (ztup (n := n+1) (Fin.init fun i => (pl c (sn s x) i).toZFSet)) (pl c (sn s x) (Fin.last _)).toZFSet
      refine congrArg₂ ZFSet.pair (congrArg ztup (funext fun i => ?_)) ?_
      · simp [Fin.init, pl, sn]
      · simp [pl, sn]
    · rintro ⟨s, rfl⟩
      exact ⟨_, (ky _).mpr ⟨fun i => s i.castSucc, rfl⟩, _, mem_kap.mpr ⟨s (Fin.last _), rfl⟩, rfl⟩

theorem rl_iff {R : Set (Fin n → Iio c)} : RL V R ↔ ∃ P : ZFSet.{u} → Prop, (Bq V (typeLT A) 1 fun v => P (v 0)) ∧ ∀ s, P (otup (pl c s)) ↔ s ∈ R := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  constructor
  · rintro ⟨y, hy, ky⟩
    refine ⟨fun z => z ∈ y, bq_mem vb (.cst hy), fun s => (ky _).trans ⟨fun ⟨s', h, e⟩ => ?_, fun h => ⟨s, h, rfl⟩⟩⟩
    rwa [show s = s' from funext fun i => Subtype.ext (place_inj (congrFun (otup_inj e) i))]
  · rintro ⟨P, hP, kP⟩
    obtain ⟨y, hy, ky⟩ := exists_ts c V hL n
    refine ⟨_, set_mem hP hy, fun z => ZFSet.mem_sep.trans ⟨?_, ?_⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨s, rfl⟩ := (ky z).mp h1; exact ⟨s, (kP s).mp h2, rfl⟩
    · rintro ⟨s, h, rfl⟩; exact ⟨(ky _).mpr ⟨s, rfl⟩, (kP s).mpr h⟩

theorem sfun_iff {f : (Fin n → Iio c) → ZFSet.{u}} : SFun V f ↔ ∃ g : ZFSet.{u} → ZFSet.{u}, (BF V (typeLT A) 1 fun v => g (v 0)) ∧ ∀ s, g (otup (pl c s)) = f s := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  constructor
  · rintro ⟨y, hy, ky⟩
    refine ⟨fun t => (ZFSet.sep (fun w => ZFSet.pair t w ∈ y) y.sUnion.sUnion).sUnion,
      (BF.sep (Q := fun v w => ZFSet.pair (v 0) w ∈ y) (BF.cst hy).sU.sU (bq_mem (.pair vb vb) (.cst hy))).sU, fun s => ?_⟩
    have key (w : ZFSet.{u}) : ZFSet.pair (otup (pl c s)) w ∈ y ↔ w = f s := by
      rw [ky]
      constructor
      · rintro ⟨s', e⟩
        obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
        rwa [show s = s' from funext fun i => Subtype.ext (place_inj (congrFun (otup_inj e1) i))]
      · rintro rfl; exact ⟨s, rfl⟩
    ext z
    rw [ZFSet.mem_sUnion]
    constructor
    · rintro ⟨w, hw, hz⟩
      rw [← (key w).mp (ZFSet.mem_sep.mp hw).2]; exact hz
    · intro hz
      have := (key _).mpr rfl
      exact ⟨f s, ZFSet.mem_sep.mpr ⟨(pair_uu this).2, this⟩, hz⟩
  · rintro ⟨g, hg, kg⟩
    obtain ⟨y, hy, ky⟩ := exists_ts c V hL n
    refine ⟨_, (BF.im (k := 0) (h := fun _ t => ZFSet.pair t (g t)) (.cst hy) (.pair vb (hg.one vb))).into (v := Fin.elim0) fun i => i.elim0, fun z => mem_im.trans ⟨?_, ?_⟩⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, rfl⟩ := (ky t).mp ht; exact ⟨s, by rw [kg]⟩
    · rintro ⟨s, rfl⟩; exact ⟨_, (ky _).mpr ⟨s, rfl⟩, by rw [kg]⟩

/-- **Relations between values** of functions in L_δ[V]. -/
theorem rl_of {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {Q : (Fin k → ZFSet.{u}) → Prop} (hQ : Bq V (typeLT A) k Q) : RL V {s | Q fun i => F i s} := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  choose g hg kg using fun i => (sfun_iff hL).mp (hF i)
  exact (rl_iff hL).mpr ⟨fun t => Q fun i => g i t, hQ.comp hg, fun s => by simp only [kg]; exact Iff.rfl⟩
/-- **Functions of values.** -/
theorem sfun_bf {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {g : (Fin k → ZFSet.{u}) → ZFSet.{u}} (hg : BF V (typeLT A) k g) : SFun V fun s => g fun i => F i s := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  choose f hf kf using fun i => (sfun_iff hL).mp (hF i)
  exact (sfun_iff hL).mpr ⟨fun t => g fun i => f i t, hg.comp hf, fun s => by simp only [kf]⟩
theorem sfun_bounded {f : (Fin n → Iio c) → ZFSet.{u}} (h : SFun V f) : ∃ a < typeLT A, ∀ s, f s ∈ Lev V a := by
  obtain ⟨y, hy, ky⟩ := h
  obtain ⟨a, ha, hy⟩ := lev_lt hL hy
  have t := lev_transitive (V := V) a
  exact ⟨a, ha, fun s => right_mem t (t _ hy _ ((ky _).mpr ⟨s, rfl⟩))⟩
/-- **Functions given by their graph.** -/
theorem sfun_of {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {G : (Fin n → Iio c) → ZFSet.{u}} {a : Ordinal.{u}}
    (ha : a < typeLT A) (hG : ∀ s, G s ∈ Lev V a) {Q : (Fin (k+1) → ZFSet.{u}) → Prop} (hQ : Bq V (typeLT A) (k+1) Q)
    (e : ∀ s, ∀ y ∈ Lev V a, Q (Fin.snoc (fun i => F i s) y) ↔ y = G s) : SFun V G := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  obtain ⟨B, hB, kB⟩ := box (V := V) (δ := typeLT A) ha
  have := sfun_bf hL hF (g := fun v => (ZFSet.sep (fun y => Q (Fin.snoc v y)) B).sUnion)
    (BF.sep (Q := fun v y => Q (Fin.snoc v y)) (.cst (lev_mono (hL.succ_lt ha).le hB)) (hQ.congr fun v => by rw [Fin.snoc_init_self])).sU
  convert this using 1
  funext s
  ext z
  rw [ZFSet.mem_sUnion]
  constructor
  · exact fun hz => ⟨G s, ZFSet.mem_sep.mpr ⟨(kB _).mpr (hG s), (e s _ (hG s)).mpr rfl⟩, hz⟩
  · rintro ⟨y, hy, hz⟩
    obtain ⟨h1, h2⟩ := ZFSet.mem_sep.mp hy
    rw [← (e s y ((kB _).mp h1)).mp h2]; exact hz

theorem sfun_co (i : Fin n) : SFun V fun s : Fin n → Iio c => (place (s i).1).toZFSet := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  exact (sfun_iff hL).mpr ⟨cd n i, BF.cd i vb, fun s => cd_ztup _ i⟩
theorem sfun_cst {y : ZFSet.{u}} (hy : y ∈ Lev V (typeLT A)) : SFun V fun _ : Fin n → Iio c => y := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  exact (sfun_iff hL).mpr ⟨fun _ => y, .cst hy, fun _ => rfl⟩
theorem sfun_tupl (n : ℕ) : SFun V fun s : Fin n → Iio c => otup (pl c s) := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  exact (sfun_iff hL).mpr ⟨fun t => t, vb, fun _ => rfl⟩
/-- **Composition.** -/
theorem SFun.comp {f : (Fin k → Iio c) → ZFSet.{u}} (hf : SFun V f) {g : Fin k → (Fin n → Iio c) → Iio c} (hg : ∀ i, KF V (g i)) : SFun V fun s => f fun i => g i s := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  obtain ⟨f', h1, h2⟩ := (sfun_iff hL).mp hf
  have := sfun_bf hL hg (h1.one (BF.ztup (F := fun i v => v i) fun i => .vr i))
  convert this using 1
  funext s; exact (h2 _).symm
theorem RL.comp {R : Set (Fin k → Iio c)} (hR : RL V R) {g : Fin k → (Fin n → Iio c) → Iio c} (hg : ∀ i, KF V (g i)) : RL V {s | (fun i => g i s) ∈ R} := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  obtain ⟨P, h1, h2⟩ := (rl_iff hL).mp hR
  have := rl_of hL hg (h1.one (BF.ztup (F := fun i v => v i) fun i => .vr i))
  convert this using 1
  ext s; exact (h2 _).symm
theorem SFun.re {f : (Fin n → Iio c) → ZFSet.{u}} (h : SFun V f) (ρ : Fin n → Fin k) : SFun V fun s : Fin k → Iio c => f (s ∘ ρ) :=
  SFun.comp hL h (g := fun i s => s (ρ i)) fun i => sfun_co hL _
theorem RL.reindex {R : Set (Fin n → Iio c)} (h : RL V R) (ρ : Fin n → Fin k) : RL V {s : Fin k → Iio c | s ∘ ρ ∈ R} :=
  RL.comp hL h (g := fun i s => s (ρ i)) fun i => sfun_co hL _
theorem RL.compl {R : Set (Fin n → Iio c)} (h : RL V R) : RL V Rᶜ := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  obtain ⟨P, h1, h2⟩ := (rl_iff hL).mp h
  exact (rl_iff hL).mpr ⟨fun t => ¬ P t, h1.not, fun s => not_congr (h2 s)⟩
theorem RL.inter {R S : Set (Fin n → Iio c)} (h : RL V R) (k : RL V S) : RL V (R ∩ S) := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  obtain ⟨P, h1, h2⟩ := (rl_iff hL).mp h
  obtain ⟨P', h1', h2'⟩ := (rl_iff hL).mp k
  exact (rl_iff hL).mpr ⟨fun t => P t ∧ P' t, h1.and h1', fun s => and_congr (h2 s) (h2' s)⟩
theorem RL.union {R S : Set (Fin n → Iio c)} (h : RL V R) (k : RL V S) : RL V (R ∪ S) := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  obtain ⟨P, h1, h2⟩ := (rl_iff hL).mp h
  obtain ⟨P', h1', h2'⟩ := (rl_iff hL).mp k
  exact (rl_iff hL).mpr ⟨fun t => P t ∨ P' t, h1.or h1', fun s => or_congr (h2 s) (h2' s)⟩

theorem otup_sn (s : Fin n → Iio c) (x : Iio c) : ztup (Fin.snoc (fun i => cd n i (otup (pl c s))) (place x.1).toZFSet : Fin (n+1) → ZFSet.{u}) = otup (pl c (sn s x)) := by
  refine congrArg ztup (funext fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [pl, sn]
  · rw [Fin.snoc_castSucc, otup, cd_ztup]; simp [pl, sn]
theorem bf_sn : BF V (typeLT A) 2 fun v => ztup (Fin.snoc (fun i => cd n i (v 0)) (v 1) : Fin (n+1) → ZFSet.{u}) := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  refine BF.ztup (F := fun i v => (Fin.snoc (fun i => cd n i (v 0)) (v 1) : Fin (n+1) → ZFSet.{u}) i) (Fin.lastCases ?_ fun i => ?_)
  · simp only [Fin.snoc_last]; exact vb
  · simp only [Fin.snoc_castSucc]; exact BF.cd i vb

theorem RL.ex {R : Set (Fin (n+1) → Iio c)} (h : RL V R) : RL V {s | ∃ x, sn s x ∈ R} := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  obtain ⟨P, h1, h2⟩ := (rl_iff hL).mp h
  refine (rl_iff hL).mpr ⟨fun t => ∃ w ∈ (place c).toZFSet, P (ztup (Fin.snoc (fun i => cd n i t) w : Fin (n+1) → ZFSet.{u})), bq_ex (Q := fun v w => P (ztup (Fin.snoc (fun i => cd n i (v 0)) w : Fin (n+1) → ZFSet.{u})))
    (.cst kap_mem) (h1.one (bf_sn hL)), fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨x, rfl⟩ := mem_kap.mp hw
    rw [otup_sn hL] at h; exact ⟨x, (h2 _).mp h⟩
  · rintro ⟨x, h⟩; exact ⟨_, mem_kap.mpr ⟨x, rfl⟩, by rw [otup_sn hL]; exact (h2 _).mpr h⟩

/-- **The sections of a relation in L_δ[V]** are in one level, and the set of s with a large section is again in L_δ[V]. -/
theorem rl_sect {R : Set (Fin (n+1) → Iio c)} (h : RL V R) : (∃ a < typeLT A, ∀ s : Fin n → Iio c, zs c {x | sn s x ∈ R} ∈ Lev V a) ∧
    RL V {s : Fin n → Iio c | zs c {x | sn s x ∈ R} ∈ V} := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  obtain ⟨P, h1, h2⟩ := (rl_iff hL).mp h
  have S : BF V (typeLT A) 1 fun v => ZFSet.sep (fun w => P (ztup (Fin.snoc (fun i => cd n i (v 0)) w : Fin (n+1) → ZFSet.{u}))) (place c).toZFSet :=
    .sep (Q := fun v w => P (ztup (Fin.snoc (fun i => cd n i (v 0)) w : Fin (n+1) → ZFSet.{u}))) (.cst kap_mem) (h1.one (bf_sn hL))
  have e (s : Fin n → Iio c) : ZFSet.sep (fun w => P (ztup (Fin.snoc (fun i => cd n i (otup (pl c s))) w : Fin (n+1) → ZFSet.{u}))) (place c).toZFSet = zs c {x | sn s x ∈ R} := by
    ext z
    rw [ZFSet.mem_sep, mem_zs]
    constructor
    · rintro ⟨hz, h⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp hz
      rw [otup_sn hL] at h; exact ⟨x, (h2 _).mp h, rfl⟩
    · rintro ⟨x, h, rfl⟩; exact ⟨mem_kap.mpr ⟨x, rfl⟩, by rw [otup_sn hL]; exact (h2 _).mpr h⟩
  let S' (t : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (fun w => P (ztup (Fin.snoc (fun i => cd n i t) w : Fin (n+1) → ZFSet.{u}))) (place c).toZFSet
  refine ⟨sfun_bounded hL ((sfun_iff hL).mpr ⟨S', S, e⟩), (rl_iff hL).mpr ⟨fun t => S' t ∈ V, bq_big S, fun s => ?_⟩⟩
  rw [mem_setOf_eq, ← e]

theorem KF.lt {f g : (Fin n → Iio c) → Iio c} (hf : KF V f) (hg : KF V g) : RL V {s | f s < g s} := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  have := rl_of hL (F := ![fun s => (place (f s).1).toZFSet, fun s => (place (g s).1).toZFSet]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
    (Q := fun v => v 0 ∈ v 1) (.of_loc fun _ _ => .mem _ _)
  convert this using 1
  ext s; exact (Ordinal.toZFSet_mem_toZFSet_iff.trans place_lt).symm
theorem KF.eq {f g : (Fin n → Iio c) → Iio c} (hf : KF V f) (hg : KF V g) : RL V {s | f s = g s} := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  have := rl_of hL (F := ![fun s => (place (f s).1).toZFSet, fun s => (place (g s).1).toZFSet]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
    (Q := fun v => v 0 = v 1) (.of_loc fun _ _ => .eq _ _)
  convert this using 1
  ext s; exact ⟨fun h => congrArg (fun x : Iio c => (place x.1).toZFSet) h, fun h => Subtype.ext (place_inj (Ordinal.toZFSet_injective h))⟩
/-- A function with its graph in L_δ[V]. -/
theorem KF.of_graph {f : (Fin n → Iio c) → Iio c} (h : RL V {t : Fin (n+1) → Iio c | t (Fin.last n) = f (t ∘ Fin.castSucc)}) : KF V f := by
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  obtain ⟨P, h1, h2⟩ := (rl_iff hL).mp h
  refine sfun_of hL (k := n) (F := fun i s => (place (s i).1).toZFSet) (fun i => sfun_co hL i) (typein_lt_type _ c) (fun s => place_lev' _)
    (Q := fun v => v (Fin.last n) ∈ (place c).toZFSet ∧ P (ztup v)) ((bq_mem vb (.cst kap_mem)).and (h1.one (BF.ztup (F := fun i v => v i) fun i => .vr i))) fun s y _ => ?_
  have q (x : Iio c) : P (ztup (Fin.snoc (fun i => (place (s i).1).toZFSet) (place x.1).toZFSet : Fin (n+1) → ZFSet.{u})) ↔ x = f s := by
    have e : (ztup (Fin.snoc (fun i => (place (s i).1).toZFSet) (place x.1).toZFSet : Fin (n+1) → ZFSet.{u})) = otup (pl c (sn s x)) := by
      refine congrArg ztup (funext fun i => ?_)
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [pl, sn]
    rw [e, h2]
    simp only [mem_setOf_eq, sn, Fin.snoc_last]
    rw [show (Fin.snoc s x : Fin (n+1) → Iio c) ∘ Fin.castSucc = s from funext fun i => by simp only [Function.comp_apply, Fin.snoc_castSucc] ]
  rw [Fin.snoc_last]
  constructor
  · rintro ⟨a1, a2⟩
    obtain ⟨x, rfl⟩ := mem_kap.mp a1
    rw [(q x).mp a2]
  · rintro rfl; exact ⟨mem_kap.mpr ⟨_, rfl⟩, (q _).mpr rfl⟩
end Large

/-! ### The measure -/

section Measure
variable (hL : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hL
theorem rl_one {X : Set (Iio c)} (h : ZL V X) : RL V {s : Fin 1 → Iio c | s 0 ∈ X} := by
  refine ⟨_, h, fun z => mem_zs.trans ?_⟩
  exact ⟨fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, e⟩, fun ⟨s, hs, e⟩ => ⟨s 0, hs, e⟩⟩
theorem RL.sec {R : Set (Fin (n+1) → Iio c)} (h : RL V R) (s : Fin n → Iio c) : ZL V {x | sn s x ∈ R} := by
  obtain ⟨⟨a, ha, h⟩, -⟩ := rl_sect hL h; exact lev_mono ha.le (h s)
theorem ZL.of_one {X : Set (Iio c)} (h : RL V {s : Fin 1 → Iio c | s 0 ∈ X}) : ZL V X := by
  have := RL.sec hL (n := 0) h Fin.elim0
  exact this
theorem ZL.inter {X Y : Set (Iio c)} (h : ZL V X) (k : ZL V Y) : ZL V (X ∩ Y) := ZL.of_one hL (RL.inter hL (rl_one hL h) (rl_one hL k))
theorem ZL.compl {X : Set (Iio c)} (h : ZL V X) : ZL V Xᶜ := ZL.of_one hL (RL.compl hL (rl_one hL h))
theorem ZL.tail (a : Iio c) : ZL V (Ioi a) := by
  have h : RL V {s : Fin 2 → Iio c | s 0 < s 1} := KF.lt hL (sfun_co hL 0 : KF V fun s => s 0) (sfun_co hL 1 : KF V fun s => s 1)
  have := RL.sec hL h fun _ => a
  exact this

include H
theorem NormalAt.up {X Y : Set (Iio c)} (h1 : ZL V X) (h2 : ZL V Y) (s : X ⊆ Y) (h : zs c X ∈ V) : zs c Y ∈ V := by
  refine (H.dich h2).resolve_right fun k => ?_
  refine H.empty ?_
  have := H.inter _ h1 _ (ZL.compl hL h2) h k
  rw [← zs_inter] at this
  convert this using 1
  ext z; rw [mem_zs]
  exact ⟨fun h => absurd h (ZFSet.notMem_empty _), fun ⟨x, hx, _⟩ => absurd (s hx.1) hx.2⟩

/-- **The filter of V.** -/
def dfil : Filter (Iio c) where
  sets := {X | ∃ Y, ZL V Y ∧ zs c Y ∈ V ∧ Y ⊆ X}
  univ_sets := by
    rcases isEmpty_or_nonempty (Iio c) with e | ⟨⟨a⟩⟩
    · have h : ZL V (∅ : Set (Iio c)) := by
        have := (ord_mem (V := V) (typeLT A) 0).mpr (pos_type c)
        rw [Ordinal.toZFSet_zero] at this
        change zs c ∅ ∈ _
        convert this using 1
        ext z; rw [mem_zs]; simp
      rcases H.dich h with k | k
      · exact ⟨_, h, k, subset_univ _⟩
      · exact ⟨_, ZL.compl hL h, k, subset_univ _⟩
    · refine ⟨_, ZL.tail hL a, ?_, subset_univ _⟩
      convert H.tail _ (place_lt.mpr a.2) using 1
      ext z
      rw [mem_zs, ZFSet.mem_sep]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨mem_kap.mpr ⟨x, rfl⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hx)⟩
      · rintro ⟨h, k⟩
        obtain ⟨x, rfl⟩ := mem_kap.mp h
        exact ⟨x, place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp k), rfl⟩
  sets_of_superset := fun ⟨Y, h1, h2, h3⟩ s => ⟨Y, h1, h2, h3.trans s⟩
  inter_sets := fun ⟨Y, h1, h2, h3⟩ ⟨Y', h1', h2', h3'⟩ => ⟨Y ∩ Y', ZL.inter hL h1 h1', by rw [zs_inter]; exact H.inter _ h1 _ h1' h2 h2',
    inter_subset_inter h3 h3'⟩

theorem mem_dfil {X : Set (Iio c)} (h : ZL V X) : X ∈ dfil hL H ↔ zs c X ∈ V :=
  ⟨fun ⟨_, h1, h2, h3⟩ => NormalAt.up hL H h1 h h3 h2, fun k => ⟨X, h, k, Subset.rfl⟩⟩

theorem tail_dfil (a : Iio c) : Ioi a ∈ dfil hL H := by
  refine (mem_dfil hL H (ZL.tail hL a)).mpr ?_
  convert H.tail _ (place_lt.mpr a.2) using 1
  ext z
  rw [mem_zs, ZFSet.mem_sep]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨mem_kap.mpr ⟨x, rfl⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hx)⟩
  · rintro ⟨h, k⟩
    obtain ⟨x, rfl⟩ := mem_kap.mp h
    exact ⟨x, place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp k), rfl⟩

theorem fil_dich {X : Set (Iio c)} (h : ZL V X) : X ∈ dfil hL H ∨ Xᶜ ∈ dfil hL H := by
  rw [mem_dfil hL H h, mem_dfil hL H (ZL.compl hL h)]; exact H.dich h

/-- **Normality** in the form of functions on κ. -/
theorem fil_press {f : (Fin 1 → Iio c) → Iio c} (hf : KF V f) (k : {x | f (fun _ => x) < x} ∈ dfil hL H) : ∃ a, {x | f (fun _ => x) = a} ∈ dfil hL H := by
  have r1 : ZL V {x | f (fun _ => x) < x} := by
    refine ZL.of_one hL ?_
    convert KF.lt hL hf (sfun_co hL 0 : KF V fun s => s 0) using 1
    ext s; exact iff_of_eq (congrArg (fun t => f t < s 0) (funext fun i => by rw [Subsingleton.elim i 0]))
  have r2 (a) : ZL V {x | f (fun _ => x) = a} := by
    refine ZL.of_one hL ?_
    convert KF.eq hL hf (sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' a)) : KF V fun _ => a) using 1
    ext s; exact iff_of_eq (congrArg (fun t => f t = a) (funext fun i => by rw [Subsingleton.elim i 0]))
  obtain ⟨y, hy, ky⟩ := hf
  have ky' (z) : z ∈ y ↔ ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (place (f fun _ => x).1).toZFSet := by
    rw [ky]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨s 0, ?_⟩
      rw [show (fun _ => s 0) = s from funext fun i => by rw [Subsingleton.elim i 0] ]; rfl
    · rintro ⟨x, rfl⟩; exact ⟨fun _ => x, rfl⟩
  have pin (x : Iio c) (w : ZFSet.{u}) : ZFSet.pair (place x.1).toZFSet w ∈ y ↔ w = (place (f fun _ => x).1).toZFSet := by
    rw [ky']
    constructor
    · rintro ⟨x', e⟩
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
      rwa [show x = x' from Subtype.ext (place_inj (Ordinal.toZFSet_injective e1))]
    · rintro rfl; exact ⟨x, rfl⟩
  have fc : ZFSet.IsFunc (place c).toZFSet (place c).toZFSet y := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨x, rfl⟩ := (ky' z).mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨mem_kap.mpr ⟨x, rfl⟩, mem_kap.mpr ⟨_, rfl⟩⟩
    · obtain ⟨x, rfl⟩ := mem_kap.mp hz
      exact ⟨_, (pin x _).mpr rfl, fun w hw => (pin x w).mp hw⟩
  have e1 : regr (place c) y = zs c {x | f (fun _ => x) < x} := by
    ext z
    rw [regr, ZFSet.mem_sep, mem_zs]
    constructor
    · rintro ⟨h, w, hw, p⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp h
      obtain rfl := (pin x w).mp p
      exact ⟨x, place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hw), rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact ⟨mem_kap.mpr ⟨x, rfl⟩, _, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr h), (pin x _).mpr rfl⟩
  have e2 (a : Iio c) : fiber (place c) y (place a.1) = zs c {x | f (fun _ => x) = a} := by
    ext z
    rw [fiber, ZFSet.mem_sep, mem_zs]
    constructor
    · rintro ⟨h, p⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp h
      exact ⟨x, (Subtype.ext (place_inj (Ordinal.toZFSet_injective ((pin x _).mp p)))).symm, rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact ⟨mem_kap.mpr ⟨x, rfl⟩, (pin x _).mpr (by rw [show f _ = a from h])⟩
  obtain ⟨a, ha, h⟩ := H.normal y hy fc (by rw [e1]; exact (mem_dfil hL H r1).mp k)
  obtain ⟨x, hx⟩ := place_onto (ha.trans (typein_lt_type _ c))
  subst hx
  have hx : x < c := place_lt.mp ha
  exact ⟨⟨x, hx⟩, (mem_dfil hL H (r2 _)).mpr (by rw [← e2]; exact h)⟩

theorem dfil_neBot : (dfil hL H).NeBot := by
  rw [Filter.neBot_iff]
  intro e
  have : (∅ : Set (Iio c)) ∈ dfil hL H := by rw [e]; exact Filter.mem_bot
  obtain ⟨Y, -, h2, h3⟩ := this
  obtain rfl := subset_empty_iff.mp h3
  refine H.empty ?_
  convert h2 using 1
  ext z; rw [mem_zs]; simp

omit hL H in
theorem sn_init {Ω : Type u} (t : Fin (n+1) → Ω) : sn (t ∘ Fin.castSucc) (t (Fin.last n)) = t := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]

/-- **The structure of the functions and relations of L_δ[V] on κ**: δ is any limit ordinal. -/
def dm : Measured (Iio c) where
  fn _ := {f | KF V f}
  rel _ := {R | RL V R}
  D := dfil hL H
  neBot := dfil_neBot hL H
  coord := fun i => sfun_co hL i
  comp := fun hf hg => SFun.comp hL hf hg
  lt := fun hf hg => KF.lt hL hf hg
  compl := fun h => RL.compl hL h
  inter := fun h k => RL.inter hL h k
  pull := fun h hg => RL.comp hL h hg
  tail := tail_dfil hL H
  decide := fun h s => fil_dich hL H (RL.sec hL h s)
  amen := fun {n R} h => by
    have := (rl_sect hL h).2
    have e : {s : Fin n → Iio c | {x | sn s x ∈ R} ∈ dfil hL H} = {s | zs c {x | sn s x ∈ R} ∈ V} := Set.ext fun s => mem_dfil hL H (RL.sec hL h s)
    rw [e]; exact this
  press := fun {n f} hf => by
    classical
    haveI := dfil_neBot hL H
    obtain ⟨a₀, -⟩ := Filter.nonempty_of_mem (f := dfil hL H) Filter.univ_mem
    have hf : KF V f := hf
    -- f(s, x) = a, as a relation of s, a, x
    have g : RL V {t : Fin (n+2) → Iio c | f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _))) = t (Fin.last n).castSucc} := by
      refine KF.eq hL (f := fun t : Fin (n+2) → Iio c => f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _)))) ?_ (sfun_co hL _)
      have := SFun.re hL hf (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _) : Fin (n+1) → Fin (n+2))
      have e : (fun t : Fin (n+2) → Iio c => f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _)))) =
          fun t => f (t ∘ (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _) : Fin (n+1) → Fin (n+2))) := by
        funext t; refine congrArg f (funext fun i => ?_); refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
      rw [e]; exact this
    have sec (s : Fin n → Iio c) (a : Iio c) : {x | sn (sn s a) x ∈ {t : Fin (n+2) → Iio c |
        f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _))) = t (Fin.last n).castSucc}} = {x | f (sn s x) = a} := by
      ext x; simp [sn]
    have P0 := (rl_sect hL g).2
    let P (s : Fin n → Iio c) (a : Iio c) : Prop := zs c {x | f (sn s x) = a} ∈ V
    have zP (s a) : ZL V {x | f (sn s x) = a} := by rw [← sec]; exact RL.sec hL g _
    have hP : RL V {t : Fin (n+1) → Iio c | P (t ∘ Fin.castSucc) (t (Fin.last n))} := by
      convert P0 using 1
      ext t
      have := sec (t ∘ Fin.castSucc) (t (Fin.last n))
      rw [sn_init] at this
      rw [mem_setOf_eq, mem_setOf_eq, this]
    have uq {s a a'} (h : P s a) (h' : P s a') : a = a' := by
      obtain ⟨x, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem ((mem_dfil hL H (zP s a)).mpr h) ((mem_dfil hL H (zP s a')).mpr h'))
      exact (show f (sn s x) = a from h1).symm.trans h2
    let h (s : Fin n → Iio c) : Iio c := if q : ∃ a, P s a then q.choose else a₀
    have h1 {s a} (k : P s a) : h s = a := by
      have q : ∃ a, P s a := ⟨a, k⟩
      change (if q : ∃ a, P s a then q.choose else a₀) = a
      rw [dif_pos q]; exact uq q.choose_spec k
    have h2 {s} (k : ¬ ∃ a, P s a) : h s = a₀ := dif_neg k
    refine ⟨h, KF.of_graph hL ?_, fun s k => ?_⟩
    · have e1 : RL V {t : Fin (n+1) → Iio c | ∃ a, P (t ∘ Fin.castSucc) a} := by
        have := RL.reindex hL (RL.ex hL hP) (Fin.castSucc : Fin n → Fin (n+1))
        convert this using 1
        ext t
        refine exists_congr fun a => iff_of_eq ?_
        change P _ _ = P _ _
        congr 1
        · funext i; simp [sn]
        · simp [sn]
      have e2 : RL V {t : Fin (n+1) → Iio c | t (Fin.last n) = a₀} :=
        KF.eq hL (sfun_co hL (Fin.last n) : KF V fun t => t (Fin.last n)) (sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' a₀)) : KF V fun _ => a₀)
      have := RL.union hL hP (RL.inter hL (RL.compl hL e1) e2)
      convert this using 1
      ext t
      constructor
      · intro e
        by_cases q : ∃ a, P (t ∘ Fin.castSucc) a
        · obtain ⟨a, ha⟩ := id q
          refine .inl ?_
          change P _ (t (Fin.last n))
          rw [show t (Fin.last n) = a from (show t (Fin.last n) = h _ from e).trans (h1 ha)]; exact ha
        · exact .inr ⟨q, (show t (Fin.last n) = h _ from e).trans (h2 q)⟩
      · rintro (k | ⟨q, e⟩)
        · exact (h1 k).symm
        · exact (show t (Fin.last n) = a₀ from e).trans (h2 q).symm
    · have hs : KF V fun t : Fin 1 → Iio c => f (sn s (t 0)) := by
        have := SFun.comp hL hf (n := 1) (g := fun i t => (sn (fun i (_ : Fin 1 → Iio c) => s i) (fun t : Fin 1 → Iio c => t 0) :
          Fin (n+1) → (Fin 1 → Iio c) → Iio c) i t) (Fin.lastCases (by simp only [sn, Fin.snoc_last]; exact sfun_co hL 0) fun i => by
            simp only [sn, Fin.snoc_castSucc]; exact sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' (s i))))
        have e : (fun t : Fin 1 → Iio c => f (sn s (t 0))) = fun t => f fun i => (sn (fun i (_ : Fin 1 → Iio c) => s i) (fun t : Fin 1 → Iio c => t 0) :
            Fin (n+1) → (Fin 1 → Iio c) → Iio c) i t := by
          funext t; refine congrArg f (funext fun i => ?_); refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
        rw [e]; exact this
      obtain ⟨a, ha⟩ := fil_press hL H hs k
      have := h1 ((mem_dfil hL H (zP s a)).mp ha)
      rw [this]; exact ha

theorem dm_constants : (dm hL H).Constants := fun a => sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' a))

end Measure
end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
