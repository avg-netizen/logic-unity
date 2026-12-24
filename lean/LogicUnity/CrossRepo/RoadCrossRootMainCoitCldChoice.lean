import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldOmega

/-!
# Choice almost everywhere, for ω·δ = δ

`choice_ae`: R is a relation that is definable over the levels, the F_i are functions of L_δ[V] and d < δ. If for almost all s there is y in L_d[V] with R(F(s), y), then there
is one function G of L_δ[V] with R(F(s), G(s)) for almost all s.

The proof uses the truth relation T of one level L_e[V], d < e < δ. Each y in L_d[V] is given by a formula and a finite set of ordinals below d (`od_all`). The formula is constant almost
everywhere (`lg_omega`, `fin_lev`), and then the first finite set in the order `Lx` is taken.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open Rel
open PlainMeas.Jh (hi_L sys_L fd_knows exists_Y LL_mul IsY Nice DFn df_exOp df_mem df_eq)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Quantifiers over a set and over a transitive class -/

theorem exb {X : Set ZFSet.{u}} (t : Trans' X) {S : ZFSet.{u}} (h : S ∈ X) {p : ZFSet.{u} → Prop} : (∃ x ∈ S, p x) ↔ ∃ x : X, x.1 ∈ S ∧ p x.1 :=
  ⟨fun ⟨x, h1, h2⟩ => ⟨⟨x, t _ h _ h1⟩, h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨x.1, h1, h2⟩⟩
theorem allb {X : Set ZFSet.{u}} (t : Trans' X) {S : ZFSet.{u}} (h : S ∈ X) {p : ZFSet.{u} → Prop} : (∀ x ∈ S, p x) ↔ ∀ x : X, x.1 ∈ S → p x.1 :=
  ⟨fun k x h1 => k x.1 h1, fun k x h1 => k ⟨x, t _ h _ h1⟩ h1⟩

/-- The finite levels are finite. -/
theorem fin_lev (V : Set ZFSet.{u}) (n : ℕ) : (Lev V (n : Ordinal.{u})).Finite := by
  induction n with
  | zero =>
    refine Set.finite_empty.subset fun y hy => ?_
    obtain ⟨b, hb, -⟩ := mem_lev.mp hy
    rw [Nat.cast_zero] at hb; exact absurd hb not_lt_zero
  | succ n ih =>
    have f : (𝒫 (Lev V (n : Ordinal.{u}))).Finite := ih.finite_subsets
    refine Set.Finite.of_finite_image (f := fun y : ZFSet.{u} => {z | z ∈ y}) (f.subset ?_) fun x _ y _ e => ZFSet.ext fun z => iff_of_eq (congrArg (fun s : Set ZFSet.{u} => z ∈ s) e)
    rintro _ ⟨y, hy, rfl⟩ z hz
    rw [Nat.cast_succ, ← Order.succ_eq_add_one, lev_succ] at hy
    exact def_sub hy hz

/-! ### The names -/

/-- c, a and Y define x in the level with the elements E and the truth relation T. -/
def Th (E T Y c a x : ZFSet.{u}) : Prop := ∀ v ∈ E, ZFSet.pair c (ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ a) Y) v) ∈ T ↔ v = x

/-- The sets that are used for the names of the elements of L_d[V]. -/
structure Src (V : Set ZFSet.{u}) (d a₀ : Ordinal.{u}) (E T Y C AF : ZFSet.{u}) : Prop where
  wd : ω ≤ d
  da : d < a₀
  mE : E ∈ Lev V a₀
  mT : T ∈ Lev V a₀
  mY : Y ∈ Lev V a₀
  mC : C ∈ Lev V a₀
  mA : AF ∈ Lev V a₀
  hY : IsY (Lev V) Y d
  hC : ∀ c ∈ C, c ∈ Lev V ω
  hA : ∀ a ∈ AF, Fos d a
  hE : ∀ x ∈ Lev V d, x ∈ E
  all : ∀ x ∈ Lev V d, ∃ c ∈ C, ∃ a ∈ AF, Th E T Y c a x

theorem exists_src {V : Set ZFSet.{u}} {δ d₀ : Ordinal.{u}} (hδ : Omc δ) (wδ : ω < δ) (h0 : d₀ < δ) : ∃ d a₀ E T Y C AF, d₀ ≤ d ∧ a₀ < δ ∧ Src V d a₀ E T Y C AF := by
  let d := max d₀ ω
  have dδ : d < δ := max_lt h0 wδ
  obtain ⟨Y, hY, kY⟩ := exists_Y (sys_L V) (hi_L V) (fun _ g => fd_knows (hi_L V) g) d
  let e := ω * ω * Order.succ d
  have le : Order.IsSuccLimit e := (LL_mul (Order.bot_lt_succ d)).lim
  have de : d < e := by
    refine (Order.lt_succ d).trans_le ?_
    change _ ≤ ω * ω * Order.succ d
    exact le_mul_of_one_le_left bot_le (Order.one_le_iff_pos.mpr (mul_pos omega0_pos omega0_pos))
  have eδ : e < δ := hδ.mulw (hδ.limit.succ_lt dδ)
  obtain ⟨C, hC, T, hT, full⟩ := Tru.truth_mem (V := V) le
  have t := lev_transitive (V := V) e
  -- the finite sets
  have DA : Dl V (Lev V e) 1 fun v => Fos d (v 0).1 := by
    have N := (hi_L V).nice le
    have od {o : Ordinal.{u}} (h : o < e) : o.toZFSet ∈ Lev V e := (ord_mem _ _).mpr h
    have o1 := od de
    have o2 := od (le.succ_lt de)
    have : Dl V (Lev V e) 1 fun v => (∀ z : Lev V e, z.1 ∈ (v 0).1 → z.1 ∈ d.toZFSet) ∧ ∀ l : Lev V e, l.1 ∈ (Order.succ d).toZFSet →
        (∀ z : Lev V e, z.1 ∈ (v 0).1 → ¬ z.1 ∈ l.1) ∨ ∃ m : Lev V e, m.1 ∈ (v 0).1 ∧ m.1 ∈ l.1 ∧ ∀ z : Lev V e, z.1 ∈ (v 0).1 → z.1 ∈ l.1 → z.1 ∈ m.1 ∨ z.1 = m.1 := by dl N
    refine this.congr fun v => ?_
    unfold Fos
    simp only [allb t (v 0).2, exb t (v 0).2, allb t o2]
  obtain ⟨AF, hAF, kA⟩ := Dl.cut (V := V) (Q := Fos d) DA
  let a₀ := Order.succ (Order.succ e)
  have up {x : ZFSet.{u}} {b : Ordinal.{u}} (h : b ≤ a₀) (hx : x ∈ Lev V b) : x ∈ Lev V a₀ := lev_mono h hx
  have l1 : e ≤ a₀ := (Order.le_succ _).trans (Order.le_succ _)
  refine ⟨d, a₀, Tru.lz V e, T, Y, C, AF, le_max_left _ _, hδ.limit.succ_lt (hδ.limit.succ_lt eδ), ?_⟩
  refine ⟨le_max_right _ _, de.trans_le l1, up (Order.le_succ _) (Tru.lz_mem V e), hT, up l1 hY, hC, up (Order.le_succ _) hAF, kY, fun c hc => ?_, fun a ha => ((kA a).mp ha).2,
    fun x hx => (Tru.mem_lz V e).mpr (lev_mono de.le hx), fun x hx => ?_⟩
  · obtain ⟨p, rfl⟩ := (((Tru.full_iff (Tru.goo_lz le)).mp full).1 c).mp hc
    exact (Tru.mem_lz V ω).mp (Tru.gc_mem (Tru.goo_lz isSuccLimit_omega0) p)
  · obtain ⟨a, fa, -, Q, ⟨φ, hφ⟩, kQ⟩ := od_all (Y := ⟨Y, hY⟩) le de kY d le_rfl x hx
    obtain ⟨p, hp⟩ := Tru.truth_iff le full φ
    refine ⟨Tru.gc p, (((Tru.full_iff (Tru.goo_lz le)).mp full).1 _).mpr ⟨p, rfl⟩, a.1, (kA _).mpr ⟨a.2, fa⟩, fun v hv => ?_⟩
    have hv := (Tru.mem_lz V e).mp hv
    have h1 := hp ![a, ⟨Y, hY⟩, ⟨v, hv⟩]
    have h2 := hφ V (Lev V e) t ![a, ⟨Y, hY⟩, ⟨v, hv⟩]
    exact h1.symm.trans (h2.symm.trans (kQ ⟨v, hv⟩))

/-! ### Choice -/

section Choice
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n k : ℕ}

theorem rl_of' (hL : Lims (typeLT A)) {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {Q : (Fin k → ZFSet.{u}) → Prop} {a₀ : Ordinal.{u}} (h0 : a₀ < typeLT A)
    (hQ : ∀ b, a₀ < b → Order.IsSuccLimit b → Dl V (Lev V b) k fun v => Q fun i => (v i).1) : RL V {s | Q fun i => F i s} := by
  obtain ⟨b, b1, b2, b3, hb, h⟩ := fb_all hL hF h0
  exact (RB.of h (hQ b b1 b3) fun s => Iff.rfl).rl b3 b2 (hL.limit (pos_type c))

theorem rel_tame' (hL : Lims (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I : Type u} [LinearOrder I] (F : Fin k → SName c V I) {Q : (Fin k → ZFSet.{u}) → Prop} {a₀ : Ordinal.{u}}
    (h0 : a₀ < typeLT A) (hQ : ∀ b, a₀ < b → Order.IsSuccLimit b → Dl V (Lev V b) k fun v => Q fun i => (v i).1) : (dm hL H).Tame {s : I → Iio c | Q fun i => (F i).1 s} := by
  obtain ⟨n, a, f, hf, e⟩ := common hL F
  refine ⟨n, _, a, rl_of' hL hf h0 hQ, ?_⟩
  ext s; simp only [e]; exact Iff.rfl

variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I : Type u} [LinearOrder I]

set_option maxRecDepth 4000 in
/-- **Choice almost everywhere.** -/
theorem choice_ae (F : Fin k → SName c V I) {R : (Fin (k+1) → ZFSet.{u}) → Prop} (hR : ∀ b, Dl V (Lev V b) (k+1) fun v => R fun i => (v i).1) {d₀ : Ordinal.{u}} (hd : d₀ < typeLT A)
    (h : Lg hE.lims H I {s | ∃ y ∈ Lev V d₀, R (Fin.snoc (fun i => (F i).1 s) y)}) : ∃ G : SName c V I, Lg hE.lims H I {s | R (Fin.snoc (fun i => (F i).1 s) (G.1 s))} := by
  classical
  have hL := hE.lims
  obtain ⟨d, a₀, E, T, Y, C, AF, d0, aδ, S⟩ := exists_src (V := V) hE ((omega_lt hL H).trans (typein_lt_type _ c)) hd
  obtain ⟨L, hL1, kL⟩ := lev_set V d
  have mL : L ∈ Lev V a₀ := lev_mono (Order.succ_le_of_lt S.da) hL1
  -- step 1: the formula is in a finite level
  let P (v : Fin (k+1) → ZFSet.{u}) : Prop := ∃ B ∈ Y, ¬ v (Fin.last k) ∈ B ∧ (∀ z ∈ v (Fin.last k), z ∈ B) ∧ ∃ p ∈ C, p ∈ B ∧ ∃ a ∈ AF, ∃ x ∈ L, Th E T Y p a x ∧
    R (Fin.snoc (fun i => v i.castSucc) x)
  have hP : ∀ b, a₀ < b → Order.IsSuccLimit b → Dl V (Lev V b) (k+1) fun v => P fun i => (v i).1 := by
    intro b hb lb
    have N := (hi_L V).nice lb
    have t := lev_transitive (V := V) b
    have up {x : ZFSet.{u}} (h : x ∈ Lev V a₀) : x ∈ Lev V b := lev_mono hb.le h
    have mE := up S.mE; have mT := up S.mT; have mY := up S.mY; have mC := up S.mC; have mA := up S.mA; have mL := up mL
    have hR := hR b
    have : Dl V (Lev V b) (k+1) fun v => ∃ B : Lev V b, B.1 ∈ Y ∧ ¬ (v (Fin.last k)).1 ∈ B.1 ∧ (∀ z : Lev V b, z.1 ∈ (v (Fin.last k)).1 → z.1 ∈ B.1) ∧ ∃ p : Lev V b, p.1 ∈ C ∧ p.1 ∈ B.1 ∧
        ∃ a : Lev V b, a.1 ∈ AF ∧ ∃ x : Lev V b, x.1 ∈ L ∧ (∀ v : Lev V b, v.1 ∈ E → (ZFSet.pair p.1 (ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ a.1) Y) v.1) ∈ T ↔ v.1 = x.1)) ∧
          R (Fin.snoc (fun i => (v i.castSucc).1) x.1) := by
      dl N
      exact dl_re hR (fun i => i.castSucc.castSucc.castSucc.castSucc.castSucc) _
    refine this.congr fun v => ?_
    simp only [P, Th, exb t mY, exb t mC, exb t mA, exb t mL, allb t mE, allb t (v (Fin.last k)).2]
  have h1 : Lg hL H I {s | ∃ m : ℕ, P (Fin.snoc (fun i => (F i).1 s) (m : Ordinal.{u}).toZFSet)} := by
    refine AE.mono h fun s ⟨y, hy, r⟩ => ?_
    obtain ⟨p, hp, a, ha, th⟩ := S.all y (lev_mono d0 hy)
    obtain ⟨o, ho, k1⟩ := lev_lt isSuccLimit_omega0 (S.hC p hp)
    obtain ⟨m, rfl⟩ := lt_omega0.mp ho
    obtain ⟨B, -, kB⟩ := lev_set V (m : Ordinal.{u})
    refine ⟨m, B, (S.hY B).mpr ⟨_, ho.trans_le S.wd, kB⟩, ?_, ?_, p, hp, (kB p).mpr k1, a, ha, y, (kL y).mpr (lev_mono d0 hy), th, ?_⟩
    · rw [Fin.snoc_last]; exact fun c => lt_irrefl _ ((ord_mem _ _).mp ((kB _).mp c))
    · rw [Fin.snoc_last]; intro z hz
      obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp hz
      rw [← e]; exact (kB _).mpr ((ord_mem _ _).mpr ho)
    · simp only [Fin.snoc_castSucc]; exact r
  obtain ⟨m, h2⟩ := lg_omega hL H F aδ hP h1
  -- step 2: one formula
  let R2 (p : ZFSet.{u}) (v : Fin k → ZFSet.{u}) (a : ZFSet.{u}) : Prop := ∃ x ∈ L, Th E T Y p a x ∧ R (Fin.snoc v x)
  have hR2 (p : ZFSet.{u}) (hp : p ∈ C) : ∀ b, a₀ < b → Order.IsSuccLimit b → Dl V (Lev V b) k fun v => ∃ a ∈ AF, R2 p (fun i => (v i).1) a := by
    intro b hb lb
    have N := (hi_L V).nice lb
    have t := lev_transitive (V := V) b
    have up {x : ZFSet.{u}} (h : x ∈ Lev V a₀) : x ∈ Lev V b := lev_mono hb.le h
    have mE := up S.mE; have mT := up S.mT; have mY := up S.mY; have mC := up S.mC; have mA := up S.mA; have mL := up mL
    have mp := t _ mC _ hp
    have hR := hR b
    have : Dl V (Lev V b) k fun v => ∃ a : Lev V b, a.1 ∈ AF ∧ ∃ x : Lev V b, x.1 ∈ L ∧ (∀ v : Lev V b, v.1 ∈ E → (ZFSet.pair p (ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ a.1) Y) v.1) ∈ T ↔ v.1 = x.1)) ∧
          R (Fin.snoc (fun i => (v i).1) x.1) := by
      dl N
      exact dl_re hR (fun i => i.castSucc.castSucc) _
    refine this.congr fun v => ?_
    simp only [R2, Th, exb t mA, exb t mL, allb t mE]
  obtain ⟨p, hp, h3⟩ : ∃ p ∈ C, Lg hL H I {s | ∃ a ∈ AF, R2 p (fun i => (F i).1 s) a} := by
    have ff : {p | p ∈ C ∧ p ∈ Lev V (m : Ordinal.{u})}.Finite := (fin_lev V m).subset fun p hp => hp.2
    obtain ⟨r, q, hq⟩ := ff.fin_embedding
    have mq (i) : q i ∈ C := (show q i ∈ {p | p ∈ C ∧ p ∈ Lev V (m : Ordinal.{u})} from hq ▸ Set.mem_range_self i).1
    obtain ⟨i, hi⟩ := lg_cover hL H (T := fun i => {s | ∃ a ∈ AF, R2 (q i) (fun i => (F i).1 s) a}) (fun i => rel_tame' hL H F (Q := fun v => ∃ a ∈ AF, R2 (q i) v a) aδ (hR2 _ (mq i)))
      (AE.mono h2 fun s ⟨B, hB, n1, n2, p, hp, pB, a, ha, x, hx, th, r⟩ => by
        rw [Fin.snoc_last] at n1 n2
        simp only [Fin.snoc_castSucc] at r
        obtain ⟨γ, hγ, kγ⟩ := (S.hY B).mp hB
        have e : γ ≤ m := not_lt.mp fun l => n1 ((kγ _).mpr ((ord_mem _ _).mpr l))
        have : p ∈ {p | p ∈ C ∧ p ∈ Lev V (m : Ordinal.{u})} := ⟨hp, lev_mono e ((kγ p).mp pB)⟩
        rw [← hq] at this
        obtain ⟨i, rfl⟩ := this
        exact ⟨i, a, ha, x, hx, th, r⟩)
    exact ⟨q i, mq i, hi⟩
  -- step 3: the first finite set
  obtain ⟨N, a, f, hf, e⟩ := common hL F
  let Gd (s : Fin N → Iio c) (a x : ZFSet.{u}) : Prop := a ∈ AF ∧ x ∈ L ∧ Th E T Y p a x ∧ R (Fin.snoc (fun i => f i s) x)
  have uq {s a x x'} (h : Gd s a x) (h' : Gd s a x') : x = x' := (h'.2.2.1 x (S.hE x ((kL x).mp h.2.1))).mp ((h.2.2.1 x (S.hE x ((kL x).mp h.2.1))).mpr rfl)
  have ch (s : Fin N → Iio c) : ∃ g : ZFSet.{u}, (∃ a, Gd s a g ∧ ∀ a' x', Gd s a' x' → ¬ Lx a' a) ∨ (¬ ∃ a x, Gd s a x) ∧ g = ∅ := by
    by_cases q : ∃ a x, Gd s a x
    · obtain ⟨a, x, h⟩ := q
      obtain ⟨a, -, ⟨x, h⟩, mi⟩ := lx_min d (fun a => ∃ x, Gd s a x) ⟨a, S.hA a h.1, x, h⟩
      exact ⟨x, .inl ⟨a, h, fun a' x' h' => mi a' (S.hA a' h'.1) ⟨x', h'⟩⟩⟩
    · exact ⟨∅, .inr ⟨q, rfl⟩⟩
  choose g hg using ch
  have lg0 (s) : g s ∈ Lev V a₀ := by
    rcases hg s with ⟨a, h, -⟩ | ⟨-, h⟩
    · exact lev_transitive (V := V) _ _ mL _ h.2.1
    · rw [h]; have := (ord_mem (V := V) a₀ 0).mpr (pos_of_gt S.da); rwa [Ordinal.toZFSet_zero] at this
  have sg : SFun V g := by
    refine sfun_of hL hf aδ lg0 (Q := fun b v =>
      (∃ a : Lev V b, (a.1 ∈ AF ∧ v (Fin.last k) ∈ L ∧ (∀ w : Lev V b, w.1 ∈ E → (ZFSet.pair p (ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ a.1) Y) w.1) ∈ T ↔ w.1 = v (Fin.last k))) ∧
          R (Fin.snoc (fun i => v i.castSucc) (v (Fin.last k)))) ∧
        ∀ a' x' : Lev V b, (a'.1 ∈ AF ∧ x'.1 ∈ L ∧ (∀ w : Lev V b, w.1 ∈ E → (ZFSet.pair p (ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ a'.1) Y) w.1) ∈ T ↔ w.1 = x'.1)) ∧
          R (Fin.snoc (fun i => v i.castSucc) x'.1)) → ¬ ∃ x : Lev V b, x.1 ∈ a.1 ∧ ¬ x.1 ∈ a'.1 ∧ ∀ y : Lev V b, x.1 ∈ y.1 → (y.1 ∈ a'.1 ∨ y.1 ∈ a.1) → (y.1 ∈ a'.1 ↔ y.1 ∈ a.1)) ∨
      (¬ ∃ a x : Lev V b, a.1 ∈ AF ∧ x.1 ∈ L ∧ (∀ w : Lev V b, w.1 ∈ E → (ZFSet.pair p (ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ a.1) Y) w.1) ∈ T ↔ w.1 = x.1)) ∧
          R (Fin.snoc (fun i => v i.castSucc) x.1)) ∧ v (Fin.last k) = ∅) (fun b hb lb => ?_) fun b hb lb s y hy => ?_
    · have N := (hi_L V).nice lb
      have t := lev_transitive (V := V) b
      have up {x : ZFSet.{u}} (h : x ∈ Lev V a₀) : x ∈ Lev V b := lev_mono hb.le h
      have mE := up S.mE; have mT := up S.mT; have mY := up S.mY; have mC := up S.mC; have mA := up S.mA; have mL := up mL
      have mp := t _ mC _ hp
      have hR := hR b
      dl N
      · exact dl_re hR (fun i => i.castSucc.castSucc) (Fin.last k).castSucc
      · exact dl_re hR (fun i => i.castSucc.castSucc.castSucc.castSucc) _
      · exact dl_re hR (fun i => i.castSucc.castSucc.castSucc) _
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      have t := lev_transitive (V := V) b
      have up {x : ZFSet.{u}} (h : x ∈ Lev V a₀) : x ∈ Lev V b := lev_mono hb.le h
      have mE := up S.mE; have mA := up S.mA; have mL := up mL
      have eT (a x : ZFSet.{u}) : (∀ w : Lev V b, w.1 ∈ E → (ZFSet.pair p (ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ a) Y) w.1) ∈ T ↔ w.1 = x)) ↔ Th E T Y p a x :=
        (allb t mE (p := fun w => ZFSet.pair p (ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ a) Y) w) ∈ T ↔ w = x)).symm
      have eX (a a' : Lev V b) : (∃ x : Lev V b, x.1 ∈ a.1 ∧ ¬ x.1 ∈ a'.1 ∧ ∀ y : Lev V b, x.1 ∈ y.1 → (y.1 ∈ a'.1 ∨ y.1 ∈ a.1) → (y.1 ∈ a'.1 ↔ y.1 ∈ a.1)) ↔ Lx a'.1 a.1 := by
        constructor
        · rintro ⟨x, h1, h2, h3⟩
          exact ⟨x.1, h1, h2, fun y hy h => h3 ⟨y, h.elim (t _ a'.2 y) (t _ a.2 y)⟩ hy h⟩
        · rintro ⟨x, h1, h2, h3⟩; exact ⟨⟨x, t _ a.2 _ h1⟩, h1, h2, fun y hy h => h3 y.1 hy h⟩
      simp only [eT, eX]
      constructor
      · rintro (⟨a, h1, h2⟩ | ⟨h1, h2⟩)
        · have h1 : Gd s a.1 y := h1
          rcases hg s with ⟨a', h3, h4⟩ | ⟨h3, -⟩
          · have ma' : a' ∈ Lev V b := t _ mA _ h3.1
            have mg : g s ∈ Lev V b := t _ mL _ h3.2.1
            by_cases c : a.1 = a'
            · rw [← c] at h3; exact uq h1 h3
            · rcases lx_total (S.hA _ h1.1) (S.hA _ h3.1) c with q | q
              · exact absurd q (h4 _ _ h1)
              · exact absurd q (h2 ⟨a', ma'⟩ ⟨_, mg⟩ h3)
          · exact absurd ⟨_, _, h1⟩ h3
        · rcases hg s with ⟨a', h3, h4⟩ | ⟨h3, h4⟩
          · exact absurd ⟨⟨a', t _ mA _ h3.1⟩, ⟨_, t _ mL _ h3.2.1⟩, h3⟩ h1
          · rw [h2, h4]
      · intro ey
        rcases hg s with ⟨a', h3, h4⟩ | ⟨h3, h4⟩
        · refine .inl ⟨⟨a', t _ mA _ h3.1⟩, ?_, fun a x h => h4 _ _ h⟩
          rw [ey]; exact h3
        · exact .inr ⟨fun ⟨a, x, h⟩ => h3 ⟨_, _, h⟩, ey.trans h4⟩
  refine ⟨⟨fun s => g (s ∘ a), N, g, a, sg, rfl⟩, AE.mono h3 fun s ⟨a', ha', x, hx, th, r⟩ => ?_⟩
  have e' : (fun i => (F i).1 s) = fun i => f i (s ∘ a) := funext fun i => congrFun (e i) s
  change R (Fin.snoc (fun i => (F i).1 s) (g (s ∘ a)))
  rw [e'] at r ⊢
  rcases hg (s ∘ a) with ⟨_, h, -⟩ | ⟨h, -⟩
  · exact h.2.2.2
  · exact absurd ⟨a', x, ha', hx, th, r⟩ h

end Choice
end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
