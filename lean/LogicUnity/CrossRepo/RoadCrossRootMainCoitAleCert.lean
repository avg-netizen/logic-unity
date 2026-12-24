import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleTru

/-!
# The truth relation of an element of L_δ[V] is in L_δ[V], for each limit δ

`cert_unif`: a < δ, I ∈ L_a[V]. There is b < δ such that each E ∈ L_a[V] has in L_b[V] a set of assignments and, for each formula with variables in I and code in L_a[V], a partial truth relation. One b
is enough for all E and all formulas, because an assignment is a set of pairs and not a nested sequence.
`Crt V B y E`: B has a certificate that y is a definable subset of E. `crt_sound`: a certificate is right. `crt_at`, `crt_unif`: **certificates exist**, below each limit δ; if ω < δ, in one level for all E in L_a[V].
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open Rel Cert
open PlainMeas.Jh (tg tg_inj dl_def)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {V : Set ZFSet.{u}} {a b δ : Ordinal.{u}}

theorem Uf.dl {k : ℕ} {Q : Set ZFSet.{u} → (Fin k → ZFSet.{u}) → Prop} (h : Uf k Q) (b : Ordinal.{u}) : Dl V (Lev V b) k fun v => Q V fun i => (v i).1 := by
  obtain ⟨φ, h⟩ := h; exact (φ.dl b).congr fun v => h V _

/-- A definable subset is given by a definable relation. -/
theorem def_dl {X : Set ZFSet.{u}} {y : ZFSet.{u}} (h : y ∈ Def V X) : Dl V X 1 fun v => (v 0).1 ∈ y := by
  obtain ⟨m, χ, p, k⟩ := h
  refine ⟨m, χ, p, fun v => (k _).trans ?_⟩
  rw [show v = fun _ => v 0 from funext fun i => by rw [Subsingleton.elim i 0], Fin.append_right_eq_snoc]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(v 0).2, h⟩⟩

/-- A finite set of elements of a level is in the next level. -/
theorem fin_mem {s : Set ZFSet.{u}} (hs : s.Finite) (h : ∀ z ∈ s, z ∈ Lev V a) : ∃ y ∈ Lev V (Order.succ a), ∀ z, z ∈ y ↔ z ∈ s := by
  have : Dl V (Lev V a) 1 fun v => (v 0).1 ∈ s := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact Df.false.congr fun v => by simp
    | @insert x s _ _ ih => exact ((Dl.eqc (h x (.inl rfl)) 0).or (ih fun z hz => h z (.inr hz))).congr fun v => Iff.rfl
  obtain ⟨y, hy, k⟩ := Dl.cut (V := V) (a := a) (Q := fun z => z ∈ s) this
  exact ⟨y, hy, fun z => (k z).trans (and_iff_right_of_imp (h z))⟩

/-! ### Truth with the quantifiers over sets -/

/-- As `sat`, where a changed assignment is an element of A. -/
def sA (V : Set ZFSet.{u}) (I E A : ZFSet.{u}) : Fr.{u} → ZFSet.{u} → Prop
  | .mem i j, a => ∃ x ∈ E, ∃ y ∈ E, ZFSet.pair i x ∈ a ∧ ZFSet.pair j y ∈ a ∧ x ∈ y
  | .eq i j, a => ∃ x ∈ E, ZFSet.pair i x ∈ a ∧ ZFSet.pair j x ∈ a
  | .big i, a => ∃ x ∈ E, ZFSet.pair i x ∈ a ∧ x ∈ V
  | .nand f g, a => ¬ (sA V I E A f a ∧ sA V I E A g a)
  | .ex i f, a => ∃ x ∈ E, ∃ a' ∈ A, Upd I E a' a i x ∧ sA V I E A f a'

theorem sA_iff {I E A : ZFSet.{u}} (hA : Asg I E A) : ∀ {f : Fr.{u}}, f.ix I → ∀ {a : ZFSet.{u}}, a ∈ A → (sA V I E A f a ↔ sat V E f (rel a))
  | .mem _ _, _, _, _ => Iff.rfl
  | .eq _ _, _, _, _ => Iff.rfl
  | .big _, _, _, _ => Iff.rfl
  | .nand _ _, h, _, ha => not_congr (and_congr (sA_iff hA h.1 ha) (sA_iff hA h.2 ha))
  | .ex _ _, h, _, ha => (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => and_congr_right fun ha' => and_congr_right fun _ => sA_iff hA h.2 ha').trans (sat_ex hA h.1 h.2 ha).symm

/-- **One level is enough for all formulas.** -/
theorem sA_loc {I : ZFSet.{u}} (hI : I ∈ Lev V a) : ∀ {f : Fr.{u}}, f.ix I → Loc V a a 3 fun v => sA V I (v 0) (v 1) f (v 2) := by
  have t := lev_transitive (V := V) a
  have c1 {k : ℕ} {Q : Set ZFSet.{u} → (Fin (k+1) → ZFSet.{u}) → Prop} (h : Uf (k+1) Q) {i : ZFSet.{u}} (hi : i ∈ Lev V a) : Loc V a a k fun v => Q V (Fin.snoc v i) := (h.loc (V := V)).cst hi hi
  have c2 {k : ℕ} {Q : Set ZFSet.{u} → (Fin (k+2) → ZFSet.{u}) → Prop} (h : Uf (k+2) Q) {i j : ZFSet.{u}} (hi : i ∈ Lev V a) (hj : j ∈ Lev V a) :
      Loc V a a k fun v => Q V (Fin.snoc (Fin.snoc v i : Fin (k+1) → ZFSet.{u}) j) := ((h.loc (V := V)).cst hj hj).cst (Q' := fun v => Q V (Fin.snoc v j)) hi hi
  intro f
  induction f with
  | mem i j =>
    intro h
    exact c2 (k := 3) (Q := fun _ v => ∃ x ∈ v 0, ∃ y ∈ v 0, ZFSet.pair (v 3) x ∈ v 2 ∧ ZFSet.pair (v 4) y ∈ v 2 ∧ x ∈ y) (by uf) (t _ hI _ h.1) (t _ hI _ h.2)
  | eq i j => intro h; exact c2 (k := 3) (Q := fun _ v => ∃ x ∈ v 0, ZFSet.pair (v 3) x ∈ v 2 ∧ ZFSet.pair (v 4) x ∈ v 2) (by uf) (t _ hI _ h.1) (t _ hI _ h.2)
  | big i => intro h; exact c1 (k := 3) (Q := fun V v => ∃ x ∈ v 0, ZFSet.pair (v 3) x ∈ v 2 ∧ x ∈ V) (by uf) (t _ hI _ h)
  | nand f g ih ih' => exact fun h => ((ih h.1).and (ih' h.2)).not
  | ex i f ih =>
    intro h
    refine Loc.ex (Q := fun v x => ∃ a' ∈ v 1, Upd I (v 0) a' (v 2) i x ∧ sA V I (v 0) (v 1) f a') 0 ?_
    refine Loc.ex (Q := fun v a' => Upd I (v 0) a' (v 2) i (v 3) ∧ sA V I (v 0) (v 1) f a') 1 (Loc.and ?_ ((ih h.2).ren ![0, 1, 4]))
    exact c2 (k := 5) (Q := fun _ v => Upd (v 5) (v 0) (v 4) (v 2) (v 6) (v 3)) (by apply uf_upd <;> exact ⟨_, fun _ => rfl⟩) hI (t _ hI _ h.1)

theorem loc_fin {k : ℕ} {s : Set Fr.{u}} (hs : s.Finite) {R : Fr.{u} → (Fin k → ZFSet.{u}) → Prop} (h : ∀ f ∈ s, Loc V a b k (R f)) : Loc V a b k fun v => ∃ f ∈ s, R f v := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact Loc.false.congr fun v _ => by simp
  | @insert x s _ _ ih => exact ((h x (.inl rfl)).or (ih fun f hf => h f (.inr hf))).congr fun v _ => by simp

/-! ### The sets of assignments and the partial truth relations -/

/-- The assignments among the elements of G. -/
noncomputable def asg (G I E : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun a => (∀ z ∈ a, ∃ i ∈ I, ∃ x ∈ E, z = ZFSet.pair i x) ∧ ∀ i ∈ I, ∀ x ∈ E, ∀ y ∈ E, ZFSet.pair i x ∈ a → ZFSet.pair i y ∈ a → x = y) G

theorem asg_asg {I E G : ZFSet.{u}} (hI : I ∈ Lev V a) (hE : E ∈ Lev V a) {g : Ordinal.{u}} (hg : g = Order.succ (Order.succ a)) (hG : ∀ z, z ∈ G ↔ z ∈ Lev V (Order.succ g)) : Asg I E (asg G I E) := by
  have t := lev_transitive (V := V) a
  have ag : a ≤ g := hg ▸ (Order.le_succ _).trans (Order.le_succ _)
  refine ⟨fun r hr => (ZFSet.mem_sep.mp hr).2.2, ⟨∅, ZFSet.mem_sep.mpr ⟨(hG _).mpr ?_, fun z hz => absurd hz (ZFSet.notMem_empty _), fun i _ x _ y _ h => absurd h (ZFSet.notMem_empty _)⟩,
    fun i _ x _ => ZFSet.notMem_empty _⟩, fun r hr i hi x hx => ?_⟩
  · have := (ord_mem (V := V) (Order.succ g) 0).mpr (Order.bot_lt_succ g); rwa [Ordinal.toZFSet_zero] at this
  obtain ⟨r1, r2, r3⟩ := ZFSet.mem_sep.mp hr
  have hr := (hG r).mp r1
  rw [lev_succ] at hr
  have pg {j y : ZFSet.{u}} (hj : j ∈ I) (hy : y ∈ E) : ZFSet.pair j y ∈ Lev V g := by rw [hg]; exact pair_two (t _ hI _ hj) (t _ hE _ hy)
  have D : Dl V (Lev V g) 1 fun v => ((v 0).1 ∈ r ∧ ¬ ∃ y ∈ E, (v 0).1 = ZFSet.pair i y) ∨ (v 0).1 = ZFSet.pair i x := by
    refine ((def_dl hr).and (Df.not ?_)).or (Dl.eqc (pg hi hx) 0)
    have u : Uf.{u} 3 fun _ v => ∃ y ∈ v 1, v 0 = ZFSet.pair (v 2) y := by uf
    exact (Df.fixN (n := 1) (k := 2) (u.dl (V := V) g) ![⟨E, lev_mono ag hE⟩, ⟨i, lev_mono ag (t _ hI _ hi)⟩]).congr fun v => Iff.rfl
  obtain ⟨r', h', k⟩ := Dl.cut (V := V) (a := g) (Q := fun z => (z ∈ r ∧ ¬ ∃ y ∈ E, z = ZFSet.pair i y) ∨ z = ZFSet.pair i x) D
  have up : Upd I E r' r i x := by
    intro j hj y hy
    rw [k]
    simp only [pg hj hy, true_and, ZFSet.pair_inj]
    constructor
    · rintro (⟨h1, h2⟩ | h1)
      · exact .inr ⟨fun e => h2 ⟨y, hy, e, rfl⟩, h1⟩
      · exact .inl h1
    · rintro (h1 | ⟨h1, h2⟩)
      · exact .inr h1
      · exact .inl ⟨h2, fun ⟨_, _, e, _⟩ => h1 e⟩
  refine ⟨r', ZFSet.mem_sep.mpr ⟨(hG _).mpr h', fun z hz => ?_, fun j hj y hy y' hy' h1 h2 => ?_⟩, up⟩
  · rcases ((k z).mp hz).2 with h | h
    · exact r2 z h.1
    · exact ⟨i, hi, x, hx, h⟩
  · rcases (up j hj y hy).mp h1 with ⟨e, h3⟩ | ⟨e, h3⟩ <;> rcases (up j hj y' hy').mp h2 with ⟨e', h4⟩ | ⟨e', h4⟩
    · exact h3.trans h4.symm
    · exact absurd e e'
    · exact absurd e' e
    · exact r3 j hj y hy y' hy' h3 h4

variable [LE : Fact (Order.IsSuccLimit δ)]

/-- **Partial truth relations in one level.** -/
theorem cert_unif (ha : a < δ) {I : ZFSet.{u}} (hI : I ∈ Lev V a) : ∃ b < δ, a ≤ b ∧ (∀ k, tt k ∈ Lev V b) ∧ ∀ E ∈ Lev V a, ∃ A ∈ Lev V b, Asg I E A ∧
    ∀ f : Fr.{u}, f.ix I → code f ∈ Lev V a → ∃ D ∈ Lev V b, ∃ S ∈ Lev V b, Cor V tt E I A D S ∧ code f ∈ D := by
  obtain ⟨G, hG, kG⟩ := box (V := V) (δ := δ) (lsucc (lsucc (lsucc ha)))
  have Gδ : G ∈ Lev V δ := lev_mono (lsucc (lsucc (lsucc (lsucc ha)))).le hG
  have Iδ : I ∈ Lev V δ := lev_mono ha.le hI
  have bA : BF V δ 1 fun v => asg G I (v 0) := by
    refine BF.sep (Q := fun v a => (∀ z ∈ a, ∃ i ∈ I, ∃ x ∈ v 0, z = ZFSet.pair i x) ∧ ∀ i ∈ I, ∀ x ∈ v 0, ∀ y ∈ v 0, ZFSet.pair i x ∈ a → ZFSet.pair i y ∈ a → x = y) (.cst Gδ) ?_
    bq <;> exact BF.pair vb vb
  obtain ⟨a', ha', k1⟩ := bA.1 a ha
  obtain ⟨d, hd, kd⟩ : ∃ d < δ, ∀ k, tt k ∈ Lev V d := by
    have m (n : ℕ) : tg.{u} n ∈ Lev V δ := by
      induction n with
      | zero => exact (BF.emp (V := V) (δ := δ) (k := 0)).into (v := Fin.elim0) fun i => i.elim0
      | succ n ih => exact (BF.sing (V := V) (δ := δ) (k := 0) (.cst ih)).into (v := Fin.elim0) fun i => i.elim0
    choose d h1 h2 using fun k : Fin 5 => lev_lt LE.out (m k.1)
    obtain ⟨i, hi⟩ := Finite.exists_max d
    exact ⟨d i, h1 i, fun k => lev_mono (hi k) (h2 k)⟩
  let a2 := max (max a a') d
  have h2 : a2 < δ := max_lt (max_lt ha ha') hd
  let a3 := Order.succ (Order.succ a2)
  have h3 : a3 < δ := lsucc (lsucc h2)
  obtain ⟨B, hB, kB⟩ := box (V := V) (δ := δ) h3
  let a1 := Order.succ a3
  have l2 : a2 ≤ a1 := (Order.le_succ _).trans ((Order.le_succ _).trans (Order.le_succ _))
  have l0 : a ≤ a2 := (le_max_left _ _).trans (le_max_left _ _)
  have l1 : a' ≤ a2 := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨Order.succ a1, lsucc (lsucc h3), (l0.trans l2).trans (Order.le_succ _), fun k => lev_mono (((le_max_right _ _).trans l2).trans (Order.le_succ _)) (kd k), fun E hE => ?_⟩
  have mA : asg G I E ∈ Lev V a' := k1 (fun _ => E) fun _ => hE
  have hA : Asg I E (asg G I E) := asg_asg hI hE rfl kG
  refine ⟨_, lev_mono ((l1.trans l2).trans (Order.le_succ _)) mA, hA, fun f hf cf => ?_⟩
  have cg {g : Fr.{u}} (hg : g ∈ Sb f) : code g ∈ Lev V a := sb_code (lev_transitive a) cf hg
  obtain ⟨D, hD, kD⟩ := fin_mem (V := V) (a := a) ((sb_fin f).image code) (by rintro _ ⟨g, hg, rfl⟩; exact cg hg)
  have kD (c) : c ∈ D ↔ ∃ g ∈ Sb f, c = code g := (kD c).trans ⟨fun ⟨g, h, e⟩ => ⟨g, h, e.symm⟩, fun ⟨g, h, e⟩ => ⟨g, h, e.symm⟩⟩
  have L : Loc V a1 a1 3 fun v => ∃ g ∈ Sb f, ∃ r ∈ v 1, v 2 = ZFSet.pair (code g) r ∧ sA V I (v 0) (v 1) g r := by
    refine loc_fin (sb_fin f) fun g hg => ?_
    refine Loc.ex (Q := fun v r => v 2 = ZFSet.pair (code g) r ∧ sA V I (v 0) (v 1) g r) 1 (Loc.and ?_ ((sA_loc (lev_mono (l0.trans l2) hI) (sb_ix hf hg)).ren ![0, 1, 3]))
    have u : Uf.{u} 5 fun _ v => v 2 = ZFSet.pair (v 4) (v 3) := by uf
    have m := lev_mono (l0.trans l2) (cg hg)
    exact (u.loc (V := V)).cst (k := 4) m m
  obtain ⟨S, hS, kS⟩ := L.cut (k := 2) le_rfl (v := ![E, asg G I E]) (Fin.forall_fin_two.mpr ⟨lev_mono (l0.trans l2) hE, lev_mono (l1.trans l2) mA⟩) hB
  have kS (z) : z ∈ S ↔ z ∈ B ∧ ∃ g ∈ Sb f, ∃ r ∈ asg G I E, z = ZFSet.pair (code g) r ∧ sA V I E (asg G I E) g r := kS z
  refine ⟨D, lev_mono (Order.succ_le_succ (l0.trans l2)) hD, S, hS, cor_of hA hf kD fun g hg r hr => ?_, (kD _).mpr ⟨f, sb_self f, rfl⟩⟩
  rw [kS, ← sA_iff hA (sb_ix hf hg) hr]
  constructor
  · rintro ⟨-, g', _, r', _, e, h⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
    rw [code_inj e1, e2]; exact h
  · intro h
    refine ⟨(kB _).mpr (pair_two (lev_mono l0 (cg hg)) (lev_mono l1 (lev_transitive (V := V) _ _ mA _ hr))), g, hg, r, hr, rfl, h⟩

/-! ### Certificates for definable subsets -/

/-- **B has a certificate for "y is a definable subset of E".** -/
def Crt (V : Set ZFSet.{u}) (B y E : ZFSet.{u}) : Prop := ∃ t0 ∈ B, ∃ t1 ∈ B, ∃ t2 ∈ B, ∃ t3 ∈ B, ∃ t4 ∈ B, ∃ I ∈ B, ∃ A ∈ B, ∃ D ∈ B, ∃ S ∈ B, ∃ c ∈ D, ∃ a ∈ A, ∃ i ∈ I,
  Asg I E A ∧ Cor V ![t0, t1, t2, t3, t4] E I A D S ∧ (∀ x ∈ y, x ∈ E) ∧ ∀ x ∈ E, x ∈ y ↔ ∃ a' ∈ A, Upd I E a' a i x ∧ ZFSet.pair c a' ∈ S

theorem uf_crt {k : ℕ} {f g h : (Fin k → ZFSet.{u}) → ZFSet.{u}} (hf : Vz k f) (hg : Vz k g) (hh : Vz k h) : Uf k fun V v => Crt V (f v) (g v) (h v) := by
  have : Uf.{u} 3 fun V v => Crt V (v 0) (v 1) (v 2) := by
    unfold Crt
    uf
    · apply uf_asg <;> exact ⟨_, fun _ => rfl⟩
    · refine (uf_cor (t := ![fun v => v 3, fun v => v 4, fun v => v 5, fun v => v 6, fun v => v 7]) (fun i => by fin_cases i <;> exact ⟨_, fun _ => rfl⟩)
        (f₁ := fun v => v 2) (f₂ := fun v => v 8) (f₃ := fun v => v 9) (f₄ := fun v => v 10) (f₅ := fun v => v 11) ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩).congr
        fun V v => iff_of_eq (congrArg (fun s => Cor V s _ _ _ _ _) (funext fun i => ?_))
      fin_cases i <;> rfl
    · apply uf_upd <;> exact ⟨_, fun _ => rfl⟩
  exact this.sub (F := ![f, g, h]) (by intro i; fin_cases i <;> assumption)

omit LE in
/-- **A certificate is right.** -/
theorem crt_sound {B y E : ZFSet.{u}} {X : Set ZFSet.{u}} (hE : ∀ z, z ∈ E ↔ z ∈ X) (h : Crt V B y E) : y ∈ Def V X := by
  obtain ⟨t0, _, t1, _, t2, _, t3, _, t4, _, I, _, A, _, D, _, S, _, c, hc, a, ha, i, hi, hA, hC, h1, h2⟩ := h
  obtain ⟨f, f1, -, f3⟩ := cor_sound hA hC c hc
  refine sat_def (i₀ := i) hE hA ha f1 fun x => ?_
  refine ⟨fun hx => ⟨h1 x hx, ?_⟩, fun ⟨hx, k⟩ => ?_⟩
  · obtain ⟨a', h3, h4, h5⟩ := (h2 x (h1 x hx)).mp hx
    exact (sat_congr f1 fun j hj y hy => (h4 j hj y hy).symm).mpr ((f3 a' h3).mp h5)
  · obtain ⟨a', h3, h4⟩ := hA.2.2 a ha i hi x hx
    exact (h2 x hx).mpr ⟨a', h3, h4, (f3 a' h3).mpr ((sat_congr f1 fun j hj y hy => (h4 j hj y hy).symm).mp k)⟩

/-- Certificates from partial truth relations. -/
theorem crt_core {I E : ZFSet.{u}} (hI : I ∈ Lev V b) (tb : ∀ k, tt k ∈ Lev V b) {A : ZFSet.{u}} (mA : A ∈ Lev V b) (hA : Asg I E A) {X : Set ZFSet.{u}} (hE : ∀ z, z ∈ E ↔ z ∈ X)
    {n : ℕ} {χ : F (n+1)} {p : Fin n → X} {f : Fr.{u}} (kf : ∀ (V X : Set ZFSet.{u}) (E : ZFSet.{u}), (∀ z, z ∈ E ↔ z ∈ X) → ∀ v : Fin (n+1) → X, sat V E f (tr v) ↔ In' V X χ v)
    (fI : f.ix I) (nI : ∀ m < n+1, nz m ∈ I) {D S : ZFSet.{u}} (mD : D ∈ Lev V b) (mS : S ∈ Lev V b) (hC : Cor V tt E I A D S) (hf : code f ∈ D) {y : ZFSet.{u}}
    (k : ∀ z, z ∈ y ↔ ∃ h : z ∈ X, In' V X χ (Fin.snoc p ⟨z, h⟩)) {B : ZFSet.{u}} (hB : ∀ z ∈ Lev V b, z ∈ B) : Crt V B y E := by
  obtain ⟨a, ha, ka⟩ := asg_tup hE hA (fun m hm => nI m (hm.trans (Nat.lt_succ_self n))) p
  refine ⟨_, hB _ (tb 0), _, hB _ (tb 1), _, hB _ (tb 2), _, hB _ (tb 3), _, hB _ (tb 4), I, hB _ hI, A, hB _ mA, D, hB _ mD, S, hB _ mS, _, hf, a, ha, nz n, nI n (Nat.lt_succ_self n), hA, ?_,
    fun x hx => (hE x).mpr ((k x).mp hx).1, fun x hx => ?_⟩
  · rwa [show ![tt.{u} 0, tt 1, tt 2, tt 3, tt 4] = tt from funext fun i => by fin_cases i <;> rfl]
  · obtain ⟨g, -, g2, g3⟩ := cor_sound hA hC _ hf
    rw [codet_tt] at g2
    obtain rfl := code_inj g2
    have hx' := (hE x).mp hx
    have e : x ∈ y ↔ sat V E f (upr (rel a) (nz n) x) := by
      rw [k]
      refine Iff.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx', h⟩⟩ ((kf V X E hE (Fin.snoc p ⟨x, hx'⟩)).symm.trans ?_)
      rw [← tr_snoc]
      exact sat_congr fI fun j hj z hz => or_congr Iff.rfl (and_congr_right fun _ => (ka j hj z hz).symm)
    rw [e]
    constructor
    · intro h
      obtain ⟨a', h3, h4⟩ := hA.2.2 a ha _ (nI n (Nat.lt_succ_self n)) x hx
      exact ⟨a', h3, h4, (g3 a' h3).mpr ((sat_congr fI fun j hj y hy => (h4 j hj y hy).symm).mp h)⟩
    · rintro ⟨a', h3, h4, h5⟩
      exact (sat_congr fI fun j hj y hy => (h4 j hj y hy).symm).mpr ((g3 a' h3).mp h5)

/-- **Certificates exist** below each limit. -/
theorem crt_at {E : ZFSet.{u}} (mE : E ∈ Lev V δ) {X : Set ZFSet.{u}} (hE : ∀ z, z ∈ E ↔ z ∈ X) {y : ZFSet.{u}} (hy : y ∈ Def V X) : ∃ b < δ, ∀ B, (∀ z ∈ Lev V b, z ∈ B) → Crt V B y E := by
  obtain ⟨n, χ, p, k⟩ := hy
  obtain ⟨f, N, hf, kf⟩ := exists_fr.{u} (n+1) χ
  have ωδ : ω ≤ δ := omega0_le_of_isSuccLimit LE.out
  let I := nz.{u} (max N (n+1))
  have nI (m : ℕ) (hm : m < max N (n+1)) : nz.{u} m ∈ I := zmem.mpr (by exact_mod_cast hm)
  obtain ⟨a1, h1, k1⟩ := lev_lt LE.out mE
  obtain ⟨a2, h2, k2⟩ := lev_lt LE.out (lev_mono ωδ (hf.lev (V := V)))
  obtain ⟨a3, h3, k3⟩ := lev_lt LE.out ((ord_mem (V := V) δ _).mpr ((natCast_lt_omega0 (max N (n+1))).trans_le ωδ))
  have mm {x : ZFSet.{u}} {c : Ordinal.{u}} (h : c ≤ max a1 (max a2 a3)) (hx : x ∈ Lev V c) := lev_mono h hx
  obtain ⟨b, hb, ab, tb, h⟩ := cert_unif (V := V) (max_lt h1 (max_lt h2 h3)) (I := I) (mm ((le_max_right _ _).trans (le_max_right _ _)) k3)
  obtain ⟨A, mA, hA, h⟩ := h E (mm (le_max_left _ _) k1)
  have fI := hf.ix fun m hm => nI m (hm.trans_le (le_max_left _ _))
  obtain ⟨D, mD, S, mS, hC, cD⟩ := h f fI (mm ((le_max_left _ _).trans (le_max_right _ _)) k2)
  exact ⟨b, hb, fun B hB => crt_core (lev_mono ab (mm ((le_max_right _ _).trans (le_max_right _ _)) k3)) tb mA hA hE kf fI (fun m hm => nI m (hm.trans_le (le_max_right _ _))) mD mS hC cD k hB⟩

/-- **One level has the certificates for all E in L_a[V]**, if ω < δ. -/
theorem crt_unif (hω : ω < δ) (ha : a < δ) : ∃ b < δ, ∀ E ∈ Lev V a, ∀ X : Set ZFSet.{u}, (∀ z, z ∈ E ↔ z ∈ X) → ∀ y ∈ Def V X, ∀ B, (∀ z ∈ Lev V b, z ∈ B) → Crt V B y E := by
  let I := (ω : Ordinal.{u}).toZFSet
  have nI (m : ℕ) : nz.{u} m ∈ I := zmem.mpr (natCast_lt_omega0 m)
  have l : Order.succ ω ≤ max a (Order.succ ω) := le_max_right _ _
  have mI : I ∈ Lev V (max a (Order.succ ω)) := (ord_mem _ _).mpr ((Order.lt_succ _).trans_le l)
  obtain ⟨b, hb, ab, tb, h⟩ := cert_unif (V := V) (max_lt ha (lsucc hω)) mI
  refine ⟨b, hb, fun E mE X hE y hy B hB => ?_⟩
  obtain ⟨n, χ, p, k⟩ := hy
  obtain ⟨f, N, hf, kf⟩ := exists_fr.{u} (n+1) χ
  obtain ⟨A, mA, hA, h⟩ := h E (lev_mono (le_max_left _ _) mE)
  have fI := hf.ix (I := I) fun m _ => nI m
  obtain ⟨D, mD, S, mS, hC, cD⟩ := h f fI (lev_mono ((Order.le_succ _).trans l) hf.lev)
  exact crt_core (lev_mono ab mI) tb mA hA hE kf fI (fun m _ => nI m) mD mS hC cD k hB

end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
