import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleOmega

/-!
# Choice almost everywhere, for each limit δ

`choice_ae`: R is in `Bq`, the F_i are functions of L_δ[V] and d < δ. If for almost all s there is y in L_d[V] with R(F(s), y), then there is one function G of L_δ[V] with R(F(s), G(s)) for almost all s.

`Src`: a bounded relation Th(c, a, x), "the formula c defines x from the finite set a of ordinals and the set of the levels", and `exists_src`: there is one that gives a name to each x in L_d[V].
Its truth values come from the certificates of `cert_unif`; L_δ[V] need not have a level that is closed under anything more than pairs.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open Rel
open PlainMeas.Jh (IsY)
open Cld (Fos Lx lx_min lx_total ozm fin_lev)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### The names -/

section Src
variable {V : Set ZFSet.{u}} {δ : Ordinal.{u}} [LE : Fact (Order.IsSuccLimit δ)]

theorem bx_in {a : Ordinal.{u}} (h : a < δ) : bx V a ∈ Lev V δ := lev_mono (lsucc h).le (bx_mem V a)

theorem bq_lx {k : ℕ} {f g : (Fin k → ZFSet.{u}) → ZFSet.{u}} (hf : BF V δ k f) (hg : BF V δ k g) : Bq V δ k fun v => Lx (f v) (g v) := by
  have : Bq V δ 2 fun v => ∃ x ∈ v 1, ¬ x ∈ v 0 ∧ (∀ y ∈ v 0, x ∈ y → y ∈ v 1) ∧ ∀ y ∈ v 1, x ∈ y → y ∈ v 0 := by bq
  refine (this.comp (F := ![f, g]) (by intro i; fin_cases i <;> assumption)).congr fun v => ?_
  change Lx (f v) (g v) ↔ ∃ x ∈ g v, ¬ x ∈ f v ∧ (∀ y ∈ f v, x ∈ y → y ∈ g v) ∧ ∀ y ∈ g v, x ∈ y → y ∈ f v
  refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨fun y hy hx => (h y hx (.inl hy)).mp hy, fun y hy hx => (h y hx (.inr hy)).mpr hy⟩, fun h y hx _ => ⟨fun hy => h.1 y hy hx, fun hy => h.2 y hy hx⟩⟩

variable (V δ) in
/-- Names for the elements of L_d[V]: c is a formula, a is a finite set of ordinals, and Th c a x says that x is the set with this name. -/
structure Src (d : Ordinal.{u}) (Y AF : ZFSet.{u}) (Th : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) : Prop where
  wd : ω ≤ d
  dδ : d < δ
  mY : Y ∈ Lev V δ
  mA : AF ∈ Lev V δ
  hY : IsY (Lev V) Y d
  hA : ∀ a ∈ AF, Fos d a
  th : Bq V δ 3 fun v => Th (v 0) (v 1) (v 2)
  uq : ∀ {c a x x'}, x ∈ Lev V d → Th c a x → Th c a x' → x = x'
  all : ∀ x ∈ Lev V d, ∃ c ∈ Lev V ω, ∃ a ∈ AF, Th c a x

theorem Src.bq {d : Ordinal.{u}} {Y AF : ZFSet.{u}} {Th : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} (S : Src V δ d Y AF Th) {k : ℕ} {f g h : (Fin k → ZFSet.{u}) → ZFSet.{u}}
    (hf : BF V δ k f) (hg : BF V δ k g) (hh : BF V δ k h) : Bq V δ k fun v => Th (f v) (g v) (h v) :=
  S.th.comp (F := ![f, g, h]) (by intro i; fin_cases i <;> assumption)

/-- r is the assignment 0 ↦ a, 1 ↦ Y, 2 ↦ v. -/
def Ra (W E Y a v r : ZFSet.{u}) : Prop := ∀ i ∈ W, ∀ z ∈ E, ZFSet.pair i z ∈ r ↔ i = nz 0 ∧ z = a ∨ i = nz 1 ∧ z = Y ∨ i = nz 2 ∧ z = v

theorem exists_src (wδ : ω < δ) {d₀ : Ordinal.{u}} (h0 : d₀ < δ) : ∃ d Y AF Th, d₀ ≤ d ∧ Src V δ d Y AF Th := by
  have LL := LE.out
  let d := max d₀ ω
  have dδ : d < δ := max_lt h0 wδ
  obtain ⟨Y, hY, kY⟩ := exists_Y V d δ LL dδ
  obtain ⟨y0, hy0, mY⟩ := lev_lt LL hY
  let e := max (Order.succ d) y0
  have eδ : e < δ := max_lt (lsucc dδ) hy0
  have de : d < e := (Order.lt_succ d).trans_le (le_max_left _ _)
  have YE : Y ∈ Lev V e := lev_mono (le_max_right _ _) mY
  let W := (ω : Ordinal.{u}).toZFSet
  have nW (m : ℕ) : nz.{u} m ∈ W := ozm.mpr (natCast_lt_omega0 m)
  have we : ω < e := (le_max_right _ _).trans_lt de
  have mW : W ∈ Lev V (Order.succ e) := (ord_mem _ _).mpr (we.trans (Order.lt_succ e))
  obtain ⟨b, hb, ab, tb, cert⟩ := cert_unif (V := V) (lsucc eδ) mW
  obtain ⟨A, mA, hA, cert⟩ := cert (bx V e) (bx_mem V e)
  let Tr (c r : ZFSet.{u}) : Prop := ∃ D ∈ bx V b, ∃ S ∈ bx V b, Cor V tt (bx V e) W A D S ∧ c ∈ D ∧ ZFSet.pair c r ∈ S
  let Th (c a x : ZFSet.{u}) : Prop := ∀ v ∈ bx V e, (∃ r ∈ A, Ra W (bx V e) Y a v r ∧ Tr c r) ↔ v = x
  have up {z : ZFSet.{u}} (h : z ∈ Lev V b) : z ∈ Lev V δ := lev_mono hb.le h
  have mE : bx V e ∈ Lev V δ := bx_in eδ
  have mB : bx V b ∈ Lev V δ := bx_in hb
  have mW' : W ∈ Lev V δ := (ord_mem _ _).mpr wδ
  have mAδ := up mA
  have mn (m : ℕ) : nz.{u} m ∈ Lev V δ := (ord_mem _ _).mpr ((natCast_lt_omega0 m).trans wδ)
  have hTr : Bq V δ 2 fun v => Tr (v 0) (v 1) := by
    refine bq_ex (Q := fun v D => ∃ S ∈ bx V b, Cor V tt (bx V e) W A D S ∧ v 0 ∈ D ∧ ZFSet.pair (v 0) (v 1) ∈ S) (.cst mB) (bq_ex (Q := fun v S => Cor V tt (bx V e) W A (v 2) S ∧ v 0 ∈ v 2 ∧ ZFSet.pair (v 0) (v 1) ∈ S) (.cst mB) ?_)
    refine Bq.and ?_ (Bq.and (bq_mem vb vb) (bq_mem (.pair vb vb) vb))
    have u : Uf.{u} 10 fun V v => Cor V (fun i : Fin 5 => v (Fin.castAdd 5 i)) (v 5) (v 6) (v 7) (v 8) (v 9) :=
      uf_cor (t := fun i v => v (Fin.castAdd 5 i)) (fun i => ⟨_, fun _ => rfl⟩) ⟨5, fun _ => rfl⟩ ⟨6, fun _ => rfl⟩ ⟨7, fun _ => rfl⟩ ⟨8, fun _ => rfl⟩ ⟨9, fun _ => rfl⟩
    refine ((u.bq (V := V) (δ := δ)).comp (n := 4) (F := Fin.append (fun i _ => tt i) ![fun _ => bx V e, fun _ => W, fun _ => A, fun v => v 2, fun v => v 3]) fun i => ?_).congr fun v => ?_
    · refine Fin.addCases (m := 5) (n := 5) (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact .cst (up (tb i))
      · rw [Fin.append_right]; fin_cases i
        · exact .cst mE
        · exact .cst mW'
        · exact .cst mAδ
        · exact vb
        · exact vb
    · refine iff_of_eq (congrArg (fun s => Cor V s (bx V e) W A (v 2) (v 3)) (funext fun i => ?_))
      beta_reduce; rw [Fin.append_left]
  have hRa : Bq V δ 3 fun v => Ra W (bx V e) Y (v 0) (v 1) (v 2) := by
    unfold Ra
    refine bq_all (Q := fun v i => ∀ z ∈ bx V e, ZFSet.pair i z ∈ v 2 ↔ i = nz 0 ∧ z = v 0 ∨ i = nz 1 ∧ z = Y ∨ i = nz 2 ∧ z = v 1) (.cst mW')
      (bq_all (Q := fun v z => ZFSet.pair (v 3) z ∈ v 2 ↔ v 3 = nz 0 ∧ z = v 0 ∨ v 3 = nz 1 ∧ z = Y ∨ v 3 = nz 2 ∧ z = v 1) (.cst mE) ?_)
    refine (bq_mem (.pair vb vb) vb).iff (((bq_eq vb (.cst (mn 0))).and (bq_eq vb vb)).or (((bq_eq vb (.cst (mn 1))).and (bq_eq vb (.cst hY))).or ((bq_eq vb (.cst (mn 2))).and (bq_eq vb vb))))
  have hTh : Bq V δ 3 fun v => Th (v 0) (v 1) (v 2) := by
    refine bq_all (Q := fun v w => (∃ r ∈ A, Ra W (bx V e) Y (v 1) w r ∧ Tr (v 0) r) ↔ w = v 2) (.cst mE) (Bq.iff ?_ (bq_eq vb vb))
    refine bq_ex (Q := fun v r => Ra W (bx V e) Y (v 1) (v 3) r ∧ Tr (v 0) r) (.cst mAδ) (Bq.and ?_ ?_)
    · exact hRa.ren ![1, 3, 4]
    · exact hTr.ren ![0, 4]
  have hF : Bq V δ 1 fun v => Fos d (v 0) := by
    have o1 : d.toZFSet ∈ Lev V δ := (ord_mem _ _).mpr dδ
    have o2 : (Order.succ d).toZFSet ∈ Lev V δ := (ord_mem _ _).mpr (lsucc dδ)
    unfold Fos
    refine Bq.and (bq_all vb (bq_mem vb (.cst o1))) (bq_all (Q := fun v l => (∀ z ∈ v 0, ¬ z ∈ l) ∨ ∃ m ∈ v 0, m ∈ l ∧ ∀ z ∈ v 0, z ∈ l → z ∈ m ∨ z = m) (.cst o2) ?_)
    bq
  refine ⟨d, Y, ZFSet.sep (Fos d) (bx V e), Th, le_max_left _ _, ?_⟩
  refine ⟨le_max_right _ _, dδ, hY, set_mem hF mE, kY, fun a ha => (ZFSet.mem_sep.mp ha).2, hTh, fun {c a x x'} hx h h' => ?_, fun x hx => ?_⟩
  · have := mem_bx.mpr (lev_mono de.le hx)
    exact (h' x this).mp ((h x this).mpr rfl)
  · obtain ⟨a, fa, -, Q, ⟨φ, hφ⟩, kQ⟩ := od_all (Y := ⟨Y, YE⟩) de kY d le_rfl x hx
    obtain ⟨f, N, hf, kf⟩ := exists_fr.{u} 3 φ
    have fI := hf.ix (I := W) fun m _ => nW m
    obtain ⟨D, mD, S, mS, hC, cD⟩ := cert f fI (lev_mono (we.le.trans (Order.le_succ e)) hf.lev)
    refine ⟨code f, hf.lev, a.1, ZFSet.mem_sep.mpr ⟨mem_bx.mpr a.2, fa⟩, fun v hv => ?_⟩
    let w : Fin 3 → Lev V e := ![a, ⟨Y, YE⟩, ⟨v, mem_bx.mp hv⟩]
    have rw' (i z : ZFSet.{u}) : tr w i z ↔ i = nz 0 ∧ z = a.1 ∨ i = nz 1 ∧ z = Y ∨ i = nz 2 ∧ z = v := by
      constructor
      · rintro ⟨j, h1, h2⟩; fin_cases j
        · exact .inl ⟨h1, h2⟩
        · exact .inr (.inl ⟨h1, h2⟩)
        · exact .inr (.inr ⟨h1, h2⟩)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨0, h1, h2⟩
        · exact ⟨1, h1, h2⟩
        · exact ⟨2, h1, h2⟩
    have key {r : ZFSet.{u}} (hr : Ra W (bx V e) Y a.1 v r) : sat V (bx V e) f (rel r) ↔ v = x :=
      (sat_congr fI fun i hi z hz => (hr i hi z hz).trans (rw' i z).symm).trans ((kf V (Lev V e) (bx V e) (fun z => mem_bx) w).trans ((hφ V (Lev V e) (lev_transitive e) w).symm.trans (kQ ⟨v, mem_bx.mp hv⟩)))
    constructor
    · rintro ⟨r, hr, ra, D', _, S', _, hC', cD', hS'⟩
      obtain ⟨g, -, g2, g3⟩ := cor_sound hA hC' _ cD'
      rw [codet_tt] at g2
      obtain rfl := code_inj g2
      exact (key ra).mp ((g3 r hr).mp hS')
    · intro hx'
      obtain ⟨r, hr, kr⟩ := asg_tup (fun z => mem_bx) hA (fun m _ => nW m) w
      have ra : Ra W (bx V e) Y a.1 v r := fun i hi z hz => (kr i hi z hz).trans (rw' i z)
      obtain ⟨g, -, g2, g3⟩ := cor_sound hA hC _ cD
      rw [codet_tt] at g2
      obtain rfl := code_inj g2
      exact ⟨r, hr, ra, D, mem_bx.mpr mD, S, mem_bx.mpr mS, hC, cD, (g3 r hr).mpr ((key ra).mpr hx')⟩
end Src

/-! ### Choice -/

section Choice
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n k : ℕ}
variable (hL : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I : Type u} [LinearOrder I]

/-- **Choice almost everywhere.** -/
theorem choice_ae (F : Fin k → SName c V I) {R : (Fin (k+1) → ZFSet.{u}) → Prop} (hR : Bq V (typeLT A) (k+1) R) {d₀ : Ordinal.{u}} (hd : d₀ < typeLT A)
    (h : Lg hL H I {s | ∃ y ∈ Lev V d₀, R (Fin.snoc (fun i => (F i).1 s) y)}) : ∃ G : SName c V I, Lg hL H I {s | R (Fin.snoc (fun i => (F i).1 s) (G.1 s))} := by
  classical
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  have wδ : ω < typeLT A := (omega_lt hL H).trans (typein_lt_type _ c)
  obtain ⟨d, Y, AF, Th, d0, S⟩ := exists_src (V := V) wδ hd
  have mL : bx V d ∈ Lev V (typeLT A) := bx_in S.dδ
  have mC : bx V ω ∈ Lev V (typeLT A) := bx_in wδ
  -- step 1: the formula is in a finite level
  let P (v : Fin (k+1) → ZFSet.{u}) : Prop := ∃ B ∈ Y, ¬ v (Fin.last k) ∈ B ∧ (∀ z ∈ v (Fin.last k), z ∈ B) ∧ ∃ p ∈ bx V ω, p ∈ B ∧ ∃ a ∈ AF, ∃ x ∈ bx V d, Th p a x ∧
    R (Fin.snoc (fun i => v i.castSucc) x)
  have hP : Bq V (typeLT A) (k+1) P := by
    refine bq_ex (Q := fun v B => ¬ v (Fin.last k) ∈ B ∧ (∀ z ∈ v (Fin.last k), z ∈ B) ∧ ∃ p ∈ bx V ω, p ∈ B ∧ ∃ a ∈ AF, ∃ x ∈ bx V d, Th p a x ∧ R (Fin.snoc (fun i => v i.castSucc) x)) (.cst S.mY) ?_
    refine (bq_mem vb vb).not.and ((bq_all (Q := fun v z => z ∈ v (Fin.last (k+1))) vb (bq_mem vb vb)).and ?_)
    refine bq_ex (Q := fun v p => p ∈ v (Fin.last (k+1)) ∧ ∃ a ∈ AF, ∃ x ∈ bx V d, Th p a x ∧ R (Fin.snoc (fun i => v i.castSucc.castSucc) x)) (.cst mC) ((bq_mem vb vb).and ?_)
    refine bq_ex (Q := fun v a => ∃ x ∈ bx V d, Th (v (Fin.last (k+1+1))) a x ∧ R (Fin.snoc (fun i => v i.castSucc.castSucc.castSucc) x)) (.cst S.mA) ?_
    refine bq_ex (Q := fun v x => Th (v (Fin.last (k+1+1)).castSucc) (v (Fin.last (k+1+1+1))) x ∧ R (Fin.snoc (fun i => v i.castSucc.castSucc.castSucc.castSucc) x)) (.cst mL) ((S.bq vb vb vb).and ?_)
    exact hR.sn (F := fun i v => v i.castSucc.castSucc.castSucc.castSucc.castSucc) (fun i => .vr _) (.vr _)
  have h1 : Lg hL H I {s | ∃ m : ℕ, P (Fin.snoc (fun i => (F i).1 s) (m : Ordinal.{u}).toZFSet)} := by
    refine AE.mono h fun s ⟨y, hy, r⟩ => ?_
    obtain ⟨p, hp, a, ha, th⟩ := S.all y (lev_mono d0 hy)
    obtain ⟨o, ho, k1⟩ := lev_lt isSuccLimit_omega0 hp
    obtain ⟨m, rfl⟩ := lt_omega0.mp ho
    obtain ⟨B, -, kB⟩ := lev_set V (m : Ordinal.{u})
    refine ⟨m, B, (S.hY B).mpr ⟨_, ho.trans_le S.wd, kB⟩, ?_, ?_, p, mem_bx.mpr hp, (kB p).mpr k1, a, ha, y, mem_bx.mpr (lev_mono d0 hy), th, ?_⟩
    · rw [Fin.snoc_last]; exact fun c => lt_irrefl _ ((ord_mem _ _).mp ((kB _).mp c))
    · rw [Fin.snoc_last]; intro z hz
      obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp hz
      rw [← e]; exact (kB _).mpr ((ord_mem _ _).mpr ho)
    · simp only [Fin.snoc_castSucc]; exact r
  obtain ⟨m, h2⟩ := lg_omega hL H F hP h1
  -- step 2: one formula
  let R2 (p : ZFSet.{u}) (v : Fin k → ZFSet.{u}) (a : ZFSet.{u}) : Prop := ∃ x ∈ bx V d, Th p a x ∧ R (Fin.snoc v x)
  have up {p : ZFSet.{u}} (hp : p ∈ Lev V ω) : p ∈ Lev V (typeLT A) := lev_mono wδ.le hp
  have hR2 (p : ZFSet.{u}) (hp : p ∈ Lev V ω) : Bq V (typeLT A) k fun v => ∃ a ∈ AF, R2 p v a := by
    refine bq_ex (.cst S.mA) (bq_ex (Q := fun v x => Th p (v (Fin.last k)) x ∧ R (Fin.snoc (Fin.init v) x)) (.cst mL) ((S.bq (.cst (up hp)) vb vb).and ?_))
    exact hR.sn (F := fun i v => v i.castSucc.castSucc) (fun i => .vr _) (.vr _)
  obtain ⟨p, hp, h3⟩ : ∃ p ∈ Lev V ω, Lg hL H I {s | ∃ a ∈ AF, R2 p (fun i => (F i).1 s) a} := by
    have ff : {p | p ∈ Lev V ω ∧ p ∈ Lev V (m : Ordinal.{u})}.Finite := (fin_lev V m).subset fun p hp => hp.2
    obtain ⟨r, q, hq⟩ := ff.fin_embedding
    have mq (i) : q i ∈ Lev V ω := (show q i ∈ {p | p ∈ Lev V ω ∧ p ∈ Lev V (m : Ordinal.{u})} from hq ▸ Set.mem_range_self i).1
    obtain ⟨i, hi⟩ := lg_cover hL H (T := fun i => {s | ∃ a ∈ AF, R2 (q i) (fun i => (F i).1 s) a}) (fun i => rel_tame hL H F (Q := fun v => ∃ a ∈ AF, R2 (q i) v a) (hR2 _ (mq i)))
      (AE.mono h2 fun s ⟨B, hB, n1, n2, p, hp, pB, a, ha, x, hx, th, r⟩ => by
        rw [Fin.snoc_last] at n1 n2
        simp only [Fin.snoc_castSucc] at r
        obtain ⟨γ, hγ, kγ⟩ := (S.hY B).mp hB
        have e : γ ≤ m := not_lt.mp fun l => n1 ((kγ _).mpr ((ord_mem _ _).mpr l))
        have : p ∈ {p | p ∈ Lev V ω ∧ p ∈ Lev V (m : Ordinal.{u})} := ⟨mem_bx.mp hp, lev_mono e ((kγ p).mp pB)⟩
        rw [← hq] at this
        obtain ⟨i, rfl⟩ := this
        exact ⟨i, a, ha, x, hx, th, r⟩)
    exact ⟨q i, mq i, hi⟩
  -- step 3: the first finite set
  obtain ⟨N, a, f, hf, e⟩ := common hL F
  let Gd' (v : Fin k → ZFSet.{u}) (a x : ZFSet.{u}) : Prop := a ∈ AF ∧ x ∈ bx V d ∧ Th p a x ∧ R (Fin.snoc v x)
  let Gd (s : Fin N → Iio c) (a x : ZFSet.{u}) : Prop := Gd' (fun i => f i s) a x
  have uq {s a x x'} (h : Gd s a x) (h' : Gd s a x') : x = x' := S.uq (mem_bx.mp h.2.1) h.2.2.1 h'.2.2.1
  have ch (s : Fin N → Iio c) : ∃ g : ZFSet.{u}, (∃ a, Gd s a g ∧ ∀ a' x', Gd s a' x' → ¬ Lx a' a) ∨ (¬ ∃ a x, Gd s a x) ∧ g = ∅ := by
    by_cases q : ∃ a x, Gd s a x
    · obtain ⟨a, x, h⟩ := q
      obtain ⟨a, -, ⟨x, h⟩, mi⟩ := lx_min d (fun a => ∃ x, Gd s a x) ⟨a, S.hA a h.1, x, h⟩
      exact ⟨x, .inl ⟨a, h, fun a' x' h' => mi a' (S.hA a' h'.1) ⟨x', h'⟩⟩⟩
    · exact ⟨∅, .inr ⟨q, rfl⟩⟩
  choose g hg using ch
  have lg0 (s) : g s ∈ Lev V d := by
    rcases hg s with ⟨a, h, -⟩ | ⟨-, h⟩
    · exact mem_bx.mp h.2.1
    · rw [h]; have := (ord_mem (V := V) d 0).mpr (omega0_pos.trans_le S.wd); rwa [Ordinal.toZFSet_zero] at this
  -- the good pairs are given by a bounded formula
  have gd {m : ℕ} {F : Fin k → (Fin m → ZFSet.{u}) → ZFSet.{u}} {fa fx : (Fin m → ZFSet.{u}) → ZFSet.{u}} (hF : ∀ i, BF V (typeLT A) m (F i)) (ha : BF V (typeLT A) m fa) (hx : BF V (typeLT A) m fx) :
      Bq V (typeLT A) m fun v => Gd' (fun i => F i v) (fa v) (fx v) :=
    (bq_mem ha (.cst S.mA)).and ((bq_mem hx (.cst mL)).and ((S.bq (.cst (up hp)) ha hx).and (hR.sn hF hx)))
  have sg : SFun V g := by
    refine sfun_of hL hf S.dδ lg0 (Q := fun v =>
      (∃ a ∈ AF, Gd' (fun i => v i.castSucc) a (v (Fin.last k)) ∧ ∀ a' ∈ AF, ∀ x' ∈ bx V d, Gd' (fun i => v i.castSucc) a' x' → ¬ Lx a' a) ∨
      (¬ ∃ a ∈ AF, ∃ x ∈ bx V d, Gd' (fun i => v i.castSucc) a x) ∧ v (Fin.last k) = ∅) ?_ fun s y hy => ?_
    · refine Bq.or ?_ (Bq.and (Bq.not ?_) (bq_eq vb .emp))
      · refine bq_ex (Q := fun v a => Gd' (fun i => v i.castSucc) a (v (Fin.last k)) ∧ ∀ a' ∈ AF, ∀ x' ∈ bx V d, Gd' (fun i => v i.castSucc) a' x' → ¬ Lx a' a) (.cst S.mA) (Bq.and ?_ ?_)
        · exact gd (F := fun i v => v i.castSucc.castSucc) (fun i => .vr _) vb vb
        · refine bq_all (Q := fun v a' => ∀ x' ∈ bx V d, Gd' (fun i => v i.castSucc.castSucc) a' x' → ¬ Lx a' (v (Fin.last (k+1)))) (.cst S.mA)
            (bq_all (Q := fun v x' => Gd' (fun i => v i.castSucc.castSucc.castSucc) (v (Fin.last (k+1+1))) x' → ¬ Lx (v (Fin.last (k+1+1))) (v (Fin.last (k+1)).castSucc)) (.cst mL) ?_)
          exact (gd (F := fun i v => v i.castSucc.castSucc.castSucc.castSucc) (fun i => .vr _) vb vb).imp (bq_lx vb vb).not
      · refine bq_ex (Q := fun v a => ∃ x ∈ bx V d, Gd' (fun i => v i.castSucc) a x) (.cst S.mA) (bq_ex (Q := fun v x => Gd' (fun i => v i.castSucc.castSucc) (v (Fin.last (k+1))) x) (.cst mL) ?_)
        exact gd (F := fun i v => v i.castSucc.castSucc.castSucc) (fun i => .vr _) vb vb
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro (⟨a, -, h1, h2⟩ | ⟨h1, h2⟩)
        · have h1 : Gd s a y := h1
          rcases hg s with ⟨a', h3, h4⟩ | ⟨h3, -⟩
          · by_cases c : a = a'
            · rw [← c] at h3; exact uq h1 h3
            · rcases lx_total (S.hA _ h1.1) (S.hA _ h3.1) c with q | q
              · exact absurd q (h4 _ _ h1)
              · exact absurd q (h2 a' h3.1 _ h3.2.1 h3)
          · exact absurd ⟨_, _, h1⟩ h3
        · rcases hg s with ⟨a', h3, h4⟩ | ⟨h3, h4⟩
          · exact absurd ⟨a', h3.1, _, h3.2.1, h3⟩ h1
          · rw [h2, h4]
      · intro ey
        rcases hg s with ⟨a', h3, h4⟩ | ⟨h3, h4⟩
        · refine .inl ⟨a', h3.1, ?_, fun a _ x _ h => h4 _ _ h⟩
          rw [ey]; exact h3
        · exact .inr ⟨fun ⟨a, _, x, _, h⟩ => h3 ⟨_, _, h⟩, ey.trans h4⟩
  refine ⟨⟨fun s => g (s ∘ a), N, g, a, sg, rfl⟩, AE.mono h3 fun s ⟨a', ha', x, hx, th, r⟩ => ?_⟩
  have e' : (fun i => (F i).1 s) = fun i => f i (s ∘ a) := funext fun i => congrFun (e i) s
  change R (Fin.snoc (fun i => (F i).1 s) (g (s ∘ a)))
  rw [e'] at r ⊢
  rcases hg (s ∘ a) with ⟨_, h, -⟩ | ⟨h, -⟩
  · exact h.2.2.2
  · exact absurd ⟨a', x, ha', hx, th, r⟩ h

end Choice
end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
