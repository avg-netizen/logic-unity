import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumDef

/-!
# Functions of the structure with addition

`tv L`: the ordinal ω^δ₁ + … + ω^δₘ for a list of names δᵢ < ω^ω. These are exactly the ordinals below ω^(ω^ω)
(`tv_lt`, `exists_tv`). For each of them x ↦ x·c is a function of the structure (`mul_fn`), and so is the
difference (`sub_fn`). `plus_block`: a function of the structure is, at almost all (s, x), of the form x·c + g(s), with
c < ω^(ω^ω) and a function g of the structure.
-/

namespace LogicUnity.CrossRepo.MainMeasSum
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val val_dl exists_val)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-! ### Functions given by least elements -/

theorem least_fn {r : θ.IsRegular} {h : ℵ₀ < θ} (M : Decided r h) {n : ℕ} {R : Set (Fin (n+1) → Pt θ)}
    (hR : R ∈ M.rel (n+1)) {f : (Fin n → Pt θ) → Pt θ} (h1 : ∀ s, sn s (f s) ∈ R)
    (h2 : ∀ s x, sn s x ∈ R → f s ≤ x) : f ∈ M.fn n := by
  obtain ⟨L, hL, m⟩ : ∃ L ∈ M.rel (n+2), ∀ (t : Fin (n+1) → Pt θ) (y : Pt θ),
      sn t y ∈ L ↔ sn (t ∘ Fin.castSucc) y ∈ R ∧ y < t (Fin.last n) := by
    let σ : Fin (n+1) → Fin (n+2) := Fin.lastCases (Fin.last (n+1)) fun k => k.castSucc.castSucc
    refine ⟨_, M.inter (M.vars σ hR) (M.lt (Fin.last (n+1)) (Fin.last n).castSucc), fun t y => ?_⟩
    have e : sn t y ∘ σ = sn (t ∘ Fin.castSucc) y := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [sn, σ]
    rw [mem_inter_iff, mem_setOf_eq, e]
    simp [sn]
  have := M.inter hR (M.compl (M.ex hL))
  change {t : Fin (n+1) → Pt θ | t (Fin.last n) = f (t ∘ Fin.castSucc)} ∈ M.rel (n+1)
  convert this using 1
  ext t
  have w : sn (t ∘ Fin.castSucc) (t (Fin.last n)) = t := sn_comp t id
  simp only [mem_inter_iff, mem_compl_iff, mem_setOf_eq, m, not_exists, not_and, not_lt]
  constructor
  · intro e
    refine ⟨?_, fun y hy => by rw [e]; exact h2 _ y hy⟩
    have := h1 (t ∘ Fin.castSucc)
    rwa [← e, w] at this
  · rintro ⟨q, l⟩
    exact le_antisymm (l _ (h1 _)) (h2 _ _ (by rwa [w]))

/-- A sum of two functions of the structure. -/
theorem add_comp {n : ℕ} {f g : (Fin n → Pt θ) → Pt θ} (hf : f ∈ (plus r h).fn n) (hg : g ∈ (plus r h).fn n) :
    (fun s => add h (f s) (g s)) ∈ (plus r h).fn n := by
  have := (plus r h).comp (g := ![f, g]) (add_fn r h) (by intro k; fin_cases k; exacts [hf, hg])
  exact this

/-- The function 0. -/
theorem zero_fn (n : ℕ) : (fun _ => pt_zero h) ∈ (plus r h).fn n :=
  least_fn (sumDecided r h) ((sumDecided r h).univ_mem _) (fun _ => trivial)
    fun _ _ _ => Subtype.coe_le_coe.mp zero_le

theorem one_lt_ord (h : ℵ₀ < θ) : (1 : Ordinal.{u}) < θ.ord := by
  have : (ω : Ordinal.{u}) < θ.ord := by rw [← ord_aleph0]; exact ord_lt_ord.mpr h
  exact one_lt_omega0.trans this

/-- The function 1. -/
theorem one_fn (n : ℕ) : (fun _ => (⟨1, one_lt_ord h⟩ : Pt θ)) ∈ (plus r h).fn n := by
  refine least_fn (sumDecided r h) (R := {t | pt_zero h < t (Fin.last n)})
    ((plus r h).lt (zero_fn r h _) ((plus r h).coord _)) (fun s => ?_) fun s x hx => ?_
  · change pt_zero h < sn s _ (Fin.last n)
    rw [sn_last]
    exact Subtype.coe_lt_coe.mp (one_pos : (0 : Ordinal.{u}) < 1)
  · change pt_zero h < sn s _ (Fin.last n) at hx
    rw [sn_last] at hx
    exact Subtype.coe_le_coe.mp (Order.one_le_iff_pos.mpr (Subtype.coe_lt_coe.mpr hx))

/-- The difference. -/
noncomputable def sub (a b : Pt θ) : Pt θ := ⟨a - b, (Ordinal.sub_le_self _ _).trans_lt a.2⟩

theorem sub_fn {n : ℕ} {f g : (Fin n → Pt θ) → Pt θ} (hf : f ∈ (plus r h).fn n) (hg : g ∈ (plus r h).fn n) :
    (fun s => sub (f s) (g s)) ∈ (plus r h).fn n := by
  have c {f : (Fin n → Pt θ) → Pt θ} (hf : f ∈ (plus r h).fn n) :
      (fun t : Fin (n+1) → Pt θ => f (t ∘ Fin.castSucc)) ∈ (plus r h).fn (n+1) :=
    (sumDecided r h).fn_vars hf Fin.castSucc
  refine least_fn (sumDecided r h)
    (R := {t | add h (g (t ∘ Fin.castSucc)) (t (Fin.last n)) < f (t ∘ Fin.castSucc)}ᶜ)
    ((plus r h).compl ((plus r h).lt (add_comp r h (c hg) ((plus r h).coord _)) (c hf))) (fun s => ?_)
    fun s x hx => ?_
  · simp only [mem_compl_iff, mem_setOf_eq, sn_last, sn_init, not_lt]
    exact Subtype.coe_le_coe.mp (Ordinal.le_add_sub _ _)
  · simp only [mem_compl_iff, mem_setOf_eq, sn_last, sn_init, not_lt] at hx
    exact Subtype.coe_le_coe.mp (Ordinal.sub_le.mpr (Subtype.coe_le_coe.mpr hx))

/-! ### Multiplication by a constant on the right -/

theorem mul_lt (h : ℵ₀ < θ) {a c : Ordinal.{u}} (ha : a < θ.ord) (hc : c < θ.ord) : a * c < θ.ord :=
  isPrincipal_mul_ord h.le ha hc

/-- x·c. -/
def mulPt {c : Ordinal.{u}} (hc : c < θ.ord) (x : Pt θ) : Pt θ := ⟨x * c, mul_lt h x.2 hc⟩

/-- x ↦ x·c is a function of the structure. -/
def MulFn (c : Ordinal.{u}) : Prop := ∀ hc : c < θ.ord, (fun s : Fin 1 → Pt θ => mulPt h hc (s 0)) ∈ (plus r h).fn 1

theorem MulFn.comp {r : θ.IsRegular} {h : ℵ₀ < θ} {c : Ordinal.{u}} (H : MulFn r h c) (hc : c < θ.ord) {n : ℕ}
    {f : (Fin n → Pt θ) → Pt θ} (hf : f ∈ (plus r h).fn n) : (fun s => mulPt h hc (f s)) ∈ (plus r h).fn n :=
  (plus r h).comp (g := fun _ => f) (H hc) fun _ => hf

theorem mulFn_zero : MulFn r h 0 := fun hc => by
  have := zero_fn r h 1
  convert this using 2
  exact Subtype.ext (mul_zero _)

theorem MulFn.add {r : θ.IsRegular} {h : ℵ₀ < θ} {a b : Ordinal.{u}} (ha : MulFn r h a) (hb : MulFn r h b) :
    MulFn r h (a + b) := fun hc => by
  have la : a < θ.ord := lt_of_le_of_lt le_self_add hc
  have lb : b < θ.ord := lt_of_le_of_lt le_add_self hc
  have := add_comp r h (ha la) (hb lb)
  convert this using 2
  exact Subtype.ext (mul_add _ _ _)

theorem MulFn.mul {r : θ.IsRegular} {h : ℵ₀ < θ} {a b : Ordinal.{u}} (ha : MulFn r h a) (hb : MulFn r h b)
    (la : a < θ.ord) (lb : b < θ.ord) : MulFn r h (a * b) := fun hc => by
  have := hb.comp lb (ha la)
  convert this using 2
  exact Subtype.ext (mul_assoc _ _ _).symm

theorem mulFn_one : MulFn r h 1 := fun hc => by
  have := (plus r h).coord (0 : Fin 1)
  convert this using 2
  exact Subtype.ext (mul_one _)

theorem omega_lt (h : ℵ₀ < θ) : (ω : Ordinal.{u}) < θ.ord := by rw [← ord_aleph0]; exact ord_lt_ord.mpr h

/-- Multiplication by ω^(ω^j): for j = 0 the least w with y + w ≤ w, for j + 1 the least w above y that is closed under
the multiplication for j. -/
theorem mulFn_step : ∀ j : ℕ, MulFn r h ((ω : Ordinal.{u}) ^ W j)
  | 0 => fun hc => by
    have e : (ω : Ordinal.{u}) ^ W 0 = ω := by rw [W, pow_zero, opow_one]
    refine least_fn (sumDecided r h) (R := {t | t 1 < add h (t 0) (t 1)}ᶜ)
      ((plus r h).compl ((plus r h).lt ((plus r h).coord _)
        (add_comp r h ((plus r h).coord _) ((plus r h).coord _)))) (fun s => ?_) fun s x hx => ?_
    · change ¬ (mulPt h hc (s 0) < add h (s 0) (mulPt h hc (s 0)))
      refine not_lt.mpr (Subtype.coe_le_coe.mp ?_)
      change (s 0 : Ordinal.{u}) + s 0 * ω ^ W 0 ≤ s 0 * ω ^ W 0
      rw [e]
      exact add_le_right_iff_mul_omega0_le.mpr le_rfl
    · have hx : ¬ (x < add h (s 0) x) := hx
      have hx : ((add h (s 0) x : Pt θ) : Ordinal.{u}) ≤ x := Subtype.coe_le_coe.mpr (not_lt.mp hx)
      refine Subtype.coe_le_coe.mp ?_
      change (s 0 : Ordinal.{u}) * ω ^ W 0 ≤ x
      rw [e]
      exact add_le_right_iff_mul_omega0_le.mp hx
  | j+1 => fun hc => by
    have ih := mulFn_step j
    have Wl : W.{u} j < W (j+1) := MainMeasCalc.W_strict (Nat.lt_succ_self j)
    have hj : (ω : Ordinal.{u}) ^ W j < θ.ord := (opow_le_opow_right omega0_pos Wl.le).trans_lt hc
    have clos : {t : Fin 2 → Pt θ | ∃ u, sn t u ∈ {t : Fin 3 → Pt θ | t 2 < t 1} ∩
        {t : Fin 3 → Pt θ | mulPt h hj (t 2) < t 1}ᶜ}ᶜ ∈ (sumDecided r h).rel 2 :=
      (sumDecided r h).compl ((sumDecided r h).ex ((plus r h).inter ((plus r h).lt ((plus r h).coord 2)
        ((plus r h).coord 1)) ((plus r h).compl ((plus r h).lt (ih.comp hj ((plus r h).coord 2)) ((plus r h).coord 1)))))
    have pos : {t : Fin 2 → Pt θ | pt_zero h < t 0} ∩ {t : Fin 2 → Pt θ | t 0 < t 1}ᶜ ∈ (sumDecided r h).rel 2 :=
      (plus r h).inter ((plus r h).lt (zero_fn r h _) ((plus r h).coord 0))
        ((plus r h).compl ((plus r h).lt ((plus r h).coord 0) ((plus r h).coord 1)))
    have mem (s : Fin 1 → Pt θ) (w : Pt θ) : sn s w ∈ ({t : Fin 2 → Pt θ | ∃ u, sn t u ∈ {t : Fin 3 → Pt θ | t 2 < t 1} ∩
        {t : Fin 3 → Pt θ | mulPt h hj (t 2) < t 1}ᶜ}ᶜ ∩ ({t : Fin 2 → Pt θ | pt_zero h < t 0} ∩
          {t : Fin 2 → Pt θ | t 0 < t 1}ᶜ)ᶜ : Set (Fin 2 → Pt θ)) ↔
        (∀ u < w, (u : Ordinal.{u}) * ω ^ W j < w) ∧ ((s 0 : Ordinal.{u}) ≠ 0 → s 0 < w) := by
      have e1 (u : Pt θ) : sn (sn s w) u ∈ ({t : Fin 3 → Pt θ | t 2 < t 1} ∩
          {t : Fin 3 → Pt θ | mulPt h hj (t 2) < t 1}ᶜ : Set (Fin 3 → Pt θ)) ↔
          u < w ∧ ¬ (u : Ordinal.{u}) * ω ^ W j < w := Iff.rfl
      have e2 : sn s w ∈ ({t : Fin 2 → Pt θ | pt_zero h < t 0} ∩ {t : Fin 2 → Pt θ | t 0 < t 1}ᶜ : Set (Fin 2 → Pt θ)) ↔
          pt_zero h < s 0 ∧ ¬ s 0 < w := Iff.rfl
      rw [mem_inter_iff, mem_compl_iff, mem_compl_iff, e2, mem_setOf_eq]
      simp only [e1, not_exists, not_and, not_not]
      refine and_congr_right fun _ => ?_
      have : pt_zero h < s 0 ↔ (s 0 : Ordinal.{u}) ≠ 0 := pos_iff_ne_zero (a := (s 0 : Ordinal.{u}))
      rw [this]
    have ex : (ω : Ordinal.{u}) ^ W (j+1) = ω ^ (W j * ω) := by rw [W, W, pow_succ]
    refine least_fn (sumDecided r h) ((plus r h).inter clos ((plus r h).compl pos)) (fun s => ?_) fun s x hx => ?_
    · rw [mem]
      by_cases z : (s 0 : Ordinal.{u}) = 0
      · have e : ((mulPt h hc (s 0) : Pt θ) : Ordinal.{u}) = 0 := by
          change (s 0 : Ordinal.{u}) * _ = 0
          rw [z, zero_mul]
        exact ⟨fun u hu => absurd (e ▸ (Subtype.coe_lt_coe.mpr hu)) not_lt_zero, fun c => absurd z c⟩
      · have p := pos_iff_ne_zero.mpr z
        refine ⟨fun u hu => ?_, fun _ => Subtype.coe_lt_coe.mp ?_⟩
        · have hu : (u : Ordinal.{u}) < s 0 * ω ^ W (j+1) := hu
          change _ < (s 0 : Ordinal.{u}) * ω ^ W (j+1)
          rw [ex] at hu ⊢
          -- u lies below s·ω^(ω^j·n) for some n
          have lim : Order.IsSuccLimit ((ω : Ordinal.{u}) ^ (W j * ω)) := pw_limit
            (mul_ne_zero (W_ne j) omega0_ne_zero)
          obtain ⟨d, hd, l1⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit lim).mp hu
          obtain ⟨n, -, l2⟩ := lt_mul_omega hd 0
          have : (u : Ordinal.{u}) * ω ^ W j ≤ s 0 * ω ^ (W j * ((n + 1 : ℕ) : Ordinal.{u})) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, opow_add, ← mul_assoc]
            exact mul_le_mul_left (l1.le.trans (mul_le_mul_right l2.le _)) _
          refine this.trans_lt ((mul_lt_mul_iff_right₀ p).mpr ?_)
          exact (opow_lt_opow_iff_right one_lt_omega0).mpr
            ((mul_lt_mul_iff_right₀ (W_pos j)).mpr (natCast_lt_omega0 _))
        · change (s 0 : Ordinal.{u}) < s 0 * ω ^ W (j+1)
          conv_lhs => rw [← mul_one (s 0 : Ordinal.{u})]
          exact (mul_lt_mul_iff_right₀ p).mpr (one_lt_opow.mpr ⟨one_lt_omega0, W_ne _⟩)
    · rw [mem] at hx
      refine Subtype.coe_le_coe.mp ?_
      change (s 0 : Ordinal.{u}) * ω ^ W (j+1) ≤ x
      by_cases z : (s 0 : Ordinal.{u}) = 0
      · rw [z, zero_mul]; exact zero_le
      · have p := pos_iff_ne_zero.mpr z
        have key (n : ℕ) : (s 0 : Ordinal.{u}) * ω ^ (W j * n) < x := by
          induction n with
          | zero => simpa using hx.2 z
          | succ n ih =>
            have := hx.1 ⟨_, ih.trans x.2⟩ (Subtype.coe_lt_coe.mp ih)
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, opow_add, ← mul_assoc]
            exact this
        rw [ex]
        have lim : Order.IsSuccLimit ((ω : Ordinal.{u}) ^ (W j * ω)) := pw_limit
          (mul_ne_zero (W_ne j) omega0_ne_zero)
        refine (Ordinal.mul_le_iff_of_isSuccLimit lim).mpr fun d hd => ?_
        obtain ⟨n, -, l2⟩ := lt_mul_omega hd 0
        exact (mul_le_mul_right l2.le _).trans (key n).le

theorem val_lt_ord (h : ℵ₀ < θ) (l : List ℕ) : val.{u} l < θ.ord :=
  (val_dl l).trans (opow_lt h (omega_lt h))

theorem mulFn_pow (h : ℵ₀ < θ) : ∀ l : List ℕ, MulFn r h ((ω : Ordinal.{u}) ^ val l)
  | [] => by rw [val, opow_zero]; exact mulFn_one r h
  | k :: l => by
    have l1 : W.{u} k < θ.ord := W_lt h k
    rw [val, opow_add]
    exact (mulFn_step r h k).mul (mulFn_pow h l) (opow_lt h l1) (opow_lt h (val_lt_ord h l))

/-! ### Ordinals below ω^(ω^ω) -/

/-- ω^δ₁ + … + ω^δₘ. -/
noncomputable def tv : List (List ℕ) → Ordinal.{u}
  | [] => 0
  | l :: L => ω ^ val l + tv L

theorem tv_lt : ∀ L : List (List ℕ), tv.{u} L < ω ^ (ω : Ordinal.{u}) ^ (ω : Ordinal.{u})
  | [] => pw_pos _
  | l :: L => isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (val_dl l)) (tv_lt L)

theorem tv_append : ∀ L L' : List (List ℕ), tv.{u} (L ++ L') = tv L + tv L'
  | [], _ => (zero_add _).symm
  | l :: L, L' => by rw [List.cons_append, tv, tv, tv_append L L', add_assoc]

theorem exists_tv (c : Ordinal.{u}) : c < ω ^ (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) → ∃ L, tv L = c := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro hc
    by_cases z : c = 0
    · exact ⟨[], z.symm⟩
    have hd : log ω c < ω ^ (ω : Ordinal.{u}) := (lt_opow_iff_log_lt one_lt_omega0 z).mp hc
    obtain ⟨l, hl⟩ := exists_val _ hd
    have le := opow_log_le_self ω z
    have lt := Ordinal.mod_lt c (pw_pos (log ω c)).ne'
    obtain ⟨L, hL⟩ := ih _ (lt.trans_le le) ((lt.trans_le le).trans hc)
    have q : c / ω ^ log ω c < ω := (Ordinal.lt_mul_iff_div_lt (pw_pos _).ne').mp (by
      rw [← opow_succ]; exact lt_opow_succ_log_self one_lt_omega0 c)
    obtain ⟨n, hn⟩ := lt_omega0.mp q
    have rep (n : ℕ) : tv.{u} (List.replicate n l) = ω ^ log ω c * n := by
      induction n with
      | zero => simp [tv]
      | succ n ihn =>
        rw [List.replicate_succ, tv, ihn, hl, Nat.add_comm n 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    refine ⟨List.replicate n l ++ L, ?_⟩
    rw [tv_append, rep, hL, ← hn, Ordinal.div_add_mod]

theorem tv_lt_ord (h : ℵ₀ < θ) (L : List (List ℕ)) : tv.{u} L < θ.ord :=
  (tv_lt L).trans (opow_lt h (opow_lt h (omega_lt h)))

/-- **Multiplication by any ordinal below ω^(ω^ω) is a function of the structure.** -/
theorem mul_fn : ∀ L : List (List ℕ), MulFn r h (tv.{u} L)
  | [] => mulFn_zero r h
  | l :: L => (mulFn_pow r h l).add (mul_fn L)

/-! ### Functions at generic points -/

/-- At good points beyond s the coefficient of x in f(s, x) is alone with its type. -/
theorem coeff {n k : ℕ} {f : (Fin (n+1) → Pt θ) → Pt θ}
    (hf : ∀ t t' : Fin (n+2) → Pt θ, tp θ.ord k (vl t) = tp θ.ord k (vl t') →
      t (Fin.last _) = f (t ∘ Fin.castSucc) → t' (Fin.last _) = f (t' ∘ Fin.castSucc))
    {s : Fin n → Pt θ} {x : Pt θ} (g : Gd h k x) (l : ∀ i, s i < x) :
    ∀ c' < θ.ord, tp θ.ord k ![0, 1, (f (sn s x) : Ordinal.{u}) / x] = tp θ.ord k ![0, 1, c'] →
      c' = (f (sn s x) : Ordinal.{u}) / x := by
  intro q' hq' e
  set y := f (sn s x)
  have x0 : 0 < (x : Ordinal.{u}) := g.limit.bot_lt
  set q := (y : Ordinal.{u}) / x
  set b := (y : Ordinal.{u}) % x
  have hb : b < x := Ordinal.mod_lt _ x0.ne'
  have dy : (x : Ordinal.{u}) * q + b = y := Ordinal.div_add_mod _ _
  -- places s, x, y and a zero
  let B : Fin (n+3) → Ordinal.{u} := sn (sn (sn (vl s) 0) b) 0
  let σ : Fin (n+3) → Fin 3 := sn (sn (sn (fun _ => 0) 1) 2) 0
  have hB : ∀ i, B i < x := by
    intro i
    refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i) i
    · simp only [B, sn_last]; exact x0
    · simp only [B, sn_last, sn_cast]; exact hb
    · simp only [B, sn_last, sn_cast]; exact x0
    · simp only [B, sn_cast]; exact l i
  have z : B (Fin.last _) = 0 := sn_last _ _
  have T := prod_good g g (q := ![0, 1, q] ∘ σ) (q' := ![0, 1, q'] ∘ σ) hB hB
    ⟨Fin.last _, by simp [σ, sn]⟩ ⟨_, z⟩ ⟨_, z⟩ rfl (tp_vars σ e)
  have lt' : (x : Ordinal.{u}) * q' + b < θ.ord := isPrincipal_add_ord h.le (mul_lt h x.2 hq') (hb.trans x.2)
  have T := tp_vars Fin.castSucc T
  have F (c : Ordinal.{u}) (y : Pt θ) (hy : (x : Ordinal.{u}) * c + b = y) :
      (fun i => (x : Ordinal.{u}) * (![0, 1, c] ∘ σ) i + B i) ∘ Fin.castSucc = vl (sn (sn s x) y) := by
    rw [vl_sn, vl_sn]
    funext i
    refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
    · simp only [Function.comp, σ, B, sn_last, sn_cast]; exact hy
    · simp [Function.comp, σ, B, sn]
    · simp [Function.comp, σ, B, sn]
  rw [F q y dy, F q' ⟨_, lt'⟩ rfl] at T
  have := hf _ _ T (by rw [sn_last, sn_init])
  rw [sn_last, sn_init] at this
  have := congrArg Subtype.val this
  change (x : Ordinal.{u}) * q' + b = y at this
  rw [← dy] at this
  exact ((lex_eq hb hb).mp this).1

end LogicUnity.CrossRepo.MainMeasSum
