import LogicUnity.CrossRepo.RoadCrossRootFoothillChain

/-!
# The agreement laws are redundant

`Bare` has left distributivity and the laws on critical points of `FoothillChain.Laws`, and no
agreement relation. Two steps define one:

1. Identify `x` with `t * x` for all trivial `t`. This is a congruence (`Eqv.left`, `Eqv.right`).
2. Say that `x` and `y` agree below `γ` if `r * (r * … (r * x))` and `r * (r * … (r * y))` are
   identified, for some `r` with `γ ≤ crit r`.

This satisfies all laws (`Bare.toLaws`) if repeated application of `r` makes everything trivial
that has no smaller critical point (`Kills`), for instance if there are only finitely many
critical points. By cutting off at a bound, the theorems on chains follow without agreement laws
(`Bare.length_lt`, `Bare.trivial_or_unbounded`, `Bare.no_cycle`).
-/

namespace LogicUnity.FoothillBare

open FoothillChain

/-- Left distributivity and the laws on critical points. -/
structure Bare (A K : Type*) [LinearOrder K] [OrderTop K] where
  op : A → A → A
  act : A → K → K
  crit : A → K
  ld : ∀ a b c, op a (op b c) = op (op a b) (op a c)
  act_lt : ∀ a γ, γ < crit a → act a γ = γ
  lt_act : ∀ a γ, crit a ≤ γ → γ < ⊤ → γ < act a γ
  act_top : ∀ a, act a ⊤ = ⊤
  crit_op : ∀ a b, crit (op a b) = act a (crit b)

/-- If a maximum of a stretch of `c` with value in `S` never returns at the end of the stretch,
then a stretch with values in `S` is shorter than `2 ^ S.card`. -/
theorem ruler_length {K : Type*} [LinearOrder K] (c : ℕ → K) (S : Finset K)
    (hc : ∀ m n, m < n → c m ∈ S → (∀ j, m ≤ j → j < n → c j ≤ c m) → c n ≠ c m)
    (m l : ℕ) (h : ∀ j, j < l → c (m + j) ∈ S) : l < 2 ^ S.card := by
  classical
  induction hk : S.card generalizing S m l with
  | zero =>
    rw [Finset.card_eq_zero] at hk
    subst hk
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · subst h0; simp
    · exact absurd (h 0 h0) (by simp)
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set κ := S.max' hne
    have hκS : κ ∈ S := S.max'_mem hne
    have hcard : (S.erase κ).card = k := by rw [Finset.card_erase_of_mem hκS]; omega
    have hc' := fun m n h1 (h2 : c m ∈ S.erase κ) => hc m n h1 (Finset.mem_of_mem_erase h2)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hex : ∃ p, p < l ∧ c (m + p) = κ
    · obtain ⟨p, hp, hpκ⟩ := hex
      have hother : ∀ q, q < l → q ≠ p → c (m + q) ≠ κ := by
        have key : ∀ q r, q < r → r < l → c (m + q) = κ →
            c (m + r) ≠ κ := by
          intro q r hqr hr hq
          have := hc (m + q) (m + r) (by omega) (by rw [hq]; exact hκS)
            (by
              intro j hj hj'
              obtain ⟨t, rfl⟩ : ∃ t, j = m + t := ⟨j - m, by omega⟩
              rw [hq]
              exact S.le_max' _ (h t (by omega)))
          rwa [hq] at this
        intro q hq hqp hqκ
        rcases lt_or_gt_of_ne hqp with hlt | hlt
        · exact key q p hlt hp hqκ hpκ
        · exact key p q hlt hq hpκ hqκ
      have h1 := ih (S.erase κ) hc' m p
        (fun j hj => Finset.mem_erase.mpr ⟨hother j (by omega) (by omega), h j (by omega)⟩) hcard
      have h2 := ih (S.erase κ) hc' (m + p + 1) (l - p - 1)
        (fun j hj => by
          have e : m + p + 1 + j = m + (p + 1 + j) := by omega
          rw [e]
          exact Finset.mem_erase.mpr ⟨hother _ (by omega) (by omega), h _ (by omega)⟩) hcard
      omega
    · push Not at hex
      have h1 := ih (S.erase κ) hc' m l
        (fun j hj => Finset.mem_erase.mpr ⟨hex j hj, h j hj⟩) hcard
      omega

namespace Bare

variable {A K : Type*} [LinearOrder K] [OrderTop K] (L : Bare A K)

theorem le_act (a : A) (γ : K) : γ ≤ L.act a γ := by
  rcases lt_or_ge γ (L.crit a) with h | h
  · rw [L.act_lt a γ h]
  · rcases eq_or_lt_of_le (le_top : γ ≤ ⊤) with ht | ht
    · rw [ht, L.act_top]
    · exact (L.lt_act a γ h ht).le

theorem triv_op (a : A) {t : A} (ht : L.crit t = ⊤) : L.crit (L.op a t) = ⊤ := by
  rw [L.crit_op, ht, L.act_top]

theorem crit_triv {t : A} (ht : L.crit t = ⊤) (x : A) : L.crit (L.op t x) = L.crit x := by
  rw [L.crit_op]
  rcases eq_or_lt_of_le (le_top : L.crit x ≤ ⊤) with h | h
  · rw [h, L.act_top]
  · exact L.act_lt _ _ (ht ▸ h)

/-- Repeated application of `r`. -/
def it (r : A) (n : ℕ) (x : A) : A := (L.op r)^[n] x

theorem it_succ (r : A) (n : ℕ) (x : A) : L.it r (n + 1) x = L.op r (L.it r n x) :=
  Function.iterate_succ_apply' _ _ _

theorem it_add (r : A) (m n : ℕ) (x : A) : L.it r (m + n) x = L.it r m (L.it r n x) :=
  Function.iterate_add_apply _ _ _ _

theorem it_op (r : A) (n : ℕ) (x y : A) :
    L.it r n (L.op x y) = L.op (L.it r n x) (L.it r n y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [it_succ, it_succ, it_succ, ih, L.ld]

theorem op_it (a r : A) (n : ℕ) (x : A) : L.op a (L.it r n x) = L.it (L.op a r) n (L.op a x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [it_succ, it_succ, L.ld, ih]

theorem it_it (r s : A) (k m : ℕ) (y : A) :
    L.it r k (L.it s m y) = L.it (L.it r k s) m (L.it r k y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [it_succ, ih, op_it, ← it_succ, ← it_succ]

theorem crit_it_of_lt {r x : A} (h : L.crit x < L.crit r) (n : ℕ) :
    L.crit (L.it r n x) = L.crit x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [it_succ, L.crit_op, ih, L.act_lt _ _ h]

theorem le_crit_it (r x : A) (n : ℕ) : L.crit x ≤ L.crit (L.it r n x) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [it_succ, L.crit_op]; exact ih.trans (L.le_act _ _)

/-- Repeated application of `r` makes everything trivial that has no smaller critical point. -/
def Kills : Prop := ∀ r x, L.crit r ≤ L.crit x → ∃ n, L.crit (L.it r n x) = ⊤

theorem kills_of_finite (hf : (Set.range L.crit).Finite) : L.Kills := by
  intro r x h
  by_contra hc
  push Not at hc
  have hm : StrictMono fun n => L.crit (L.it r n x) := strictMono_nat_of_lt_succ fun n => by
    rw [it_succ, L.crit_op]
    exact L.lt_act _ _ (h.trans (L.le_crit_it r x n)) (lt_of_le_of_ne le_top (hc n))
  exact (Set.infinite_range_of_injective hm.injective)
    (hf.subset (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩))

/-- The action is monotone on critical points. -/
theorem act_mono_crit (hk : L.Kills) (a : A) {x y : A} (h : L.crit x ≤ L.crit y) :
    L.act a (L.crit x) ≤ L.act a (L.crit y) := by
  by_contra hc
  rw [not_le, ← L.crit_op, ← L.crit_op] at hc
  obtain ⟨n, hn⟩ := hk _ _ h
  have h1 := L.crit_it_of_lt hc n
  rw [← L.op_it, L.triv_op a hn] at h1
  rw [← h1] at hc
  exact absurd hc (not_lt.mpr le_top)

/-- The equivalence generated by `x ~ t * x`, `t` trivial. -/
def Eqv : A → A → Prop := Relation.EqvGen fun x y => ∃ t, L.crit t = ⊤ ∧ y = L.op t x

theorem Eqv.crit_eq {x y : A} (h : L.Eqv x y) : L.crit x = L.crit y := by
  induction h with
  | rel x y h => obtain ⟨t, ht, rfl⟩ := h; exact (L.crit_triv ht x).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h1 h2 => exact h1.trans h2

theorem Eqv.left (a : A) {x y : A} (h : L.Eqv x y) : L.Eqv (L.op a x) (L.op a y) := by
  induction h with
  | rel x y h =>
    obtain ⟨t, ht, rfl⟩ := h
    exact .rel _ _ ⟨L.op a t, L.triv_op a ht, L.ld _ _ _⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ h1 h2 => exact .trans _ _ _ h1 h2

theorem Eqv.right (b : A) {x y : A} (h : L.Eqv x y) : L.Eqv (L.op x b) (L.op y b) := by
  induction h with
  | rel x y h =>
    obtain ⟨t, ht, rfl⟩ := h
    have h1 : L.Eqv (L.op x b) (L.op (L.op t x) (L.op t b)) :=
      .rel _ _ ⟨t, ht, (L.ld _ _ _).symm⟩
    have h2 : L.Eqv (L.op (L.op t x) b) (L.op (L.op t x) (L.op t b)) :=
      .rel _ _ ⟨L.op (L.op t x) t, L.triv_op _ ht, L.ld _ _ _⟩
    exact .trans _ _ _ h1 (.symm _ _ h2)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ h1 h2 => exact .trans _ _ _ h1 h2

theorem Eqv.it (r : A) (n : ℕ) {x y : A} (h : L.Eqv x y) : L.Eqv (L.it r n x) (L.it r n y) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [it_succ, it_succ]; exact Eqv.left L r ih

theorem eqv_it_triv {t : A} (ht : L.crit t = ⊤) (n : ℕ) (x : A) : L.Eqv x (L.it t n x) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => rw [it_succ]; exact .trans _ _ _ ih (.rel _ _ ⟨t, ht, rfl⟩)

/-- Agreement as seen by `r`. -/
def Via (r x y : A) : Prop := ∃ n, L.Eqv (L.it r n x) (L.it r n y)

theorem Via.trans {r x y z : A} (h1 : L.Via r x y) (h2 : L.Via r y z) : L.Via r x z := by
  obtain ⟨m, h1⟩ := h1
  obtain ⟨n, h2⟩ := h2
  refine ⟨m + n, .trans _ (L.it r (m + n) y) _ ?_ ?_⟩
  · rw [Nat.add_comm, it_add, it_add]; exact Eqv.it L r n h1
  · rw [it_add, it_add]; exact Eqv.it L r m h2

theorem Via.lower (hk : L.Kills) {r s x y : A} (hrs : L.crit r ≤ L.crit s) (h : L.Via s x y) :
    L.Via r x y := by
  obtain ⟨m, h⟩ := h
  obtain ⟨k, hk'⟩ := hk _ _ hrs
  refine ⟨k, ?_⟩
  have := Eqv.it L r k h
  rw [L.it_it r s k m x, L.it_it r s k m y] at this
  exact .trans _ _ _ (L.eqv_it_triv hk' m _) (.trans _ _ _ this (.symm _ _ (L.eqv_it_triv hk' m _)))

/-- The critical points, with `⊤`. -/
abbrev Val : Type _ := {γ : K // γ = ⊤ ∨ ∃ x, L.crit x = γ}

instance : OrderTop L.Val where
  top := ⟨⊤, Or.inl rfl⟩
  le_top γ := (le_top : γ.1 ≤ ⊤)

theorem Val.exists (hk : L.Kills) [Nonempty A] (γ : L.Val) : ∃ x, L.crit x = γ.1 := by
  rcases γ with ⟨γ, rfl | h⟩
  · obtain ⟨x⟩ := ‹Nonempty A›
    obtain ⟨n, hn⟩ := hk x x le_rfl
    exact ⟨_, hn⟩
  · exact h

/-- All laws of `FoothillChain.Laws` hold. -/
def toLaws (hk : L.Kills) [Nonempty A] : Laws A L.Val where
  op := L.op
  act a γ := ⟨L.act a γ.1, by
    rcases γ with ⟨γ, rfl | ⟨x, rfl⟩⟩
    · exact Or.inl (L.act_top a)
    · exact Or.inr ⟨L.op a x, L.crit_op a x⟩⟩
  crit a := ⟨L.crit a, Or.inr ⟨a, rfl⟩⟩
  agree γ x y := ∃ r, γ.1 ≤ L.crit r ∧ L.Via r x y
  lt_act a γ h ht := L.lt_act a γ.1 h ht
  act_top a := Subtype.ext (L.act_top a)
  crit_op a b := Subtype.ext (L.crit_op a b)
  refl γ a := by
    obtain ⟨r, hr⟩ := Val.exists L hk γ
    exact ⟨r, hr.ge, 0, .refl _⟩
  symm γ a b h := by
    obtain ⟨r, hr, n, h⟩ := h
    exact ⟨r, hr, n, .symm _ _ h⟩
  trans γ a b c h h' := by
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨s, hs', h'⟩ := h'
    rcases le_total (L.crit r) (L.crit s) with hrs | hrs
    · exact ⟨r, hr, Via.trans L h (Via.lower L hk hrs h')⟩
    · exact ⟨s, hs', Via.trans L (Via.lower L hk hrs h) h'⟩
  mono γ δ a b h h' := by
    obtain ⟨r, hr, h'⟩ := h'
    exact ⟨r, le_trans h hr, h'⟩
  op_left γ a a' b h := by
    obtain ⟨r, hr, n, h⟩ := h
    refine ⟨r, hr, n, ?_⟩
    rw [it_op, it_op]
    exact Eqv.right L _ h
  op_right γ a b b' h := by
    obtain ⟨r, hr, n, h⟩ := h
    refine ⟨L.op a r, ?_, n, ?_⟩
    · obtain ⟨x, hx⟩ := Val.exists L hk γ
      change L.act a γ.1 ≤ _
      rw [L.crit_op, ← hx]
      exact L.act_mono_crit hk a (hx.le.trans hr)
    · rw [← op_it, ← op_it]
      exact Eqv.left L a h
  coherent γ a b h := by
    obtain ⟨n, hn⟩ := hk a a le_rfl
    refine ⟨a, h, n, ?_⟩
    rw [it_op]
    exact .symm _ _ (.rel _ _ ⟨_, hn, rfl⟩)
  agree_crit γ a b h hlt := by
    obtain ⟨r, hr, n, h⟩ := h
    have ha : L.crit a < L.crit r := lt_of_lt_of_le hlt hr
    have h1 := Eqv.crit_eq L h
    rw [L.crit_it_of_lt ha] at h1
    refine Subtype.ext ?_
    change L.crit b = L.crit a
    rcases lt_or_ge (L.crit b) (L.crit r) with hb | hb
    · rw [h1, L.crit_it_of_lt hb]
    · exact absurd (hb.trans (L.le_crit_it r b n)) (not_le.mpr (h1 ▸ ha))
  ld := L.ld

open Classical in
/-- Cut off at `γ`: critical points at `γ` or beyond count as `⊤`. -/
noncomputable def cut (γ : K) : Bare A K where
  op := L.op
  act a δ := if δ < γ then (if L.act a δ < γ then L.act a δ else ⊤)
    else if δ < (if L.crit a < γ then L.crit a else ⊤) then δ else ⊤
  crit a := if L.crit a < γ then L.crit a else ⊤
  ld := L.ld
  act_lt a δ h := by
    by_cases hd : δ < γ
    · have ha : δ < L.crit a := by
        split_ifs at h with h1
        · exact h
        · exact hd.trans_le (not_lt.mp h1)
      rw [if_pos hd, L.act_lt a δ ha, if_pos hd]
    · rw [if_neg hd, if_pos h]
  lt_act a δ h ht := by
    by_cases hd : δ < γ
    · have ha : L.crit a ≤ δ := by
        split_ifs at h with h1
        · exact h
        · exact absurd (h.trans_lt ht) (lt_irrefl _)
      rw [if_pos hd]
      split_ifs
      · exact L.lt_act a δ ha ht
      · exact ht
    · rw [if_neg hd, if_neg (not_lt.mpr h)]; exact ht
  act_top a := by
    rw [L.act_top]
    split_ifs <;> rfl
  crit_op a b := by
    rw [L.crit_op]
    by_cases hb : L.crit b < γ
    · simp only [if_pos hb]
    · rw [if_neg (fun h => hb ((L.le_act a _).trans_lt h))]
      simp only [if_neg hb, L.act_top]
      split_ifs <;> rfl

theorem cut_kills {γ : K} (hf : {δ | δ < γ ∧ ∃ x, L.crit x = δ}.Finite) : (L.cut γ).Kills := by
  classical
  refine kills_of_finite _ ((hf.insert ⊤).subset ?_)
  rintro _ ⟨x, rfl⟩
  change (if L.crit x < γ then L.crit x else ⊤) ∈ _
  split_ifs with h
  · exact Or.inr ⟨h, x, rfl⟩
  · exact Or.inl rfl

/-- **No agreement law is needed.** If there are only finitely many critical points below `γ ≤ ⊤`,
then a chain with `l` members in a row whose critical points lie in a finite set `S` of points
below `γ` has `l < 2 ^ S.card`. -/
theorem length_lt {γ : K} (hf : {δ | δ < γ ∧ ∃ x, L.crit x = δ}.Finite) (a b : ℕ → A)
    (hab : ∀ n, a (n + 1) = L.op (a n) (b n)) (S : Finset K) (hS : ∀ δ ∈ S, δ < γ) (m l : ℕ)
    (h : ∀ j, j < l → L.crit (a (m + j)) ∈ S) : l < 2 ^ S.card := by
  classical
  haveI : Nonempty A := ⟨a 0⟩
  have hk := L.cut_kills hf
  have hcut : ∀ x, L.crit x < γ → (L.cut γ).crit x = L.crit x := fun x hx => if_pos hx
  have hcut' : ∀ x, ¬ L.crit x < γ → (L.cut γ).crit x = ⊤ := fun x hx => if_neg hx
  refine ruler_length (fun n => (L.cut γ).crit (a n)) S (fun i n hin hi hle heq => ?_) m l
    fun j hj => ?_
  · have hlt : (L.cut γ).crit (a i) < ⊤ := (hS _ hi).trans_le le_top
    exact ((L.cut γ).toLaws hk).crit_ne_of_le a b hab hin hlt hle (Subtype.ext heq)
  · rw [hcut _ (hS _ (h j hj))]
    exact h j hj

/-- Finitely many critical points below each bound: a chain becomes trivial or is unbounded. -/
theorem trivial_or_unbounded (a b : ℕ → A) (hab : ∀ n, a (n + 1) = L.op (a n) (b n))
    (hfin : ∀ γ : K, γ < ⊤ → {δ | δ < γ ∧ ∃ x, L.crit x = δ}.Finite) :
    (∃ n, L.crit (a n) = ⊤) ∨ ∀ γ, γ < ⊤ → ∃ n, γ ≤ L.crit (a n) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨-, γ, hγ, hb⟩ := hcon
  have := L.length_lt (hfin γ hγ) a b hab (hfin γ hγ).toFinset
    (fun δ hδ => ((hfin γ hγ).mem_toFinset.1 hδ).1) 0 (2 ^ (hfin γ hγ).toFinset.card)
    fun j _ => (hfin γ hγ).mem_toFinset.2 ⟨hb _, _, rfl⟩
  exact lt_irrefl _ this

/-- With finitely many critical points every infinite chain, a periodic one included, has a
trivial member. -/
theorem no_cycle (hf : (Set.range L.crit).Finite) (a b : ℕ → A)
    (hab : ∀ n, a (n + 1) = L.op (a n) (b n)) : ∃ n, L.crit (a n) = ⊤ := by
  by_contra h
  push Not at h
  have hf' : {δ | δ < ⊤ ∧ ∃ x, L.crit x = δ}.Finite :=
    hf.subset (by rintro _ ⟨-, x, rfl⟩; exact ⟨x, rfl⟩)
  have := L.length_lt hf' a b hab hf'.toFinset (fun δ hδ => (hf'.mem_toFinset.1 hδ).1) 0
    (2 ^ hf'.toFinset.card)
    fun j _ => hf'.mem_toFinset.2 ⟨lt_of_le_of_ne le_top (h _), _, rfl⟩
  exact lt_irrefl _ this

end Bare

end LogicUnity.FoothillBare
