import LogicUnity.CrossRepo.RoadFoothillsHeight

/-!
# The first long chain reaches everything

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled
patterns, or on the systems E and I.

`Gens` describes a base with generators: every point `t` is built from finitely many generators `supp t`, and a map `φ` that keeps
the order of generators extends to the points built from them (`e φ`). Examples: the order alone, and `0, +` with the powers of `ω`.

`CopH` is what copying of sets with chains of at most `H` points gives for such a base, together with three laws.

* `least`: a least covering is exact, also with the bound on the chains.
* `claim`: if `z` begins a chain with `j + 1` points, then every finite picture whose chains have at most `j` points is covered below `z`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsHeads
open RoadFoothillBase.Jump RoadFoothillsMinimal RoadFoothillsHeight

variable {M : Type*} [LinearOrder M]

/-- `φ` maps the generators in `S` to generators and keeps their order. -/
def Mv (G : M → Prop) (S : Finset M) (φ : M → M) : Prop := (∀ q ∈ S, G (φ q)) ∧ ∀ p ∈ S, ∀ q ∈ S, p < q → φ p < φ q

theorem Mv.sub {G : M → Prop} {S S' : Finset M} {φ : M → M} (h : Mv G S φ) (hs : S' ⊆ S) : Mv G S' φ :=
  ⟨fun q hq => h.1 q (hs hq), fun p hp q hq => h.2 p (hs hp) q (hs hq)⟩

structure Gens (P : M → M → M → Prop) (G : M → Prop) (supp : M → Finset M) (sub : M → M) (e : (M → M) → M → M) : Prop where
  gen : ∀ t, ∀ g ∈ supp t, G g ∧ g ≤ t
  self : ∀ g, G g → supp g = {g}
  at_gen : ∀ φ g, G g → e φ g = φ g
  cong : ∀ φ ψ t, (∀ g ∈ supp t, φ g = ψ g) → e φ t = e ψ t
  fix : ∀ t, e id t = t
  mono : ∀ S φ, Mv G S φ → ∀ s t, supp s ⊆ S → supp t ⊆ S → s < t → e φ s < e φ t
  le : ∀ φ ψ t, (∀ g ∈ supp t, φ g ≤ ψ g) → e φ t ≤ e ψ t
  top : ∀ φ t g, G g → (∀ q ∈ supp t, G (φ q) ∧ φ q < g) → e φ t < g
  back : ∀ φ t, Mv G (supp t) φ → G (e φ t) → G t
  base : ∀ S φ, Mv G S φ → ∀ a b c, supp a ⊆ S → supp b ⊆ S → supp c ⊆ S → (P a b c ↔ P (e φ a) (e φ b) (e φ c))
  sub_le : ∀ t, sub t ≤ t
  sub_supp : ∀ t, supp (sub t) ⊆ supp t

/-- A finite set `T` of points over the generators `S`. -/
structure Pic (G : M → Prop) (supp : M → Finset M) (sub : M → M) (S T : Finset M) : Prop where
  gen : ∀ q ∈ S, G q
  mem : S ⊆ T
  supp : ∀ t ∈ T, supp t ⊆ S
  sub : ∀ t ∈ T, ¬ G t → sub t ∈ T

structure CopH (H : ℕ) (G : M → Prop) (supp : M → Finset M) (sub : M → M) (e : (M → M) → M → M) (R : M → M → Prop) : Prop where
  refl : ∀ x, R x x
  le : ∀ x y, R x y → x ≤ y
  trans : ∀ x y z, R x y → R y z → R x z
  mid : ∀ x y z, R x z → x ≤ y → y ≤ z → R x y
  gen : ∀ x y, R x y → x < y → G x
  copy : ∀ α β, R α β → ∀ S T φ, Pic G supp sub S T → Mv G S φ → (∀ t ∈ T, e φ t < β) →
    ¬ Long H R α (fun t : T => e φ t) → ∃ χ, Mv G S χ ∧ (∀ q ∈ S, χ q < α) ∧ (∀ q ∈ S, φ q < α → χ q = φ q) ∧
      ∀ p ∈ S, ∀ t ∈ T, R (φ p) (e φ t) → R (χ p) (e χ t)

/-- The demands `Q` of a picture. -/
structure Dem (S T : Finset M) (Q : M → M → Prop) (rk : M → ℕ) : Prop where
  mid : ∀ p ∈ S, ∀ t ∈ T, ∀ t' ∈ T, p ≤ t → t ≤ t' → Q p t' → Q p t
  trans : ∀ p ∈ S, ∀ q ∈ S, ∀ t ∈ T, p < q → q < t → Q p q → Q q t → Q p t
  rk : ∀ p ∈ S, ∀ t ∈ T, p < t → Q p t → rk t < rk p

/-- `ψ` is a covering below `b` that agrees with `φ` on the generators in `L`; demands are counted from points outside `L`. -/
structure Cov (G : M → Prop) (e : (M → M) → M → M) (R Q : M → M → Prop) (S T : Finset M) (L : M → Prop) (φ : M → M) (b : M) (ψ : M → M) :
    Prop where
  mv : Mv G S ψ
  lt : ∀ q ∈ S, ψ q < b
  fix : ∀ q ∈ S, L q → ψ q = φ q
  dem : ∀ p ∈ S, ¬ L p → ∀ t ∈ T, p < t → Q p t → R (ψ p) (e ψ t)

variable {P : M → M → M → Prop} {G : M → Prop} {supp : M → Finset M} {sub : M → M} {e : (M → M) → M → M} {R : M → M → Prop} {H : ℕ}

theorem Mv.le {S : Finset M} {φ : M → M} (h : Mv G S φ) {p q : M} (hp : p ∈ S) (hq : q ∈ S) (l : p ≤ q) : φ p ≤ φ q := by
  rcases l.eq_or_lt with rfl | l
  exacts [le_rfl, (h.2 _ hp _ hq l).le]

theorem Gens.lt_iff (g : Gens P G supp sub e) {S : Finset M} {φ : M → M} (h : Mv G S φ) {s t : M} (hs : supp s ⊆ S) (ht : supp t ⊆ S) :
    s < t ↔ e φ s < e φ t := by
  refine ⟨g.mono S φ h s t hs ht, fun l => not_le.1 fun l' => ?_⟩
  rcases l'.eq_or_lt with rfl | l'
  exacts [lt_irrefl _ l, lt_asymm l (g.mono S φ h t s ht hs l')]

/-- In an exact picture ranks fall along chains. -/
theorem rank_chain {n : ℕ} (rk : ℕ → ℕ) (h : ∀ i < n, rk (i + 1) < rk i) : n ≤ rk 0 := by
  have : ∀ i ≤ n, rk i + i ≤ rk 0 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro hi; have := ih (by omega); have := h i (by omega); omega
  have := this n le_rfl; omega

/-- **A least covering is exact**, if the piece before the first surplus relation can be copied. -/
theorem least_aux [WellFoundedLT M] (g : Gens P G supp sub e) (hmid : ∀ x y z, R x z → x ≤ y → y ≤ z → R x y) {S T : Finset M}
    (hp : Pic G supp sub S T) {Q : M → M → Prop} (dmid : ∀ p ∈ S, ∀ t ∈ T, ∀ t' ∈ T, p ≤ t → t ≤ t' → Q p t' → Q p t)
    (dtr : ∀ p ∈ S, ∀ q ∈ S, ∀ t ∈ T, p < q → q < t → Q p q → Q q t → Q p t)
    {L : M → Prop} (hL : ∀ p ∈ S, ∀ q ∈ S, L p → ¬ L q → p < q)
    (hcopy : ∀ ψ, Mv G S ψ → ∀ p ∈ S, ¬ L p → ∀ t ∈ T, p < t → R (ψ p) (e ψ t) →
      (∀ s ∈ T, s < t → ∀ q ∈ S, ¬ L q → q < s → R (ψ q) (e ψ s) → Q q s) → Pic G supp sub (S.filter (· < t)) (T.filter (· < t)) →
      ∃ χ, Mv G (S.filter (· < t)) χ ∧ (∀ q ∈ S.filter (· < t), χ q < ψ p) ∧ (∀ q ∈ S.filter (· < t), ψ q < ψ p → χ q = ψ q) ∧
        ∀ q ∈ S.filter (· < t), ∀ s ∈ T.filter (· < t), R (ψ q) (e ψ s) → R (χ q) (e χ s))
    {φ : M → M} {b : M} (hc : ∃ ψ, Cov G e R Q S T L φ b ψ) :
    ∃ ψ, Cov G e R Q S T L φ b ψ ∧ ∀ p ∈ S, ¬ L p → ∀ t ∈ T, p < t → R (ψ p) (e ψ t) → Q p t := by
  classical
  let r : (M → M) → (S → M) := fun ψ q => ψ q
  obtain ⟨ψ, c, hmin⟩ := (InvImage.wf r (wellFounded_lt (α := S → M))).has_min {ψ | Cov G e R Q S T L φ b ψ} hc
  refine ⟨ψ, c, ?_⟩
  by_contra hex
  push Not at hex
  obtain ⟨p₀, a1, a2, t₀, a3, a4, a5, a6⟩ := hex
  let Bad : M → Prop := fun t => ∃ p ∈ S, ¬ L p ∧ p < t ∧ R (ψ p) (e ψ t) ∧ ¬ Q p t
  obtain ⟨t, ht, hm⟩ := (T.filter Bad).exists_minimal ⟨t₀, Finset.mem_filter.2 ⟨a3, p₀, a1, a2, a4, a5, a6⟩⟩
  obtain ⟨tT, p, pS, pL, pt, pR, pQ⟩ := Finset.mem_filter.1 ht
  have good : ∀ s ∈ T, s < t → ∀ q ∈ S, ¬ L q → q < s → R (ψ q) (e ψ s) → Q q s := fun s hs hst q hq hqL hqs hR => by
    by_contra hQ
    exact absurd (hm (Finset.mem_filter.2 ⟨hs, q, hq, hqL, hqs, hR, hQ⟩) hst.le) (not_le.2 hst)
  have eS : ∀ q ∈ S, e ψ q = ψ q := fun q hq => g.at_gen _ _ (hp.gen q hq)
  let S' := S.filter (· < t)
  let T' := T.filter (· < t)
  have sS : S' ⊆ S := Finset.filter_subset _ _
  have pic : Pic G supp sub S' T' := by
    refine ⟨fun q hq => hp.gen q (sS hq), fun q hq => ?_, fun s hs q hq => ?_, fun s hs hG => ?_⟩
    · have := Finset.mem_filter.1 hq; exact Finset.mem_filter.2 ⟨hp.mem this.1, this.2⟩
    · have := Finset.mem_filter.1 hs
      exact Finset.mem_filter.2 ⟨hp.supp s this.1 hq, ((g.gen s q hq).2).trans_lt this.2⟩
    · have := Finset.mem_filter.1 hs
      exact Finset.mem_filter.2 ⟨hp.sub s this.1 hG, (g.sub_le s).trans_lt this.2⟩
  have ltT : ∀ s ∈ T, ∀ s' ∈ T, (s < s' ↔ e ψ s < e ψ s') := fun s hs s' hs' => g.lt_iff c.mv (hp.supp s hs) (hp.supp s' hs')
  obtain ⟨χ, χ1, χ2, χ3, χ4⟩ := hcopy ψ c.mv p pS pL t tT pt pR good pic
  have pS' : p ∈ S' := Finset.mem_filter.2 ⟨pS, pt⟩
  let ω : M → M := fun q => if q < t then χ q else ψ q
  have ωl : ∀ q ∈ S, q < p → ω q = ψ q := fun q hq l => by
    simp only [ω, l.trans pt, if_true]; exact χ3 q (Finset.mem_filter.2 ⟨hq, l.trans pt⟩) (c.mv.2 q hq p pS l)
  have ωm : ∀ q ∈ S, p ≤ q → q < t → ω q < ψ p := fun q hq _ l' => by
    simp only [ω, l', if_true]; exact χ2 q (Finset.mem_filter.2 ⟨hq, l'⟩)
  have ωh : ∀ q, t ≤ q → ω q = ψ q := fun q l => by simp only [ω, not_lt.2 l, if_false]
  have ωle : ∀ q ∈ S, ω q ≤ ψ q := fun q hq => by
    rcases lt_or_ge q p with l | l
    · exact (ωl q hq l).le
    rcases lt_or_ge q t with l' | l'
    · exact (ωm q hq l l').le.trans (c.mv.le pS hq l)
    · exact (ωh q l').le
  have mv : Mv G S ω := by
    refine ⟨fun q hq => ?_, fun q hq q' hq' l => ?_⟩
    · by_cases l : q < t
      · simp only [ω, l, if_true]; exact χ1.1 q (Finset.mem_filter.2 ⟨hq, l⟩)
      · simp only [ω, l, if_false]; exact c.mv.1 q hq
    · by_cases l' : q' < t
      · simp only [ω, l', l.trans l', if_true]
        exact χ1.2 q (Finset.mem_filter.2 ⟨hq, l.trans l'⟩) q' (Finset.mem_filter.2 ⟨hq', l'⟩) l
      · rw [ωh q' (not_lt.1 l')]; exact (ωle q hq).trans_lt (c.mv.2 q hq q' hq' l)
  have eω : ∀ s ∈ T, e ω s ≤ e ψ s := fun s hs => g.le _ _ _ fun q hq => ωle q (hp.supp s hs hq)
  have new : Cov G e R Q S T L φ b ω := by
    refine ⟨mv, fun q hq => (ωle q hq).trans_lt (c.lt q hq), fun q hq hl => ?_, fun q hq hl s hs l hQ => ?_⟩
    · rw [ωl q hq (hL q hq p pS hl pL), c.fix q hq hl]
    have old := c.dem q hq hl s hs l hQ
    have below : ω q < e ω s := by
      have := g.mono S ω mv q s (hp.supp q (hp.mem hq)) (hp.supp s hs) l; rwa [g.at_gen _ _ (hp.gen q hq)] at this
    rcases lt_or_ge s t with st | st
    · have q' : q ∈ S' := Finset.mem_filter.2 ⟨hq, l.trans st⟩
      have s' : s ∈ T' := Finset.mem_filter.2 ⟨hs, st⟩
      have := χ4 q q' s s' old
      rw [g.cong ω χ s fun u hu => by simp only [ω, ((g.gen s u hu).2).trans_lt st, if_true]]
      simpa only [ω, l.trans st, if_true] using this
    have same : ω q = ψ q → R (ω q) (e ω s) := fun e' => hmid _ _ _ (e' ▸ old) below.le (eω s hs)
    rcases le_or_gt t q with tq | tq
    · exact same (ωh q tq)
    rcases lt_or_ge q p with qp | qp
    · exact same (ωl q hq qp)
    exfalso
    have Qt := dmid q hq t tT s hs tq.le st hQ
    rcases qp.eq_or_lt with rfl | qp
    · exact pQ Qt
    refine pQ (dtr p pS q hq t tT qp tq (good q (hp.mem hq) tq p pS pL qp ?_) Qt)
    rw [eS q hq]
    refine hmid _ _ _ pR (c.mv.2 p pS q hq qp).le ?_
    have := (ltT q (hp.mem hq) t tT).1 tq; rw [eS q hq] at this; exact this.le
  refine hmin ω new ?_
  refine lt_of_le_of_ne (fun q => ωle q q.2) fun e' => ?_
  have := congrFun e' ⟨p, pS⟩
  exact absurd this (ωm p pS le_rfl pt).ne

/-- **A least covering is exact**, with the bound `H` on the chains. -/
theorem least [WellFoundedLT M] (g : Gens P G supp sub e) (h : CopH H G supp sub e R) {S T : Finset M} (hp : Pic G supp sub S T)
    {Q : M → M → Prop} {rk : M → ℕ} (d : Dem S T Q rk) {L : M → Prop} (hL : ∀ p ∈ S, ∀ q ∈ S, L p → ¬ L q → p < q)
    (hr : ∀ p ∈ S, ¬ L p → rk p < H) {φ : M → M} {b : M} (hc : ∃ ψ, Cov G e R Q S T L φ b ψ) :
    ∃ ψ, Cov G e R Q S T L φ b ψ ∧ ∀ p ∈ S, ¬ L p → ∀ t ∈ T, p < t → R (ψ p) (e ψ t) → Q p t := by
  classical
  refine least_aux g h.mid hp d.mid d.trans hL (fun ψ cmv p pS pL t tT pt pR good pic => ?_) hc
  have eS : ∀ q ∈ S, e ψ q = ψ q := fun q hq => g.at_gen _ _ (hp.gen q hq)
  let S' := S.filter (· < t)
  let T' := T.filter (· < t)
  have sS : S' ⊆ S := Finset.filter_subset _ _
  have ltT : ∀ s ∈ T, ∀ s' ∈ T, (s < s' ↔ e ψ s < e ψ s') := fun s hs s' hs' => g.lt_iff cmv (hp.supp s hs) (hp.supp s' hs')
  have short : ¬ Long H R (ψ p) (fun s : T' => e ψ s) := by
    rintro ⟨k, k1, k2⟩
    have kT : ∀ i, (k i : M) ∈ T ∧ (k i : M) < t := fun i => Finset.mem_filter.1 (k i).2
    have kp : ∀ i, p ≤ k i := fun i => not_lt.1 fun l => by
      have := (ltT _ (kT i).1 _ (hp.mem pS)).1 l; rw [eS p pS] at this; exact absurd (k1 i) (not_le.2 this)
    have kS : ∀ i j, i < j → (k i : M) ∈ S := fun i j hij => by
      have hG := g.back ψ (k i) (cmv.sub (hp.supp _ (kT i).1)) (h.gen _ _ (k2 i j hij).2 (k2 i j hij).1)
      have := hp.supp _ (kT i).1; rw [g.self _ hG] at this; exact this (by simp)
    have kL : ∀ i j, i < j → ¬ L (k i) := fun i j hij hl => by
      exact absurd (hL _ (kS i j hij) _ pS hl pL) (not_lt.2 (kp i))
    rcases H.eq_zero_or_pos with rfl | hH
    · exact absurd (hr p pS pL) (by simp)
    have key := rank_chain (n := H) (fun i => rk (k ⟨min i H, by omega⟩)) fun i hi => by
      have hij : (⟨min i H, by omega⟩ : Fin (H + 1)) < ⟨min (i + 1) H, by omega⟩ := by rw [Fin.mk_lt_mk]; omega
      have l := (ltT _ (kT _).1 _ (kT _).1).2 (k2 _ _ hij).1
      refine d.rk _ (kS _ _ hij) _ (kT _).1 l (good _ (kT _).1 (kT _).2 _ (kS _ _ hij) (kL _ _ hij) l ?_)
      have := (k2 _ _ hij).2; simp only [eS _ (kS _ _ hij)] at this; exact this
    have h01 : (⟨min 0 H, by omega⟩ : Fin (H + 1)) < ⟨H, by omega⟩ := by rw [Fin.mk_lt_mk]; omega
    exact absurd key (not_le.2 (hr _ (kS _ _ h01) (kL _ _ h01)))
  exact h.copy _ _ pR S' T' ψ pic (cmv.sub sS) (fun s hs => (ltT _ (Finset.mem_filter.1 hs).1 _ tT).1 (Finset.mem_filter.1 hs).2) short

/-- `z` begins a chain with `j + 1` points. -/
def Hd (R : M → M → Prop) : ℕ → M → Prop
  | 0, _ => True
  | j + 1, z => ∃ z₁, z < z₁ ∧ R z z₁ ∧ Hd R j z₁

/-- **The claim.** -/
theorem claim [WellFoundedLT M] (g : Gens P G supp sub e) (h : CopH H G supp sub e R) : ∀ j ≤ H, ∀ z, Hd R j z →
    ∀ (n : ℕ) (S T : Finset M) (Q : M → M → Prop) (rk : M → ℕ) (L : M → Prop) (φ : M → M), Pic G supp sub S T → Dem S T Q rk →
      (∀ p ∈ S, ∀ q ∈ S, L p → ¬ L q → p < q) → (∀ p ∈ S, L p → G (φ p) ∧ φ p < z) → (∀ p ∈ S, ∀ q ∈ S, L p → L q → p < q → φ p < φ q) →
      (∀ p ∈ S, ¬ L p → rk p < j) → {p ∈ (S : Set M) | ¬ L p}.ncard = n → ∃ ψ, Cov G e R Q S T L φ z ψ := by
  classical
  intro j
  induction j with
  | zero =>
    intro _ z _ n S T Q rk L φ hp d hL f1 f2 hr _
    have all : ∀ p ∈ S, L p := fun p hp => by_contra fun l => absurd (hr p hp l) (Nat.not_lt_zero _)
    exact ⟨φ, ⟨fun q hq => (f1 q hq (all q hq)).1, fun p hp q hq => f2 p hp q hq (all p hp) (all q hq)⟩,
      fun q hq => (f1 q hq (all q hq)).2, fun _ _ _ => rfl, fun p hp hl => absurd (all p hp) hl⟩
  | succ j ihj =>
    intro hj z hz n
    obtain ⟨z₁, z1, z2, z3⟩ := hz
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    intro S T Q rk L φ hp d hL f1 f2 hr hn
    by_cases hE : (S.filter fun p => ¬ L p).Nonempty
    swap
    · have all : ∀ p ∈ S, L p := fun p hp => by_contra fun l => hE ⟨p, Finset.mem_filter.2 ⟨hp, l⟩⟩
      exact ⟨φ, ⟨fun q hq => (f1 q hq (all q hq)).1, fun p hp q hq => f2 p hp q hq (all p hp) (all q hq)⟩,
        fun q hq => (f1 q hq (all q hq)).2, fun _ _ _ => rfl, fun p hp hl => absurd (all p hp) hl⟩
    let p := (S.filter fun p => ¬ L p).min' hE
    obtain ⟨pS, pL⟩ := Finset.mem_filter.1 ((S.filter fun p => ¬ L p).min'_mem hE)
    change p ∈ S at pS
    change ¬ L p at pL
    have pmin : ∀ q ∈ S, ¬ L q → p ≤ q := fun q hq hl => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hq, hl⟩)
    have Llt : ∀ q ∈ S, (L q ↔ q < p) := fun q hq => ⟨fun l => hL q hq p pS l pL, fun l => by_contra fun l' => absurd (pmin q hq l') (not_le.2 l)⟩
    let S₀ := S.filter fun q => q ≤ p ∨ Q p q
    let T₀ := if j = 0 then S₀ else T.filter fun t => supp t ⊆ S₀
    have sS : S₀ ⊆ S := Finset.filter_subset _ _
    have p0 : p ∈ S₀ := Finset.mem_filter.2 ⟨pS, .inl le_rfl⟩
    have ss : ∀ q ∈ S, q ∈ S₀ → supp q ⊆ S₀ := fun q hq h0 => by rw [g.self q (hp.gen q hq)]; simpa using h0
    have sT : T₀ ⊆ T := by
      intro t ht; simp only [T₀] at ht; split_ifs at ht
      exacts [hp.mem (sS ht), (Finset.mem_filter.1 ht).1]
    have T0 : ∀ t ∈ T₀, supp t ⊆ S₀ := fun t ht => by
      simp only [T₀] at ht; split_ifs at ht
      exacts [ss t (sS ht) ht, (Finset.mem_filter.1 ht).2]
    have pic : Pic G supp sub S₀ T₀ := by
      refine ⟨fun q hq => hp.gen q (sS hq), fun q hq => ?_, T0, fun t ht hG => ?_⟩
      · simp only [T₀]; split_ifs
        exacts [hq, Finset.mem_filter.2 ⟨hp.mem (sS hq), ss q (sS hq) hq⟩]
      · simp only [T₀] at ht ⊢; split_ifs at ht ⊢
        · exact absurd (hp.gen t (sS ht)) hG
        · have := Finset.mem_filter.1 ht
          exact Finset.mem_filter.2 ⟨hp.sub t this.1 hG, (g.sub_supp t).trans this.2⟩
    have dem : Dem S₀ T₀ Q rk := ⟨fun p hp t ht t' ht' => d.mid p (sS hp) t (sT ht) t' (sT ht'),
      fun p hp q hq t ht => d.trans p (sS hp) q (sS hq) t (sT ht), fun p hp t ht => d.rk p (sS hp) t (sT ht)⟩
    have Gz : G z := h.gen _ _ z2 z1
    let φ₁ : M → M := fun q => if q < p then φ q else z
    have f₁ : ∀ q ∈ S, q < p → φ₁ q = φ q := fun q _ l => by simp only [φ₁, l, if_true]
    have fp : φ₁ p = z := by simp [φ₁]
    have r0 : ∀ q ∈ S₀, ¬ q ≤ p → rk q < j := fun q hq l => by
      have := Finset.mem_filter.1 hq
      have := d.rk p pS q (hp.mem this.1) (not_le.1 l) (this.2.resolve_left l)
      have := hr p pS pL; omega
    obtain ⟨ψ, c, ex⟩ := least g h pic dem (L := (· ≤ p)) (fun a _ b _ l l' => lt_of_le_of_lt l (not_le.1 l')) (fun q hq l => (r0 q hq l).trans_le (by omega))
      (ihj (by omega) z₁ z3 _ S₀ T₀ Q rk (· ≤ p) φ₁ pic dem (fun a _ b _ l l' => lt_of_le_of_lt l (not_le.1 l'))
        (fun q hq l => by
          rcases l.eq_or_lt with e' | l
          · rw [e', fp]; exact ⟨Gz, z1⟩
          · rw [f₁ q (sS hq) l]; have := f1 q (sS hq) ((Llt q (sS hq)).2 l); exact ⟨this.1, this.2.trans z1⟩)
        (fun a ha b hb l l' l'' => by
          rw [f₁ a (sS ha) (l''.trans_le l')]
          have aL := (Llt a (sS ha)).2 (l''.trans_le l')
          rcases l'.eq_or_lt with e' | l'
          · rw [e', fp]; exact (f1 a (sS ha) aL).2
          · rw [f₁ b (sS hb) l']; exact f2 a (sS ha) b (sS hb) aL ((Llt b (sS hb)).2 l') l'')
        r0 rfl)
    have ψp : ψ p = z := by rw [c.fix p p0 le_rfl, fp]
    have eS : ∀ q ∈ S₀, e ψ q = ψ q := fun q hq => g.at_gen _ _ (hp.gen q (sS hq))
    have ltT : ∀ s ∈ T₀, ∀ s' ∈ T₀, (s < s' ↔ e ψ s < e ψ s') := fun s hs s' hs' => g.lt_iff c.mv (T0 s hs) (T0 s' hs')
    have below : ∀ t ∈ T₀, e ψ t < z₁ := fun t ht => by
      by_cases j0 : j = 0
      · have ht' := ht; simp only [T₀, j0, if_true] at ht'; rw [eS t ht']; exact c.lt t ht'
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0
        obtain ⟨z₂, y1, y2, -⟩ := z3
        exact g.top ψ t z₁ (h.gen _ _ y2 y1) fun q hq => ⟨c.mv.1 q (T0 t ht hq), c.lt q (T0 t ht hq)⟩
    have short : ¬ Long H R z (fun s : T₀ => e ψ s) := by
      rintro ⟨k, k1, k2⟩
      have kT : ∀ i, (k i : M) ∈ T₀ := fun i => (k i).2
      have klt : ∀ i j, i < j → (k i : M) < k j := fun i j hij => (ltT _ (kT i) _ (kT j)).2 (k2 i j hij).1
      have kp : ∀ i, p ≤ k i := fun i => not_lt.1 fun l => by
        have := (ltT _ (kT i) _ (pic.mem p0)).1 l; rw [eS p p0, ψp] at this; exact absurd (k1 i) (not_le.2 this)
      have kS : ∀ i j, i < j → (k i : M) ∈ S₀ := fun i j hij => by
        have hG := g.back ψ (k i) (c.mv.sub (T0 _ (kT i))) (h.gen _ _ (k2 i j hij).2 (k2 i j hij).1)
        have := T0 _ (kT i); rw [g.self _ hG] at this; exact this (by simp)
      have k1p : ¬ (k ⟨1, by omega⟩ : M) ≤ p := not_le.2 ((kp ⟨0, by omega⟩).trans_lt (klt _ _ (by rw [Fin.mk_lt_mk]; omega)))
      by_cases j0 : j = 0
      · have m := kT ⟨1, by omega⟩
        simp only [T₀, j0, if_true] at m
        have := r0 _ m k1p; omega
      have h1H : (⟨1, by omega⟩ : Fin (H + 1)) < ⟨H, by omega⟩ := by rw [Fin.mk_lt_mk]; omega
      have key := rank_chain (n := H - 1) (fun i => rk (k ⟨min (i + 1) H, by omega⟩)) fun i hi => by
        have hij : (⟨min (i + 1) H, by omega⟩ : Fin (H + 1)) < ⟨min (i + 1 + 1) H, by omega⟩ := by rw [Fin.mk_lt_mk]; omega
        have hle : (⟨1, by omega⟩ : Fin (H + 1)) ≤ ⟨min (i + 1) H, by omega⟩ := by rw [Fin.mk_le_mk]; omega
        have hle' : (k ⟨1, by omega⟩ : M) ≤ k ⟨min (i + 1) H, by omega⟩ := by
          rcases hle.eq_or_lt with e' | l
          exacts [by rw [← e'], (klt _ _ l).le]
        have l := klt _ _ hij
        refine d.rk _ (sS (kS _ _ hij)) _ (sT (kT _)) l (ex _ (kS _ _ hij) (fun l' => k1p (hle'.trans l')) _ (kT _) l ?_)
        have := (k2 _ _ hij).2; simp only [eS _ (kS _ _ hij)] at this; exact this
      have e1 : (⟨min (0 + 1) H, by omega⟩ : Fin (H + 1)) = ⟨1, by omega⟩ := by ext; simp only; omega
      rw [e1] at key
      have := r0 _ (kS _ _ h1H) k1p; omega
    obtain ⟨χ, χ1, χ2, χ3, χ4⟩ := h.copy _ _ z2 S₀ T₀ ψ pic c.mv below short
    have χL : ∀ q ∈ S, L q → χ q = φ q := fun q hq l => by
      have l' := (Llt q hq).1 l
      have q0 : q ∈ S₀ := Finset.mem_filter.2 ⟨hq, .inl l'.le⟩
      have e' : ψ q = φ q := by rw [c.fix q q0 l'.le, f₁ q hq l']
      rw [χ3 q q0 (by rw [e']; exact (f1 q hq l).2), e']
    have out : ∀ q ∈ S, q ∉ S₀ → ¬ q ≤ p ∧ ¬ Q p q := fun q hq l =>
      ⟨fun l' => l (Finset.mem_filter.2 ⟨hq, .inl l'⟩), fun l' => l (Finset.mem_filter.2 ⟨hq, .inr l'⟩)⟩
    obtain ⟨ω, w⟩ := ihn {q ∈ (S : Set M) | ¬ q ∈ S₀}.ncard (by
        rw [← hn]
        refine Set.ncard_lt_ncard ⟨fun q hq => ⟨hq.1, fun l => (out q hq.1 hq.2).1 ((Llt q hq.1).1 l).le⟩, fun hs => ?_⟩
          (S.finite_toSet.subset fun q hq => hq.1)
        exact (hs (show p ∈ {q ∈ (S : Set M) | ¬ L q} from ⟨pS, pL⟩)).2 p0)
      S T Q rk (· ∈ S₀) χ hp d (fun a ha b hb a0 b0 => not_le.1 fun l => by
        obtain ⟨o1, o2⟩ := out b hb b0
        rcases (Finset.mem_filter.1 a0).2 with a1 | a1
        · exact o1 (l.trans a1)
        · exact o2 (d.mid p pS b (hp.mem hb) a (hp.mem ha) (not_le.1 o1).le l a1))
      (fun q _ q0 => ⟨χ1.1 q q0, χ2 q q0⟩) (fun a _ b _ a0 b0 l => χ1.2 a a0 b b0 l)
      (fun q hq q0 => hr q hq fun l => (out q hq q0).1 ((Llt q hq).1 l).le) rfl
    refine ⟨ω, w.mv, w.lt, fun q hq l => ?_, fun q hq l t ht qt hQ => ?_⟩
    · rw [w.fix q hq (Finset.mem_filter.2 ⟨hq, .inl ((Llt q hq).1 l).le⟩), χL q hq l]
    by_cases q0 : q ∈ S₀
    swap
    · exact w.dem q hq q0 t ht qt hQ
    have pq := pmin q hq l
    have Qpt : Q p t := by
      rcases pq.eq_or_lt with e' | pq'
      · rw [e']; exact hQ
      · exact d.trans p pS q hq t ht pq' qt ((Finset.mem_filter.1 q0).2.resolve_left (not_le.2 pq')) hQ
    have t0 : supp t ⊆ S₀ := fun u hu => by
      have uS := hp.supp t ht hu
      refine Finset.mem_filter.2 ⟨uS, or_iff_not_imp_left.2 fun l' => ?_⟩
      exact d.mid p pS u (hp.mem uS) t ht (not_le.1 l').le (g.gen t u hu).2 Qpt
    by_cases j0 : j = 0
    · have := d.rk q hq t ht qt hQ; have := hr q hq l; omega
    have t1 : t ∈ T₀ := by simp only [T₀, j0, if_false]; exact Finset.mem_filter.2 ⟨ht, t0⟩
    rw [w.fix q hq q0, g.cong ω χ t fun u hu => w.fix u (hp.supp t ht hu) (t0 hu)]
    refine χ4 q q0 t t1 ?_
    rcases pq.eq_or_lt with e' | pq'
    · rw [← e', ψp]
      have : z < e ψ t := by
        have := (ltT p (pic.mem p0) t t1).1 (pq.trans_lt qt); rwa [eS p p0, ψp] at this
      exact h.mid _ _ _ z2 this.le (below t t1).le
    · exact c.dem q q0 (not_le.2 pq') t t1 qt hQ

theorem hd_of_chain (n : ℕ) (c : Fin (n + 1) → M) (h : ∀ i j, i < j → c i < c j ∧ R (c i) (c j)) : Hd R n (c 0) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨c 1, (h 0 1 (by simp)).1, (h 0 1 (by simp)).2, ih (fun i => c i.succ) fun i j hij => h _ _ (Fin.succ_lt_succ_iff.2 hij)⟩

/-- **The first point of a chain with `H + 1` points resembles every later point.** -/
theorem first [WellFoundedLT M] (hR : ResH H P R) (g : Gens P G supp sub e) (h : CopH H G supp sub e R) (H0 : 0 < H)
    (clo : ∀ Z : Finset M, ∃ S T, Pic G supp sub S T ∧ Z ⊆ T) (cof : ∀ z β, z < β → R z β → ∀ d < z, ∃ u, G u ∧ d < u ∧ u < z)
    {z : M} (hz : Hd R H z) : ∀ β, z ≤ β → R z β := by
  classical
  obtain ⟨z₁, z1, z2⟩ : ∃ z₁, z < z₁ ∧ R z z₁ := by
    obtain ⟨H', rfl⟩ := Nat.exists_eq_succ_of_ne_zero H0.ne'
    obtain ⟨z₁, a, b, -⟩ := hz; exact ⟨z₁, a, b⟩
  have Gz := h.gen _ _ z2 z1
  have lim : ∀ d < z, (∀ m, d ≤ m → m < z → R d m) → R d z := fun d hd hm => by
    refine (hR d z).2 ⟨hd.le, fun A _ y hy hyz => ?_⟩
    rcases isEmpty_or_nonempty A with hA | hA
    · exact ⟨y, ⟨fun a => hA.elim a, fun a => hA.elim a, fun a => hA.elim a⟩, fun a => hA.elim a, fun a => hA.elim a⟩
    obtain ⟨a, ha⟩ := Finite.exists_max y
    obtain ⟨u, -, u1, u2⟩ := cof z z₁ z1 z2 (max d (y a)) (max_lt hd (hyz a))
    exact ((hR d u).1 (hm u ((le_max_left _ _).trans u1.le) u2)).2 A y hy fun b => (ha b).trans_lt ((le_max_right _ _).trans_lt u1)
  intro β
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  intro hzβ
  refine (hR z β).2 ⟨hzβ, fun A _ y hy hyβ => ?_⟩
  obtain ⟨_⟩ := nonempty_fintype A
  have up : ∀ b, z ≤ y b → R z (y b) := fun b => ih _ (hyβ b)
  have hU : ∀ a, ∃ u : Finset M, (∀ v ∈ u, G v ∧ v < z) ∧ (y a < z → ¬ R (y a) z → ∃ v ∈ u, y a ≤ v ∧ ¬ R (y a) v) := fun a => by
    by_cases q : y a < z ∧ ¬ R (y a) z
    · have : ∃ m, y a ≤ m ∧ m < z ∧ ¬ R (y a) m := by
        by_contra hm; push Not at hm; exact q.2 (lim _ q.1 hm)
      obtain ⟨m, m1, m2, m3⟩ := this
      obtain ⟨u, u0, u1, u2⟩ := cof z z₁ z1 z2 m m2
      exact ⟨{u}, by simp [u0, u2], fun _ _ => ⟨u, by simp, m1.trans u1.le, fun l => m3 (h.mid _ _ _ l m1 u1.le)⟩⟩
    · exact ⟨∅, by simp, fun q1 q2 => absurd ⟨q1, q2⟩ q⟩
  choose U U1 U2 using hU
  obtain ⟨S₀, T₀, p0, hZ⟩ := clo (Finset.univ.image y)
  let V := Finset.univ.biUnion U
  have V1 : ∀ v ∈ V, G v ∧ v < z := fun v hv => by
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hv; exact U1 a v ha
  let S := S₀ ∪ V
  let T := T₀ ∪ V
  have hp : Pic G supp sub S T := by
    refine ⟨fun q hq => ?_, Finset.union_subset_union_left p0.mem, fun t ht => ?_, fun t ht hG => ?_⟩
    · rcases Finset.mem_union.1 hq with q | q
      exacts [p0.gen _ q, (V1 _ q).1]
    · rcases Finset.mem_union.1 ht with q | q
      · exact (p0.supp t q).trans Finset.subset_union_left
      · rw [g.self t (V1 _ q).1]; exact Finset.singleton_subset_iff.2 (Finset.mem_union_right _ q)
    · rcases Finset.mem_union.1 ht with q | q
      exacts [Finset.mem_union_left _ (p0.sub t q hG), absurd (V1 _ q).1 hG]
  have yT : ∀ a, y a ∈ T := fun a => Finset.mem_union_left _ (hZ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have yS : ∀ a, G (y a) → y a ∈ S := fun a hG => by
    have := hp.supp _ (yT a); rw [g.self _ hG] at this; exact this (by simp)
  let Q : M → M → Prop := fun p t => z ≤ p ∧ ∃ a b, y a = p ∧ p ≤ t ∧ t ≤ y b ∧ R p (y b)
  have Qtr : ∀ p q t, p < q → Q p q → Q q t → Q p t := by
    rintro p q t l ⟨l0, a, b, e1, -, e3, e4⟩ ⟨-, a', b', e1', e2', e3', e4'⟩
    exact ⟨l0, a, b', e1, l.le.trans e2', e3', h.trans _ _ _ (h.mid _ _ _ e4 l.le e3) e4'⟩
  let C : M → ℕ → Prop := fun p n => ∃ c : Fin n → A, (∀ i, p < y (c i) ∧ Q p (y (c i))) ∧ ∀ i j, i < j → y (c i) < y (c j) ∧ R (y (c i)) (y (c j))
  have C0 : ∀ p, C p 0 := fun p => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have QR : ∀ p t, p ≤ t → Q p t → R p t := fun p t l ⟨_, _, _, _, _, e3, e4⟩ => h.mid _ _ _ e4 l e3
  have CH : ∀ p n, C p n → n < H := fun p n ⟨c, c1, c2⟩ => by
    by_contra hn
    have hn := not_lt.1 hn
    obtain ⟨l0, a, -, e1, -⟩ := (c1 ⟨0, by omega⟩).2
    refine hy ⟨Fin.cons a fun i => c (Fin.castLE hn i), fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa [e1] using l0
      · simpa using l0.trans (c1 _).1.le
    · revert hij
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hij; exact absurd hij (Fin.not_lt_zero _)
      refine Fin.cases ?_ (fun i => ?_) i
      · intro _; simp only [Fin.cons_zero, Fin.cons_succ, e1]; exact ⟨(c1 _).1, QR _ _ (c1 _).1.le (c1 _).2⟩
      · intro hij; simp only [Fin.cons_succ]
        exact c2 _ _ (by simpa using hij)
  have Cs : ∀ p t n, p < t → Q p t → C t n → C p (n + 1) := fun p t n l hQ ⟨c, c1, c2⟩ => by
    cases n with
    | zero =>
      obtain ⟨l0, a, b, e1, e2, e3, e4⟩ := hQ
      exact ⟨fun _ => b, fun _ => ⟨l.trans_le e3, l0, a, b, e1, l.le.trans e3, le_rfl, e4⟩, fun i j hij => absurd hij (by have := i.2; have := j.2; rw [Fin.lt_def]; omega)⟩
    | succ n =>
      obtain ⟨-, a, -, e1, -⟩ := (c1 0).2
      refine ⟨Fin.cons a c, fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, e1]; exact ⟨l, hQ⟩
        · simp only [Fin.cons_succ]; exact ⟨l.trans (c1 i).1, Qtr _ _ _ l hQ (c1 i).2⟩
      · revert hij
        refine Fin.cases ?_ (fun j => ?_) j
        · intro hij; exact absurd hij (Fin.not_lt_zero _)
        refine Fin.cases ?_ (fun i => ?_) i
        · intro _; simp only [Fin.cons_zero, Fin.cons_succ, e1]; exact ⟨(c1 _).1, QR _ _ (c1 _).1.le (c1 _).2⟩
        · intro hij; simp only [Fin.cons_succ]; exact c2 _ _ (by simpa using hij)
  let rk : M → ℕ := fun p => Nat.findGreatest (C p) H
  have rC : ∀ p, C p (rk p) := fun p => Nat.findGreatest_spec (Nat.zero_le H) (C0 p)
  have d : Dem S T Q rk := by
    refine ⟨?_, fun p _ q _ t _ l _ => Qtr p q t l, fun p _ t _ l hQ => ?_⟩
    · rintro p _ t _ t' _ l l' ⟨l0, a, b, e1, -, e3, e4⟩
      exact ⟨l0, a, b, e1, l, l'.trans e3, e4⟩
    · have := Cs p t _ l hQ (rC t)
      exact Nat.lt_of_succ_le (Nat.le_findGreatest (CH _ _ this).le this)
  have hL : ∀ p ∈ S, ∀ q ∈ S, p < z → ¬ q < z → p < q := fun p _ q _ a b => a.trans_le (not_lt.1 b)
  have hr : ∀ p ∈ S, ¬ p < z → rk p < H := fun p _ _ => CH _ _ (rC p)
  obtain ⟨ψ, c, ex⟩ := least g h hp d (L := (· < z)) hL hr (claim g h H le_rfl z hz _ S T Q rk (· < z) id hp d hL
    (fun p hp' l => ⟨hp.gen p hp', l⟩) (fun _ _ _ _ _ _ l => l) hr rfl)
  have ltT : ∀ s ∈ T, ∀ s' ∈ T, (s < s' ↔ e ψ s < e ψ s') := fun s hs s' hs' => g.lt_iff c.mv (hp.supp s hs) (hp.supp s' hs')
  have eS : ∀ q ∈ S, e ψ q = ψ q := fun q hq => g.at_gen _ _ (hp.gen q hq)
  have fx : ∀ t ∈ T, t < z → e ψ t = t := fun t ht l => by
    rw [g.cong ψ id t fun q hq => c.fix q (hp.supp t ht hq) ((g.gen t q hq).2.trans_lt l), g.fix]
  have bz : ∀ t ∈ T, e ψ t < z := fun t ht => g.top _ _ _ Gz fun q hq => ⟨c.mv.1 q (hp.supp t ht hq), c.lt q (hp.supp t ht hq)⟩
  refine ⟨fun a => e ψ (y a), ⟨fun a b => ltT _ (yT a) _ (yT b), fun a b s => g.base S ψ c.mv _ _ _ (hp.supp _ (yT a)) (hp.supp _ (yT b))
    (hp.supp _ (yT s)), fun a b => ?_⟩, fun a => bz _ (yT a), fun a l => fx _ (yT a) l⟩
  change R (y a) (y b) ↔ R (e ψ (y a)) (e ψ (y b))
  rcases lt_trichotomy (y a) (y b) with l | l | l
  · have l' := (ltT _ (yT a) _ (yT b)).1 l
    constructor
    · intro k
      have aS := yS a (h.gen _ _ k l)
      by_cases q : y a < z
      · by_cases q' : y b < z
        · rwa [fx _ (yT a) q, fx _ (yT b) q']
        · rw [fx _ (yT a) q] at l' ⊢
          exact h.mid _ _ _ k l'.le ((bz _ (yT b)).le.trans (not_lt.1 q'))
      · rw [eS _ aS]
        exact c.dem _ aS q _ (yT b) l ⟨not_lt.1 q, a, b, rfl, l.le, le_rfl, k⟩
    · intro k
      have aS := yS a (g.back ψ _ (c.mv.sub (hp.supp _ (yT a))) (h.gen _ _ k l'))
      by_cases q : y a < z
      · by_cases q' : y b < z
        · rwa [fx _ (yT a) q, fx _ (yT b) q'] at k
        · rw [fx _ (yT a) q] at k
          by_contra hn
          have q' := not_lt.1 q'
          obtain ⟨v, v1, v2, v3⟩ := U2 a q fun k' => hn (h.trans _ _ _ k' (up b q'))
          have vV : v ∈ T := Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, v1⟩)
          have vz := (U1 a v v1).2
          have := (ltT _ vV _ (yT b)).1 (vz.trans_le q')
          rw [fx _ vV vz] at this
          exact v3 (h.mid _ _ _ k v2 this.le)
      · rw [eS _ aS] at k
        exact QR _ _ l.le (ex _ aS q _ (yT b) l k)
  · simp only [l]; exact ⟨fun _ => h.refl _, fun _ => h.refl _⟩
  · exact ⟨fun k => absurd (h.le _ _ k) (not_le.2 l), fun k => absurd (h.le _ _ k) (not_le.2 ((ltT _ (yT b) _ (yT a)).1 l))⟩

/-- So the points that resemble every later point are the first points of chains with `H + 1` points, if there are such points beyond every point. -/
theorem place_iff [WellFoundedLT M] (hR : ResH H P R) (g : Gens P G supp sub e) (h : CopH H G supp sub e R) (H0 : 0 < H)
    (clo : ∀ Z : Finset M, ∃ S T, Pic G supp sub S T ∧ Z ⊆ T) (cof : ∀ z β, z < β → R z β → ∀ d < z, ∃ u, G u ∧ d < u ∧ u < z)
    (big : ∀ ξ : M, ∃ μ > ξ, ∀ β, μ ≤ β → R μ β) (z : M) : (∀ β, z ≤ β → R z β) ↔ Hd R H z := by
  refine ⟨fun hz => ?_, fun hz => first hR g h H0 clo cof hz⟩
  have : ∀ n z, (∀ β, z ≤ β → R z β) → Hd R n z := fun n => by
    induction n with
    | zero => exact fun _ _ => trivial
    | succ n ih => intro z hz; obtain ⟨μ, m1, m2⟩ := big z; exact ⟨μ, m1, hz μ m1.le, ih μ m2⟩
  exact this H z hz

/-- **No bound on the chains is enough.** `R₀` is full resemblance over the same base. -/
theorem no_bound [WellFoundedLT M] {R₀ : M → M → Prop} (h₀ : ResP P R₀) (hR : ResH H P R) (g : Gens P G supp sub e)
    (h : CopH H G supp sub e R) (H0 : 0 < H)
    (clo : ∀ Z : Finset M, ∃ S T, Pic G supp sub S T ∧ Z ⊆ T) (cof : ∀ z β, z < β → R z β → ∀ d < z, ∃ u, G u ∧ d < u ∧ u < z)
    (big : ∀ ξ : M, ∃ μ > ξ, ∀ β, μ ≤ β → R₀ μ β) {κ : M} (hκ : ∀ β, κ ≤ β → R₀ κ β) : ∃ α < κ, ∀ β, α ≤ β → R α β :=
  smaller h₀ hR big hκ fun c hc => first hR g h H0 clo cof (hd_of_chain H c hc)

#print axioms no_bound
end LogicUnity.CrossRepo.RoadFoothillsHeads
