import LogicUnity.CrossRepo.RoadFoothillBasePlace

/-!
# The base with marks: the place is the first limit of long chains, and where powers can lose

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

* `least_cov`: `least` for any first map that keeps `≤₁` in one direction.
* `Chain R p ζ k`: there are `k` blocks between `p` and `ζ`, such that the power of each reaches the end of each later one.
* `full_iff`: **the power of block `ζ > 0` reaches everything iff there are such chains of each finite length beyond each `p < ζ`.** So
  no labels and no free points are left in the description of the place.
* `loss_w`, `loss_n`: there are powers that reach the first mark `w` of their block and nothing beyond it, and powers that reach the
  last mark `n` of their block and nothing beyond. These losses are not at values `v c s`, so they are not of the form `Ω·e + s` with a
  label `s`. A term system for all losses needs further constants for the marks and for the free points between them.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP Cp)

section least
variable {M : Type*} [LinearOrder M] {R : M → M → Prop}

/-- `least`, from any map in `𝓕` that keeps `R` in one direction. -/
theorem least_cov [WellFoundedLT M] {O : Set M} (rfl' : ∀ x ∈ O, R x x) (le' : ∀ x y, R x y → x ≤ y)
    (trans' : ∀ x y z, R x y → R y z → R x z) (mid' : ∀ x z, R x z → ∀ y ∈ O, x ≤ y → y ≤ z → R x y)
    {I : Set M} (hI : I.Finite) (hO : I ⊆ O) (gen : M → Prop) (𝓕 : Set (M → M)) (into : ∀ f ∈ 𝓕, ∀ x ∈ I, f x ∈ O)
    (mono : ∀ f ∈ 𝓕, ∀ x ∈ I, ∀ y ∈ I, x < y → f x < f y)
    (free : ∀ f ∈ 𝓕, ∀ p ∈ I, ¬ gen p → ∀ y ∈ I, R p y ↔ R (f p) (f y))
    (swap : ∀ f ∈ 𝓕, (∀ x ∈ I, ∀ y ∈ I, R x y → R (f x) (f y)) → ∀ p ∈ I, ∀ u ∈ I, gen p → p < u →
      (∀ q ∈ I, p ≤ q → q < u → R p q) → ¬ R p u → R (f p) (f u) →
      ∃ g ∈ 𝓕, (∀ x ∈ I, g x ≤ f x) ∧ g p < f p ∧ (∀ q ∈ I, gen q → q < p ∨ u ≤ q → g q = f q) ∧
        ∀ q ∈ I, gen q → p ≤ q → ∀ b ∈ I, q < b → b < u → R q b → R (g q) (g b))
    (f₀ : M → M) (h0 : f₀ ∈ 𝓕) (hc : ∀ x ∈ I, ∀ y ∈ I, R x y → R (f₀ x) (f₀ y)) :
    ∃ f ∈ 𝓕, (∀ x ∈ I, f x ≤ f₀ x) ∧ ∀ x ∈ I, ∀ y ∈ I, R x y ↔ R (f x) (f y) := by
  classical
  have := hI.to_subtype
  let ρ : (M → M) → (I → M) := fun f x => f x
  let S : Set (M → M) := {f | f ∈ 𝓕 ∧ (∀ x ∈ I, f x ≤ f₀ x) ∧ ∀ x ∈ I, ∀ y ∈ I, R x y → R (f x) (f y)}
  have h0S : f₀ ∈ S := ⟨h0, fun _ _ => le_rfl, hc⟩
  obtain ⟨f, ⟨hf, hle, hcov⟩, hmin⟩ := (InvImage.wf ρ (wellFounded_lt (α := I → M))).has_min S ⟨f₀, h0S⟩
  refine ⟨f, hf, hle, fun p hp y hy => ⟨hcov p hp y hy, fun hR => ?_⟩⟩
  by_contra hn
  have gp : gen p := by by_contra q; exact hn ((free f hf p hp q y hy).2 hR)
  have hpy : p < y := by
    rcases lt_trichotomy p y with l | rfl | l
    · exact l
    · exact absurd (rfl' _ (hO hp)) hn
    · exact absurd (mono f hf y hy p hp l) (not_lt.2 (le' _ _ hR))
  -- the first point that `p` should not reach
  obtain ⟨⟨u, hu⟩, ⟨pu, nu⟩, umin⟩ := (wellFounded_lt (α := I)).has_min {u : I | p < u.1 ∧ ¬ R p u.1} ⟨⟨y, hy⟩, hpy, hn⟩
  have uy : u ≤ y := not_lt.1 fun l => umin ⟨y, hy⟩ ⟨hpy, hn⟩ l
  have first : ∀ q ∈ I, p ≤ q → q < u → R p q := fun q hq pq qu => by
    rcases pq.eq_or_lt with rfl | pq
    · exact rfl' _ (hO hp)
    · by_contra k; exact umin ⟨q, hq⟩ ⟨pq, k⟩ qu
  have mle : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → f x ≤ f y := fun x hx y hy l => by
    rcases l.eq_or_lt with rfl | l
    · exact le_rfl
    · exact (mono f hf x hx y hy l).le
  obtain ⟨g, hG, g1, g2, g3, g4⟩ := swap f hf hcov p hp u hu gp pu first nu (mid' _ _ hR _ (into _ hf _ hu) (mle _ hp _ hu pu.le) (mle _ hu _ hy uy))
  have hgS : g ∈ S := by
    refine ⟨hG, fun x hx => (g1 x hx).trans (hle x hx), fun x hx b hb k => ?_⟩
    by_cases gx : gen x
    · rcases (le' _ _ k).eq_or_lt with rfl | l
      · exact rfl' _ (into _ hG _ hx)
      have gl := (mono g hG x hx b hb l).le
      have old : g x = f x → R (g x) (g b) := fun e => by
        rw [e] at gl ⊢; exact mid' _ _ (hcov x hx b hb k) _ (into _ hG _ hb) gl (g1 b hb)
      rcases lt_or_ge x p with xp | px
      · exact old (g3 x hx gx (.inl xp))
      · rcases lt_or_ge x u with xu | ux
        · rcases lt_or_ge b u with bu | ub
          · exact g4 x hx gx px b hb l bu k
          · exact absurd (mid' _ _ (trans' _ _ _ (first x hx px xu) k) _ (hO hu) pu.le ub) nu
        · exact old (g3 x hx gx (.inr ux))
    · exact (free g hG x hx gx b hb).1 k
  exact hmin g hgS (Pi.lt_def.2 ⟨fun x => g1 x x.2, ⟨p, hp⟩, g2⟩)
end least

open Pt

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}

/-- `k` blocks between `p` and `ζ`, the power of each reaches the end of each later one. -/
def Chain (R : Mm G → Mm G → Prop) (p ζ : Ordinal.{0}) (k : ℕ) : Prop :=
  ∃ β : ℕ → Ordinal.{0}, (∀ i < k, p < β i ∧ β i < ζ) ∧ (∀ i j, i < j → j < k → β i < β j) ∧
    ∀ i j, i ≤ j → j < k → Q R (v (β i) 0) (n (β j))

/-- Powers that reach everything give chains. -/
theorem chain_of_full [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) {ζ : Ordinal.{0}}
    (hζ : ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y) {p : Ordinal.{0}} (hp : p < ζ) (k : ℕ) : Chain R p ζ k := by
  classical
  choose nxt hn1 hn2 using power_all hS h
  let μ : ℕ → Ordinal.{0} := fun i => nxt^[i + 1] ζ
  have ms : ∀ i, μ (i + 1) = nxt (μ i) := fun i => Function.iterate_succ_apply' nxt (i + 1) ζ
  have mm : StrictMono μ := strictMono_nat_of_lt_succ fun i => by rw [ms]; exact hn1 _
  have mζ : ∀ i, ζ < μ i := fun i => lt_of_lt_of_le (hn1 ζ) (mm.monotone (Nat.zero_le i))
  have mf : ∀ i, ∀ y, ok y → v (μ i) 0 ≤ y → Q R (v (μ i) 0) y := fun i => by
    cases i with
    | zero => exact hn2 ζ
    | succ i => rw [ms]; exact hn2 _
  let E : Set (Pt G) := insert (n p) (((fun i => v (μ i) 0) '' Set.Iio k ∪ (fun i => w (μ i)) '' Set.Iio k) ∪ (fun i => n (μ i)) '' Set.Iio k)
  have fE : E.Finite := ((((Set.finite_Iio k).image _).union ((Set.finite_Iio k).image _)).union ((Set.finite_Iio k).image _)).insert _
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := copy h (hζ (v (μ k) 0) (.inl rfl) (v_le.2 (mζ k).le)) fE (by
    rintro _ (rfl | (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩)
    exacts [trivial, .inl rfl, trivial, trivial]) (by
    rintro _ (rfl | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    exacts [lt_v.2 (hp.trans (mζ k)), lt_v.2 (mm hi), lt_v.2 (mm hi), lt_v.2 (mm hi)])
  have ep : n p ∈ E := .inl rfl
  have ev : ∀ i < k, v (μ i) 0 ∈ E := fun i hi => .inr (.inl (.inl ⟨i, hi, rfl⟩))
  have ew : ∀ i < k, w (μ i) ∈ E := fun i hi => .inr (.inl (.inr ⟨i, hi, rfl⟩))
  have en : ∀ i < k, n (μ i) ∈ E := fun i hi => .inr (.inr ⟨i, hi, rfl⟩)
  have fp : f (n p) = n p := f6 _ ep (lt_v.2 hp)
  have key : ∀ i, ∃ a, i < k → f (v (μ i) 0) = v a 0 ∧ f (n (μ i)) = n a := fun i => by
    by_cases hi : i < k
    · have h1 := (f3 _ ep _ (ev i hi) _ (ev i hi)).1 (.inl ⟨_, ⟨by simp, hp.trans (mζ i)⟩, rfl, by simp⟩)
      rw [fp] at h1
      obtain ⟨a, ha⟩ := PP_p h1 (by simp)
      have h2 := (f3 _ (ev i hi) _ (ew i hi) _ (ew i hi)).1 (.inr (.inl ⟨_, rfl, rfl, rfl⟩))
      rw [ha] at h2; have h2 := PP_w h2
      have h3 := (f3 _ (ew i hi) _ (en i hi) _ (en i hi)).1 (.inr (.inr ⟨_, rfl, rfl, rfl⟩))
      rw [h2] at h3
      exact ⟨a, fun _ => ⟨ha, PP_n h3⟩⟩
    · exact ⟨0, fun q => absurd q hi⟩
  choose β hβ using key
  refine ⟨β, fun i hi => ⟨?_, ?_⟩, fun i j l hj => ?_, fun i j l hj => ?_⟩
  · have := (f2 _ ep _ (ev i hi)).1 (lt_v.2 (hp.trans (mζ i)))
    rw [fp, (hβ i hi).1] at this; exact lt_v.1 this
  · have := f5 _ (ev i hi)
    rw [(hβ i hi).1] at this; exact lt_v.1 this
  · have := (f2 _ (ev i (l.trans hj)) _ (ev j hj)).1 (lt_v.2 (mm l))
    rw [(hβ i (l.trans hj)).1, (hβ j hj).1] at this; exact lt_v.1 this
  · have := (f4 _ (ev i (l.trans_lt hj)) _ (en j hj)).1 (mf i _ trivial (v_le.2 (mm.monotone l)))
    rwa [(hβ i (l.trans_lt hj)).1, (hβ j hj).2] at this

/-- **Long chains beyond each parameter are enough.** -/
theorem full_of_chain [WellFoundedLT G] (hS : Gap S) (h : ResP PM R) {ζ : Ordinal.{0}} (ζ0 : 0 < ζ) (hc : ∀ p < ζ, ∀ k, Chain R p ζ k) :
    ∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y := by
  classical
  suffices H : ∀ y : Mm G, v ζ 0 ≤ y.1 → Q R (v ζ 0) y.1 from fun y hy l => H ⟨y, hy⟩ l
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
  intro l1
  rcases l1.eq_or_lt with e | l1
  · rw [← e]; exact Q_refl h (.inl rfl)
  refine ⟨.inl rfl, y.2, (h _ _).2 ⟨l1.le, fun A _ Z hZ => ?_⟩⟩
  let E : Set (Mm G) := insert ⟨v ζ 0, .inl rfl⟩ (Set.range Z)
  have fE : E.Finite := (Set.finite_range Z).insert _
  obtain ⟨γ, γE, hγ⟩ := Set.exists_max_image E id fE ⟨_, .inl rfl⟩
  have γy : γ < y := by
    rcases γE with rfl | ⟨i, rfl⟩
    exacts [l1, hZ i]
  have ζγ : v ζ 0 ≤ γ.1 := hγ _ (.inl rfl)
  have kγ := ih γ γy ζγ
  let L : Set Ordinal.{0} := insert 0 ((fun x : Mm G => nx x.1) '' E)
  let B : Set Ordinal.{0} := L ∪ (fun x : Mm G => blk x.1) '' E
  let D : Set G := insert ⊥ ((fun x : Mm G => dx x.1) '' E)
  have fL : L.Finite := (fE.image _).insert _
  have fB : B.Finite := fL.union (fE.image _)
  have fD : D.Finite := (fE.image _).insert _
  have d0 : ⊥ ∈ D := .inl rfl
  have l0 : 0 ∈ L := .inl rfl
  have LB : L ⊆ B := Set.subset_union_left
  have EI : ∀ x ∈ E, x.1 ∈ I B L D γ.1 := fun x hx => ⟨x.2, hγ x hx, .inr ⟨x, hx, rfl⟩, .inr ⟨x, hx, rfl⟩, .inr ⟨x, hx, rfl⟩⟩
  have fI : (I B L D γ.1).Finite := I_fin fB fL fD
  -- parameters
  obtain ⟨hz1, hz2, kM⟩ := id kγ
  obtain ⟨m, -, m2, m3⟩ := low_ok h kM (fI.preimage (f := Subtype.val) Subtype.val_injective.injOn) ⟨v 0 0, .inl rfl⟩
    (show (v 0 0 : Pt G) < v ζ 0 from lt_v.2 ζ0)
  obtain ⟨b₀, b1, b2, b3⟩ := bound (fB.subset (s := B) (t := {a | a ∈ B ∧ a < ζ}) fun a ha => ha.1) id (fun a ha => ha.2) (blk m.1)
    (lt_v.1 m2)
  have HL : ∀ l ∈ I B L D γ.1, blk l < ζ → ∀ y y', ζ ≤ blk y → ok y → y ≤ γ.1 → b₀ < blk y' → ok y' → y' ≤ γ.1 →
      (Q R l y ↔ Q R l y') := fun l hl lζ y y' h1 h2 h3 h4 h5 h6 => by
    have := (m3 ⟨l, hl.1⟩ hl (show l < v ζ 0 from lt_v.2 lζ)).2 ⟨y, h2⟩ ⟨y', h5⟩ (show v ζ 0 ≤ y from v_le.2 h1) h3
      (show m.1 < y' from lt_of_blk (b1.trans_lt h4)) h6
    exact ⟨fun ⟨_, _, q⟩ => ⟨hl.1, h5, this.1 q⟩, fun ⟨_, _, q⟩ => ⟨hl.1, h2, this.2 q⟩⟩
  -- the chain takes the blocks from `ζ` on
  let cnt : Ordinal.{0} → ℕ := fun r => (fB.toFinset.filter fun t => ζ ≤ t ∧ t < r).card
  let N : ℕ := fB.toFinset.card + 1
  have cN : ∀ r, cnt r < N := fun r => Nat.lt_succ_of_le (Finset.card_filter_le _ _)
  have cntm : ∀ r ∈ B, ζ ≤ r → ∀ t, r < t → cnt r < cnt t := fun r hr hζ t l =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.trans l⟩).2 ⟨r, by simp [hr, hζ, l], by simp⟩)
  have cnt_le : ∀ r t, r ≤ t → cnt r ≤ cnt t := fun r t l => Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.trans_le l⟩
  obtain ⟨κ, k1, k2, k3⟩ := hc b₀ b2 N
  let β : Ordinal.{0} → Ordinal.{0} := fun a => if ζ ≤ a then κ (cnt a) else a
  have βh : ∀ a, ζ ≤ a → β a = κ (cnt a) := fun a ha => if_pos ha
  have βl : ∀ a, a < ζ → β a = a := fun a ha => if_neg (not_le.2 ha)
  have βζ : ∀ a, β a < ζ := fun a => by
    rcases lt_or_ge a ζ with l | l
    · rw [βl a l]; exact l
    · rw [βh a l]; exact (k1 _ (cN a)).2
  have βm : ∀ a ∈ B, ∀ b ∈ B, a < b → β a < β b := fun a ha b _ l => by
    rcases lt_or_ge b ζ with l1 | l1
    · rw [βl a (l.trans l1), βl b l1]; exact l
    · rcases lt_or_ge a ζ with l2 | l2
      · rw [βl a l2, βh b l1]; exact (b3 a ⟨ha, l2⟩).trans_lt (k1 _ (cN b)).1
      · rw [βh a l2, βh b l1]; exact k2 _ _ (cntm a ha l2 b l) (cN b)
  have g₀ : Good S B L D ζ b₀ β β fun _ d => d :=
    { bm := βm
      sm := fun r hr t ht l => βm r (LB hr) t (LB ht) l
      s0 := βl 0 ζ0
      sb := fun _ _ => le_rfl
      bl := βl
      sl := βl
      tl := fun _ _ _ => rfl
      bh := fun a _ l => by rw [βh a l]; exact (k1 _ (cN a)).1
      t0 := fun _ _ => rfl
      tm := fun _ _ _ _ _ _ l => l
      te := fun _ _ _ _ _ _ => Iff.rfl }
  have hlt : ∀ x : Pt G, F β β (fun _ d => d) x < v ζ 0 := fun x => lt_v.2 (by rw [blk_F]; exact βζ _)
  have hle : ∀ x : Pt G, F β β (fun _ d => d) x ≤ γ.1 := fun x => (hlt x).le.trans ζγ
  have cov : ∀ x ∈ I B L D γ.1, ∀ y ∈ I B L D γ.1, Q R x y → Q R (F β β (fun _ d => d) x) (F β β (fun _ d => d) y) := fun x hx y hy k => by
    have oky := F_ok g₀ LB hy.1 hy.2.2.1 hy.2.2.2.1
    by_cases gx : ∃ a, x = v a 0 ∧ ζ ≤ a
    · obtain ⟨a, rfl, ha⟩ := gx
      have hay : a ≤ blk y := blk_le (Q_le h k)
      have e : F β β (fun _ d => d) (v a 0 : Pt G) = v (β a) 0 := by simp [F, g₀.s0]
      have l := (F_le g₀ hx.2.2 hy.2.2).2 (Q_le h k)
      rw [e] at l ⊢
      refine Q_mid h (r := n (β (blk y))) ?_ oky l (le_n.2 (by rw [blk_F]))
      rw [βh a ha, βh _ (ha.trans hay)]
      exact k3 _ _ (cnt_le _ _ hay) (cN _)
    · exact (F_free g₀ LB h hS l0 d0 HL (fun x _ => hle x) hx gx hy).1 k
  let 𝓕 : Set (Pt G → Pt G) := {f | ∃ β σ τ, f = F β σ τ ∧ Good S B L D ζ b₀ β σ τ ∧ ∀ x ∈ I B L D γ.1, f x ≤ γ.1}
  obtain ⟨f, ⟨β', σ', τ', rfl, g, -⟩, g3, g4⟩ := least_cov (R := Q R) (O := {p | ok p}) (fun x hx => Q_refl h hx) (fun _ _ => Q_le h)
    (fun _ _ _ => Q_trans h) (fun _ _ k y hy => Q_mid h k hy) fI (fun x hx => hx.1) (fun p => ∃ a, p = v a 0 ∧ ζ ≤ a) 𝓕
    (by rintro f ⟨β, σ, τ, rfl, g, -⟩ x hx; exact F_ok g LB hx.1 hx.2.2.1 hx.2.2.2.1)
    (by rintro f ⟨β, σ, τ, rfl, g, -⟩ x hx y hy l; exact F_lt g hx.2.2 hy.2.2 l)
    (by rintro f ⟨β, σ, τ, rfl, g, hf⟩ p hp np y hy; exact F_free g LB h hS l0 d0 HL hf hp np hy)
    (by
      rintro f ⟨β, σ, τ, rfl, g, hf⟩ cov p hp u hu ⟨q, rfl, hq⟩ pu first nu k
      obtain ⟨β', σ', τ', g', e1, e2, e3, e4, e5⟩ := swap h hS fB fL fD LB l0 d0 b2 g cov hp hq hu pu first nu k
      refine ⟨_, ⟨β', σ', τ', rfl, g', fun x hx => (e2 x hx).trans (hf x hx)⟩, e2, e3, ?_, ?_⟩
      · rintro x hx ⟨a, rfl, ha⟩ (l | l)
        · exact e4 a (.inl (lt_v.1 l))
        · exact e4 a (.inr l)
      · rintro x hx ⟨a, rfl, ha⟩ l b hb l1 l2 kb
        exact e5 a hx.2.2.1 (v_le.1 l) b hb l1 l2 kb)
    _ ⟨β, β, fun _ d => d, rfl, g₀, fun x _ => hle x⟩ cov
  have m : ∀ i, (Z i).1 ∈ I B L D γ.1 := fun i => EI _ (.inr ⟨i, rfl⟩)
  refine ⟨fun i => ⟨F β' σ' τ' (Z i).1, F_ok g LB (m i).1 (m i).2.2.1 (m i).2.2.2.1⟩, ⟨fun i j => ?_, fun i j k => ?_, fun i j => ?_⟩,
    fun i => (g3 _ (m i)).trans_lt (hlt _), fun i l => Subtype.ext (F_low g (Z i).2 (lt_v.1 l))⟩
  · show (Z i).1 < (Z j).1 ↔ F β' σ' τ' (Z i).1 < F β' σ' τ' (Z j).1
    rw [← not_le, ← not_le, F_le g (m j).2.2 (m i).2.2]
  · exact F_PP g l0 d0 (m i).2.2 (m j).2.2 (m k).2.2
  · exact ⟨fun q => ((g4 _ (m i) _ (m j)).1 ⟨_, _, q⟩).2.2, fun q => ((g4 _ (m i) _ (m j)).2 ⟨_, _, q⟩).2.2⟩

/-- **The power of block `ζ` reaches everything iff `ζ` is a limit of arbitrarily long chains.** -/
theorem full_iff [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) {ζ : Ordinal.{0}} (ζ0 : 0 < ζ) :
    (∀ y, ok y → v ζ 0 ≤ y → Q R (v ζ 0) y) ↔ ∀ p < ζ, ∀ k, Chain R p ζ k :=
  ⟨fun hζ _ hp k => chain_of_full hS h hζ hp k, full_of_chain hS h ζ0⟩

/-! ### Losses at the marks -/

/-- A least block `ζ > 0` whose power reaches the mark of its own block, and it reaches nothing beyond it. -/
theorem loss_mark [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) (last : Bool) : ∃ ζ : Ordinal.{0}, 0 < ζ ∧ Q R (v ζ 0) (if last then n ζ else w ζ) ∧
    ∀ y, (if last then n ζ else w ζ) < y → ¬ Q R (v ζ 0) y := by
  let mk : Ordinal.{0} → Pt G := fun ζ => if last then n ζ else w ζ
  have okm : ∀ ζ, ok (mk ζ) := fun ζ => by cases last <;> trivial
  have lm : ∀ ζ, v ζ 0 < mk ζ := fun ζ => by cases last <;> simp [mk, lt_def]
  obtain ⟨μ, h1, h2⟩ := power_all hS h 0
  obtain ⟨ζ, ⟨k1, k2⟩, k3⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min {ζ | 0 < ζ ∧ Q R (v ζ 0) (mk ζ)} ⟨μ, h1, h2 _ (okm μ) (lm μ).le⟩
  refine ⟨ζ, k1, k2, fun y l k => ?_⟩
  have wm : w ζ ≤ mk ζ := by
    cases last
    · exact le_rfl
    · exact le_n.2 le_rfl
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := copy h k (E := {n 0, v ζ 0, w ζ, mk ζ}) (by simp) (by
    rintro _ (rfl | rfl | rfl | rfl); exacts [trivial, .inl rfl, trivial, okm ζ]) (by
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [(lt_v.2 k1).trans ((lm ζ).trans l), (lm ζ).trans l, wm.trans_lt l, l])
  have fn : f (n 0) = n 0 := f6 _ (by simp) (lt_v.2 k1)
  have h1 := (f3 (n 0) (by simp) (v ζ 0) (by simp) (v ζ 0) (by simp)).1 (.inl ⟨ζ, ⟨by simp, k1⟩, rfl, by simp⟩)
  rw [fn] at h1
  obtain ⟨a, ha⟩ := PP_p h1 (by simp)
  have a0 := h1.lt
  rw [ha, lt_v] at a0
  have aζ := f5 (v ζ 0) (by simp)
  rw [ha, lt_v] at aζ
  have h2 := (f3 (v ζ 0) (by simp) (w ζ) (by simp) (w ζ) (by simp)).1 (.inr (.inl ⟨_, rfl, rfl, rfl⟩))
  rw [ha] at h2; have h2 := PP_w h2
  have h3 : f (mk ζ) = mk a := by
    cases last
    · exact h2
    · have := (f3 (w ζ) (by simp) (n ζ) (by simp [mk]) (n ζ) (by simp [mk])).1 (.inr (.inr ⟨_, rfl, rfl, rfl⟩))
      rw [h2] at this; exact PP_n this
  have h4 := (f4 (v ζ 0) (by simp) (mk ζ) (by simp)).1 k2
  rw [ha, h3] at h4
  exact k3 a ⟨a0, h4⟩ aζ

/-- Some power reaches the first mark of its block and nothing beyond. -/
theorem loss_w [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) : ∃ ζ : Ordinal.{0}, 0 < ζ ∧ Q R (v ζ 0) (w ζ) ∧ ∀ y, w ζ < y → ¬ Q R (v ζ 0) y := by
  simpa using loss_mark hS h false
/-- Some power reaches the last mark of its block and nothing beyond. -/
theorem loss_n [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) : ∃ ζ : Ordinal.{0}, 0 < ζ ∧ Q R (v ζ 0) (n ζ) ∧ ∀ y, n ζ < y → ¬ Q R (v ζ 0) y := by
  simpa using loss_mark hS h true

end LogicUnity.CrossRepo.RoadFoothillBase.Lower
