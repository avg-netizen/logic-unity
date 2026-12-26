import LogicUnity.CrossRepo.RoadFoothillBaseCode

/-!
# The base with marks: a limit of powers with all smaller costs has the cost

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`Real c t`: for each way `s` of smaller value than `t`, with labels below `c`, the block `c` is a limit of blocks `c'` with `Real c' s`. This
does not speak of `≤₁`, except through the well-formedness of ways.
* `real_reach`: **if `Real c t`, then the power of block `c` reaches the end of a way `t`.**
* `full_of_real`: if `Real c t` for all ways `t` with labels below `c`, the power of block `c` reaches everything.
-/

set_option linter.unusedSectionVars false

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov

open Jump (ResP Cp)
open Region (bot_iff)
open Pt Ordinal

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}
  {Λ : Ordinal.{0}} {rk : G → Ordinal.{0}}

inductive Real (S : G → G → Prop) (Λ : Ordinal.{0}) (rk : G → Ordinal.{0}) : Ordinal.{0} → Nm G → Prop
  | mk {c t} (f : Nm G → Ordinal.{0} → Ordinal.{0}) (h : ∀ s, Wf S Λ rk s → Lab s c → V Λ rk s < V Λ rk t → ∀ p < c, p < f s p ∧ f s p < c ∧ Lab s (f s p))
      (r : ∀ s, Wf S Λ rk s → Lab s c → V Λ rk s < V Λ rk t → ∀ p < c, Real S Λ rk (f s p) s) : Real S Λ rk c t

theorem Real.inv {c t} (h : Real S Λ rk c t) {s : Nm G} (h1 : Wf S Λ rk s) (h2 : Lab s c) (h3 : V Λ rk s < V Λ rk t) {p} (hp : p < c) :
    ∃ c', p < c' ∧ c' < c ∧ Lab s c' ∧ Real S Λ rk c' s := by
  cases h with
  | mk f h r =>
    have := h s h1 h2 h3 p hp
    exact ⟨_, this.1, this.2.1, this.2.2, r s h1 h2 h3 p hp⟩

theorem Real.intro {c t} (h : ∀ s, Wf S Λ rk s → Lab s c → V Λ rk s < V Λ rk t → ∀ p < c, ∃ c', p < c' ∧ c' < c ∧ Lab s c' ∧ Real S Λ rk c' s) :
    Real S Λ rk c t := by
  have : ∀ s p, ∃ c', Wf S Λ rk s → Lab s c → V Λ rk s < V Λ rk t → p < c → p < c' ∧ c' < c ∧ Lab s c' ∧ Real S Λ rk c' s := fun s p => by
    by_cases q : Wf S Λ rk s ∧ Lab s c ∧ V Λ rk s < V Λ rk t ∧ p < c
    · obtain ⟨c', hc⟩ := h s q.1 q.2.1 q.2.2.1 p q.2.2.2
      exact ⟨c', fun _ _ _ _ => hc⟩
    · exact ⟨0, fun a1 a2 a3 a4 => absurd ⟨a1, a2, a3, a4⟩ q⟩
  choose f hf using this
  exact .mk f (fun s a1 a2 a3 p a4 => ⟨(hf s p a1 a2 a3 a4).1, (hf s p a1 a2 a3 a4).2.1, (hf s p a1 a2 a3 a4).2.2.1⟩)
    fun s a1 a2 a3 p a4 => (hf s p a1 a2 a3 a4).2.2.2

/-- A finite picture in the order alone with a covering has an exact copy below the covering; further points can be added. -/
theorem low_exact [WellFoundedLT G] (hS : Gap S) {D : Set G} (fD : D.Finite) (d0 : ⊥ ∈ D) (K : G → Prop) (Kd : ∀ d d', K d' → d ≤ d' → K d) (hat : G → G)
    (hm : ∀ d ∈ D, ∀ d' ∈ D, K d' → d < d' → hat d < hat d') (hs : ∀ d ∈ D, ∀ d' ∈ D, K d' → S d d' → S (hat d) (hat d')) (_hb : K ⊥ → hat ⊥ = ⊥) :
    ∃ t : G → G, t ⊥ = ⊥ ∧ (∀ d ∈ D, ∀ d' ∈ D, d < d' → t d < t d') ∧ (∀ d ∈ D, ∀ d' ∈ D, K d' → (S (t d) (t d') ↔ S d d')) ∧ ∀ d ∈ D, K d → t d ≤ hat d := by
  classical
  let ι := {d : G // d ∈ D ∧ K d}
  haveI : Finite ι := (fD.subset (s := D) (t := {d | d ∈ D ∧ K d}) fun d hd => hd.1).to_subtype
  have rS := RoadFoothillsMinimal.laws_of hS.res (Subtype.val : ι → G) fun _ _ l => l
  obtain ⟨f, hf, fle, fS⟩ := RoadFoothillsMinimal.exact (P := fun _ _ _ => False) (R := S) rS (fun _ => True) hS.res {f | StrictMono f} (fun f hf => hf)
    (fun _ _ _ _ _ _ => trivial) (fun f hf p y _ py w w1 _ w2 w3 => by
      have hf : StrictMono f := hf
      refine ⟨fun z => if z < y then w z else f z, fun a b hab => ?_, fun z hz => by simp [hz], fun z hz _ => by simp [not_lt.2 hz], fun z => ?_⟩
      · by_cases hb : b < y
        · simp only [hb, hab.trans hb, if_true]; exact (w1 a (hab.trans hb) b hb).1 (hf hab)
        · by_cases ha : a < y
          · simp only [ha, hb, if_true, if_false]; exact (w2 a ha).trans (hf (py.trans_le (not_lt.1 hb)))
          · simp only [ha, hb, if_false]; exact hf hab
      · by_cases hz : z < y
        · simp only [hz, if_true]
          rcases lt_or_ge z p with zp | pz
          · exact (w3 z zp).le
          · exact (w2 z hz).le.trans (hf.monotone pz)
        · simp [hz])
    (fun i => hat i.1) (fun i j l => hm _ i.2.1 _ j.2.1 j.2.2 l) (fun i j k => hs _ i.2.1 _ j.2.1 j.2.2 k)
  have hf : StrictMono f := hf
  obtain ⟨d₀, hd₀⟩ := (Set.finite_range f).bddAbove
  have hd₀ : ∀ i, f i ≤ d₀ := fun i => hd₀ ⟨i, rfl⟩
  let ι' := {d : G // d ∈ D}
  haveI : Finite ι' := fD.to_subtype
  obtain ⟨f', g1, g2, -⟩ := hS.all (ι := ι') (RoadFoothillsMinimal.laws_of hS.res (Subtype.val : ι' → G) fun _ _ l => l) d₀
  let t : G → G := fun d => if d = ⊥ then ⊥ else if hd : d ∈ D ∧ K d then f ⟨d, hd⟩ else if hd : d ∈ D then f' ⟨d, hd⟩ else d
  have t0 : t ⊥ = ⊥ := if_pos rfl
  have t1 : ∀ d (hd : d ∈ D ∧ K d), d ≠ ⊥ → t d = f ⟨d, hd⟩ := fun d hd nd => by simp only [t, if_neg nd, dif_pos hd]
  have t2 : ∀ d (hd : d ∈ D), ¬ K d → d ≠ ⊥ → t d = f' ⟨d, hd⟩ := fun d hd nk nd => by
    simp only [t, if_neg nd, dif_neg (fun q : d ∈ D ∧ K d => nk q.2), dif_pos hd]
  have pos : ∀ d ∈ D, d ≠ ⊥ → ⊥ < t d := fun d hd nd => by
    by_cases k : K d
    · rw [t1 d ⟨hd, k⟩ nd]
      exact bot_le.trans_lt (hf (show (⟨⊥, d0, Kd _ _ k bot_le⟩ : ι) < ⟨d, hd, k⟩ from bot_lt_iff_ne_bot.2 nd))
    · rw [t2 d hd k nd]; exact bot_le.trans_lt (g2 _)
  refine ⟨t, t0, fun d hd d' hd' l => ?_, fun d hd d' hd' k => ?_, fun d hd k => ?_⟩
  · have nd' : d' ≠ ⊥ := (bot_le.trans_lt l).ne'
    by_cases nd : d = ⊥
    · subst nd; rw [t0]; exact pos d' hd' nd'
    by_cases k' : K d'
    · have k := Kd _ _ k' l.le
      rw [t1 d ⟨hd, k⟩ nd, t1 d' ⟨hd', k'⟩ nd']; exact hf l
    · rw [t2 d' hd' k' nd']
      by_cases k : K d
      · rw [t1 d ⟨hd, k⟩ nd]; exact (hd₀ _).trans_lt (g2 _)
      · rw [t2 d hd k nd]; exact g1 l
  · by_cases nd : d = ⊥
    · subst nd
      rw [t0, bot_iff hS.res, bot_iff hS.res]
      exact ⟨fun q => by by_contra nd'; exact (pos d' hd' nd').ne' q, fun q => by rw [q, t0]⟩
    by_cases nd' : d' = ⊥
    · subst nd'
      rw [t0]
      exact iff_of_false (fun q => (pos d hd nd).not_ge (Region.le hS.res q)) fun q => nd (le_bot_iff.1 (Region.le hS.res q))
    rcases lt_or_ge d' d with l | l
    · refine iff_of_false (fun q => ?_) fun q => l.not_ge (Region.le hS.res q)
      have : t d' < t d := by
        rw [t1 d' ⟨hd', k⟩ nd']
        by_cases kk : K d
        · rw [t1 d ⟨hd, kk⟩ nd]; exact hf l
        · rw [t2 d hd kk nd]; exact (hd₀ _).trans_lt (g2 _)
      exact this.not_ge (Region.le hS.res q)
    · rw [t1 d ⟨hd, Kd _ _ k l⟩ nd, t1 d' ⟨hd', k⟩ nd']; exact (fS _ _).symm
  · by_cases nd : d = ⊥
    · subst nd; rw [t0]; exact bot_le
    · rw [t1 d ⟨hd, k⟩ nd]; exact fle _

/-- If cofinally many powers below `c` reach the power of block `c`, it reaches everything. -/
theorem full_of_cofinal [WellFoundedLT G] (hS : Gap S) (h : ResP PM R) {c : Ordinal.{0}} (c0 : 0 < c)
    (H : ∀ p < c, ∃ c', p < c' ∧ c' < c ∧ Q R (v c' 0) (v c 0)) : ∀ y, ok y → v c 0 ≤ y → Q R (v c 0) y := by
  refine full_of_chain hS h c0 fun p hp k => ?_
  have : ∀ q, ∃ c', q < c → p ≤ q → q < c' ∧ c' < c ∧ Q R (v c' 0) (v c 0) := fun q => by
    by_cases hq : q < c
    · obtain ⟨c', hc⟩ := H q hq; exact ⟨c', fun _ _ => hc⟩
    · exact ⟨0, fun q' => absurd q' hq⟩
  choose nx hn using this
  let β : ℕ → Ordinal.{0} := fun i => nx^[i + 1] p
  have bs : ∀ i, β (i + 1) = nx (β i) := fun i => Function.iterate_succ_apply' nx (i + 1) p
  have key : ∀ i, p < β i ∧ β i < c ∧ Q R (v (β i) 0) (v c 0) := fun i => by
    induction i with
    | zero => exact hn p hp le_rfl
    | succ i ih => rw [bs]; have := hn _ ih.2.1 ih.1.le; exact ⟨ih.1.trans this.1, this.2⟩
  have mm : StrictMono β := strictMono_nat_of_lt_succ fun i => by rw [bs]; exact (hn _ (key i).2.1 (key i).1.le).1
  exact ⟨β, fun i _ => ⟨(key i).1, (key i).2.1⟩, fun i j l _ => mm l, fun i j l _ =>
    Q_mid h (key i).2.2 (q := n (β j)) trivial (v_le.2 (mm.monotone l)) (lt_v.2 (key j).2.1).le⟩

variable [WellFoundedLT G] [Small.{0} G]

/-- From `Real` to a way below `c`, if smaller ways are settled. -/
theorem alt (h : ResP PM R) (hS : Gap S) {c : Ordinal.{0}} (c0 : 0 < c) {t s : Nm G} (ht : Real S Λ rk c t) (hw : Wf S Λ rk s) (hl : Lab s c)
    (l : V Λ rk s < V Λ rk t) (IH : ∀ c' < c, 0 < c' → Lab s c' → Real S Λ rk c' s → ∃ y, Ev R c' y s ∧ Q R (v c' 0) y) {p : Ordinal.{0}} (hp : p < c) :
    (∃ c' y', p < c' ∧ c' < c ∧ Ev R c' y' s ∧ Q R (v c' 0) y' ∧ blk y' < c) ∨ ∀ y, ok y → v c 0 ≤ y → Q R (v c 0) y := by
  by_contra q
  push Not at q
  obtain ⟨q1, y, q2, q3, q4⟩ := q
  refine q4 (full_of_cofinal hS h c0 (fun p' hp' => ?_) y q2 q3)
  obtain ⟨c', a1, a2, a3, a4⟩ := ht.inv hw hl l (max_lt hp hp')
  obtain ⟨y', b1, b2⟩ := IH c' a2 (zero_le.trans_lt a1) a3 a4
  exact ⟨c', (le_max_right _ _).trans_lt a1, a2, Q_mid h b2 (.inl rfl) (v_le.2 a2.le) (v_le.2 (q1 c' y' ((le_max_left _ _).trans_lt a1) a2 b1 b2))⟩

/-- **A limit of powers that have all smaller costs has the cost.** -/
theorem real_reach (h : ResP PM R) (hS : Gap S) (N : Num Λ rk) : ∀ ν : Ordinal.{0}, ∀ t : Nm G, V Λ rk t = ν → ∀ c, 0 < c → c ≤ Λ → Wf S Λ rk t → Lab t c →
    Real S Λ rk c t → ∃ y, Ev R c y t ∧ Q R (v c 0) y := by
  classical
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
  rintro t rfl c c0 cΛ hw hl hr
  by_cases t0 : V Λ rk t = 0
  · cases t with
    | o => exact ⟨_, rfl, Q_refl h (.inl rfl)⟩
    | pos t π => exact absurd t0 (zero_le.trans_lt (lt_step _ _)).ne'
    | ext t r => exact absurd t0 (zero_le.trans_lt (lt_step _ _)).ne'
  have suc : ∀ p < c, Order.succ p < c := fun p hp => by
    obtain ⟨c', a1, a2, -⟩ := hr.inv (s := .o) trivial trivial (pos_iff_ne_zero.2 t0) hp
    exact (Order.succ_le_of_lt a1).trans_lt a2
  obtain ⟨y, hy, ymin⟩ := (wellFounded_lt (α := Pt G)).has_min {y | Ev R c y t} (exists_ev hS h t c hl)
  have hy : Ev R c y t := hy
  refine ⟨y, hy, ?_⟩
  by_contra ny
  obtain ⟨u, ⟨u1, u2, u3⟩, umin⟩ := (wellFounded_lt (α := Pt G)).has_min {u | ok u ∧ v c 0 ≤ u ∧ ¬ Q R (v c 0) u} ⟨y, hy.ok, v_le.2 hy.le, ny⟩
  have uy : u ≤ y := not_lt.1 (umin y ⟨hy.ok, v_le.2 hy.le, ny⟩)
  have cu : v c 0 < u := lt_of_le_of_ne u2 fun e => u3 (e ▸ Q_refl h (.inl rfl))
  have first : ∀ q, ok q → v c 0 ≤ q → q < u → Q R (v c 0) q := fun q a1 a2 a3 => by
    by_contra k; exact umin q ⟨a1, a2, k⟩ a3
  refine u3 (reach_of_cover hS h c0 u1 cu first ?_)
  intro γ okγ cγ γu B L D fB fL fD LB l0 d0 hγ cB Bγ b₀ b2 b3
  -- the labels `≥ c` go down
  let cnt : Ordinal.{0} → ℕ := fun r => (fL.toFinset.filter fun t => c ≤ t ∧ t < r).card
  have cntm : ∀ r ∈ L, c ≤ r → ∀ t, r < t → cnt r < cnt t := fun r hr hζ t l =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.trans l⟩).2 ⟨r, by simp [hr, hζ, l], by simp⟩)
  let σ : Ordinal.{0} → Ordinal.{0} := fun r => if c ≤ r then Order.succ^[cnt r + 1] b₀ else r
  have it : ∀ k : ℕ, Order.succ^[k] b₀ < c := fun k => by
    induction k with
    | zero => exact b2
    | succ k ih => rw [Function.iterate_succ_apply']; exact suc _ ih
  have itm : StrictMono fun k : ℕ => Order.succ^[k] b₀ := strictMono_nat_of_lt_succ fun k => by
    rw [Function.iterate_succ_apply']; exact Order.lt_succ _
  have σh : ∀ r, c ≤ r → σ r = Order.succ^[cnt r + 1] b₀ := fun r hr => if_pos hr
  have σl : ∀ r, r < c → σ r = r := fun r hr => if_neg (not_le.2 hr)
  have σc : ∀ r, σ r < c := fun r => by
    rcases lt_or_ge r c with l | l
    · rw [σl r l]; exact l
    · rw [σh r l]; exact it _
  have X : Dat Λ B L D σ :=
    { fB := fB, fL := fL, fD := fD, LB := LB, l0 := l0, d0 := d0
      s0 := σl 0 c0
      sm := fun r hr t ht l => by
        rcases lt_or_ge t c with l1 | l1
        · rw [σl r (l.trans l1), σl t l1]; exact l
        · rcases lt_or_ge r c with l2 | l2
          · rw [σl r l2, σh t l1]
            exact (b3 r (LB hr) l2).trans_lt (itm (Nat.succ_pos _))
          · rw [σh r l2, σh t l1]; exact itm (Nat.succ_lt_succ (cntm r hr l2 t l))
      sle := fun r _ => by
        rcases lt_or_ge r c with l | l
        · exact (σl r l).le
        · exact (σc r).le.trans l
      sΛ := fun r _ => (σc r).trans_le cΛ }
  obtain ⟨p, p1, p2, p3⟩ := bound fL σ (fun r _ => σc r) b₀ b2
  obtain ⟨t', y1, w', l', e', r', -, -, -, dec⟩ := code h hS N X γ hγ _ c cB cγ le_rfl
  have y1u : y1 < u := by
    by_contra q
    exact u3 (Q_mid h (r' c (first γ okγ cγ γu)) u1 u2 (not_lt.1 q))
  have small : V Λ rk t' < V Λ rk t := by
    by_contra q
    obtain ⟨y2, a1, a2, -⟩ := (mn h hS N _ t le_rfl hw).1 t' w' c y1 hl e' (not_lt.1 q)
    exact ymin y2 a1 (a2.trans_lt (y1u.trans_le uy))
  rcases alt h hS c0 hr w' (l' c fun r _ => σc r) small (fun c' hc' c0' hl' hr' => ih _ small t' rfl c' c0' (hc'.le.trans cΛ) w' hl' hr') p2 with q | q
  swap
  · exact absurd (q u u1 u2) u3
  obtain ⟨c', y', a1, a2, a3, a4, a5⟩ := q
  have σc' : ∀ r ∈ L, σ r < c' := fun r hr => (p3 r hr).trans_lt a1
  obtain ⟨β, η, M⟩ := dec c' y' σc' a3
  have βge : ∀ a ∈ B, c ≤ a → c' ≤ β a := fun a ha q => by
    rcases q.eq_or_lt with rfl | q
    · exact M.b0.ge
    · exact M.b0 ▸ (M.bm c cB a ha le_rfl q (Bγ a ha)).le
  have βlt : ∀ a ∈ B, c ≤ a → β a < c := fun a ha q => by
    have := M.le (v a 0) ⟨.inl rfl, Bγ a ha, ha, l0, d0⟩ (v_le.2 q)
    exact lt_of_le_of_lt (by simpa [F] using blk_le this) a5
  -- exact places in the first gaps
  have exτ : ∀ a, ∃ τ : G → G, a ∈ B → c ≤ a → τ ⊥ = ⊥ ∧ (∀ d ∈ D, ∀ d' ∈ D, d < d' → τ d < τ d') ∧
      (∀ d ∈ D, ∀ d' ∈ D, z a 0 d' ≤ γ → (S (τ d) (τ d') ↔ S d d')) ∧ ∀ d ∈ D, z a 0 d ≤ γ → τ d ≤ η a d := fun a => by
    by_cases q : a ∈ B ∧ c ≤ a
    · obtain ⟨τ, hτ⟩ := low_exact hS fD d0 (fun d => z a 0 d ≤ γ) (fun d d' k l => le_trans (le_def.2 (by simpa using l)) k) (η a)
        (fun d hd d' hd' k l => M.hm a q.1 q.2 d hd d' hd' k l) (fun d hd d' hd' k l => M.hs a q.1 q.2 d hd d' hd' k l) (M.h0 a q.1 q.2)
      exact ⟨τ, fun _ _ => hτ⟩
    · exact ⟨id, fun q1 q2 => absurd ⟨q1, q2⟩ q⟩
  choose τ hτ using exτ
  let β' : Ordinal.{0} → Ordinal.{0} := fun a => if c ≤ a then β a else a
  let τ' : Ordinal.{0} → G → G := fun a => if c ≤ a then τ a else id
  have β1 : ∀ a, c ≤ a → β' a = β a := fun a ha => if_pos ha
  have β2 : ∀ a, a < c → β' a = a := fun a ha => if_neg (not_le.2 ha)
  have τ1 : ∀ a, c ≤ a → τ' a = τ a := fun a ha => if_pos ha
  have τ2 : ∀ a, a < c → τ' a = id := fun a ha => if_neg (not_le.2 ha)
  have g : Good S B L D γ c b₀ β' σ τ' :=
    { bm := fun a ha b hb l => by
        rcases lt_or_ge b c with q | q
        · rw [β2 a (l.trans q), β2 b q]; exact l
        · rcases lt_or_ge a c with q' | q'
          · rw [β2 a q', β1 b q]; exact ((b3 a ha q').trans p1).trans_lt (a1.trans_le (βge b hb q))
          · rw [β1 a q', β1 b q]; exact M.bm a ha b hb q' l (Bγ b hb)
      sm := X.sm
      s0 := X.s0
      sb := fun r hr => by
        rcases lt_or_ge r c with q | q
        · rw [β2 r q, σl r q]
        · rw [β1 r q]; exact (σc' r hr).le.trans (βge r (LB hr) q)
      bl := β2
      sl := σl
      tl := fun a ha d => by rw [τ2 a ha]; rfl
      bh := fun a ha q => by rw [β1 a q]; exact p1.trans_lt (a1.trans_le (βge a ha q))
      t0 := fun a ha => by
        rcases lt_or_ge a c with q | q
        · rw [τ2 a q]; rfl
        · rw [τ1 a q]; exact (hτ a ha q).1
      tm := fun a ha => by
        rcases lt_or_ge a c with q | q
        · rw [τ2 a q]; exact fun _ _ _ _ l => l
        · rw [τ1 a q]; exact (hτ a ha q).2.1
      te := fun a ha => by
        rcases lt_or_ge a c with q | q
        · rw [τ2 a q]; exact fun _ _ _ _ _ => Iff.rfl
        · rw [τ1 a q]; exact (hτ a ha q).2.2.1 }
  refine ⟨β', σ, τ', g, fun a ha => ?_, fun a ha q y2 hy2 k => ?_⟩
  · rcases lt_or_ge a c with q | q
    · rw [β2 a q]; exact q
    · rw [β1 a q]; exact βlt a ha q
  · have aby : a ≤ blk y2 := v_le.1 (Q_le h k)
    have cby := q.trans aby
    have ok2 := F_ok g LB hy2.1 hy2.2.2.1 hy2.2.2.2.1
    have le2 : F β' σ τ' y2 ≤ F β σ η y2 := by
      cases y2 with
      | z b x d =>
        by_cases hx : x = 0
        · subst hx
          simp only [F, β1 b cby, τ1 b cby, X.s0, if_true]
          exact le_def.2 (by simpa using (hτ b hy2.2.2.1 cby).2.2.2 d hy2.2.2.2.2 hy2.2.1)
        · simp only [F, β1 b cby, if_neg hx]; exact le_rfl
      | v b x => simp only [F, β1 b cby]; exact le_rfl
      | w b => simp only [F, β1 b cby]; exact le_rfl
      | n b => simp only [F, β1 b cby]; exact le_rfl
    have ge2 : v (β' a) 0 ≤ F β' σ τ' y2 := v_le.2 (by rw [blk_F]; exact (mono_le g.bm ha hy2.2.2.1).2 aby)
    rcases q.eq_or_lt with rfl | q'
    · refine Q_mid h (r := y') ?_ ok2 ge2 (le2.trans (M.le y2 hy2 (v_le.2 aby)))
      rw [β1 c le_rfl, M.b0]; exact a4
    · refine Q_mid h (r := F β σ η y2) ?_ ok2 ge2 le2
      rw [β1 a q]; exact M.q a ha q' y2 hy2 (v_le.2 aby) k

/-- Ways for chains. -/
def ch : ℕ → Nm G
  | 0 => .pos .o .e
  | k + 1 => .ext .o (ch k)

theorem ch_wf (N : Num Λ rk) : ∀ k, Wf S Λ rk (ch k)
  | 0 => ⟨trivial, trivial, zero_le.trans_lt N.g3, trivial⟩
  | k + 1 => ⟨trivial, ch_wf N k⟩

theorem ch_lab (c : Ordinal.{0}) : ∀ k, Lab (ch k : Nm G) c
  | 0 => ⟨trivial, fun _ e => by cases e⟩
  | k + 1 => ⟨trivial, ch_lab c k⟩

theorem ch_V (N : Num Λ rk) (k : ℕ) : ∃ e, V Λ rk (ch k : Nm G) = ω ^ e ∧ e < V Λ rk (ch k : Nm G) ∧ Λ + Λ + 1 ≤ V Λ rk (ch k : Nm G) := by
  have z : V Λ rk (.o : Nm G) = 0 := rfl
  have pr : ∀ {a b c : Ordinal.{0}}, a < ω ^ c → b < ω ^ c → a + b < ω ^ c := fun h1 h2 => isPrincipal_add_omega0_opow _ h1 h2
  have g3 := N.g3
  have a0 : Λ < ω ^ (Λ + Λ) := (right_le_opow _ one_lt_omega0).trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 g3)
  have a1 : (1 : Ordinal.{0}) < ω ^ (Λ + Λ) := one_lt_opow.2 ⟨one_lt_omega0, (zero_le.trans_lt g3).ne'⟩
  induction k with
  | zero =>
    have e : V Λ rk (ch 0 : Nm G) = ω ^ (Λ + Λ) := by show V Λ rk (.o : Nm G) + ω ^ (Λ + Λ) = _; rw [z, zero_add]
    exact ⟨_, e, by rw [e]; exact pr a0 a0, by rw [e]; exact (pr (pr a0 a0) a1).le⟩
  | succ k ih =>
    obtain ⟨e, h1, h2, h3⟩ := ih
    have e' : V Λ rk (ch (k + 1) : Nm G) = ω ^ (Λ + Λ + 1 + V Λ rk (ch k : Nm G)) := by
      show V Λ rk (.o : Nm G) + ω ^ (Λ + Λ + 1 + V Λ rk (ch k)) = _; rw [z, zero_add]
    have l : V Λ rk (ch k : Nm G) < ω ^ V Λ rk (ch k : Nm G) := by
      conv_lhs => rw [h1]
      exact (opow_lt_opow_iff_right one_lt_omega0).2 h2
    have m : Λ + Λ + 1 + V Λ rk (ch k : Nm G) < V Λ rk (ch (k + 1) : Nm G) := by
      rw [e']; exact (pr (h3.trans_lt l) l).trans_le (opow_le_opow_right omega0_pos le_add_self)
    exact ⟨_, e', m, le_self_add.trans m.le⟩

theorem ch_lt (N : Num Λ rk) (k : ℕ) : V Λ rk (ch k : Nm G) < V Λ rk (ch (k + 1) : Nm G) := by
  obtain ⟨e, h1, h2, h3⟩ := ch_V N (k + 1)
  have : V Λ rk (ch (k + 1) : Nm G) = V Λ rk (.o : Nm G) + ω ^ (Λ + Λ + 1 + V Λ rk (ch k : Nm G)) := rfl
  rw [show V Λ rk (.o : Nm G) = 0 from rfl, zero_add] at this
  have e' : e = Λ + Λ + 1 + V Λ rk (ch k : Nm G) := (opow_right_inj one_lt_omega0).1 (h1.symm.trans this)
  exact (le_add_self.trans e'.ge).trans_lt h2

theorem ch_chain (h : ResP PM R) : ∀ (k : ℕ) (c : Ordinal.{0}) (y : Pt G), Ev R c y (ch k) → Q R (v c 0) y → ∃ β : ℕ → Ordinal.{0}, β 0 = c ∧ StrictMono β ∧
    (∀ i ≤ k, ∀ j ≤ k, i ≤ j → Q R (v (β i) 0) (n (β j))) ∧ y = n (β k)
  | 0, c, y, hy, k => by
    obtain ⟨y0, rfl, rfl, -⟩ := hy
    refine ⟨fun i => c + i, by simp, fun i j l => (add_lt_add_iff_left c).2 (by exact_mod_cast l), fun i hi j hj _ => ?_, by simp [pt]⟩
    obtain rfl := Nat.le_zero.1 hi; obtain rfl := Nat.le_zero.1 hj
    simpa [pt] using k
  | k + 1, c, y, hy, q => by
    obtain ⟨y0, b, rfl, l, hy, q'⟩ := hy
    obtain ⟨β, e, m, a, rfl⟩ := ch_chain h k b y hy q'
    have m' : StrictMono fun i : ℕ => (Nat.casesOn i c β : Ordinal.{0}) := strictMono_nat_of_lt_succ fun i => by
      cases i with
      | zero => show c < β 0; rw [e]; exact l
      | succ i => exact m (Nat.lt_succ_self i)
    refine ⟨fun i => Nat.casesOn i c β, rfl, m', fun i hi j hj ij => ?_, rfl⟩
    cases i with
    | zero =>
      refine Q_mid h q (q := n _) trivial (v_le.2 (m'.monotone (Nat.zero_le j))) (le_n.2 (m'.monotone hj))
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact a i (by omega) j (by omega) (by omega)

/-- **A power that has all costs with labels below it reaches everything.** -/
theorem full_of_real (h : ResP PM R) (hS : Gap S) (N : Num Λ rk) {c : Ordinal.{0}} (c0 : 0 < c) (cΛ : c ≤ Λ)
    (H : ∀ t, Wf S Λ rk t → Lab t c → Real S Λ rk c t) : ∀ y, ok y → v c 0 ≤ y → Q R (v c 0) y := by
  by_contra q
  refine q (full_of_chain hS h c0 fun p hp k => ?_)
  rcases alt h hS c0 (H _ (ch_wf N (k + 1)) (ch_lab c _)) (ch_wf N k) (ch_lab c k) (ch_lt N k)
    (fun c' hc c0' hl hr => real_reach h hS N _ _ rfl c' c0' (hc.le.trans cΛ) (ch_wf N k) hl hr) hp with ⟨c', y', a1, a2, a3, a4, a5⟩ | q'
  · obtain ⟨β, e, m, a, rfl⟩ := ch_chain h k c' y' a3 a4
    exact ⟨β, fun i hi => ⟨a1.trans_le (e ▸ m.monotone (Nat.zero_le i)), (m.monotone hi.le).trans_lt a5⟩, fun i j l _ => m l,
      fun i j l hj => a i (l.trans hj.le) j hj.le l⟩
  · exact absurd q' q

end LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov
