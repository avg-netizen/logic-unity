import LogicUnity.CrossRepo.RoadCrossRootMainTrackResCommon

/-!
# Chains of points in the relation R₁ below C

* `Starts x`: x is the first point of an infinite chain x = c₀ < c₁ < … with cᵢ ≤₁ cⱼ for i ≤ j. `first` is the least
  such ordinal, `base` and `top` are the first pair in the relation R₂: both
  are least (`top_le`, `base_le`).
* `mark n` = first·(n+1). `mark_one`: mark n ≤₁ b iff b ≤ top, for b from mark n on. So the marks are a chain.
* `block_iff`: between two marks the relation R₁ is that of the ordinals below `first`.
* `inner_free`: a point between two marks is not ≤₁ any point from the next mark on.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal

namespace Chain

theorem zero_or (x : Ordinal.{0}) : 0 < x ∨ x = 0 := by
  rcases eq_or_ne x 0 with h|h
  · exact Or.inr h
  · exact Or.inl (pos_iff_ne_zero.mpr h)

/-! ### Infinite chains and arbitrarily long finite chains -/

/-- The point starts an infinite chain in the relation R₁. -/
def Starts (x : Ordinal.{0}) : Prop :=
  ∃ c : ℕ → Ordinal.{0}, StrictMono c ∧ c 0 = x ∧ ∀ i j, i ≤ j → R1 (c i) (c j)

theorem Starts.cons {z x : Ordinal.{0}} (h : Starts x) (l : z < x) (r : R1 z x) : Starts z := by
  obtain ⟨c,m,rfl,k⟩ := h
  refine ⟨fun n => Nat.casesOn n z c,?_,rfl,?_⟩
  · refine strictMono_nat_of_lt_succ fun n => ?_
    cases n with
    | zero => exact l
    | succ n => exact m (Nat.lt_succ_self n)
  · intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => exact R1_refl z
      | succ j => exact R1_trans r (k 0 j (Nat.zero_le _))
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact k i j (by omega)

/-- Below the first point of a pair in the relation R₂ there are, as high as one likes, points in the relation R₁
to it. -/
theorem linked {a b : Ordinal.{0}} (l : a < b) (h : R2 a b) (ξ : Ordinal.{0}) (hξ : ξ < a) :
    ∃ c, ξ < c ∧ c < a ∧ R1 c a := by
  obtain ⟨f,k,u,v⟩ := R2_copy h {a} (by intro z m; rw [Finset.mem_singleton.mp m]; exact l) ξ hξ
  have m := Finset.mem_singleton_self a
  exact ⟨f a,u a m le_rfl,k.1 a m,v a m le_rfl (R2_R1 h)⟩

theorem chain_linked {a b c : Ordinal.{0}} (l : a < b) (h : R2 a b) (hc : c < a) (r : R1 c a) :
    ∃ g : ℕ → Ordinal.{0}, StrictMono g ∧ g 0 = c ∧ (∀ i j, i ≤ j → R1 (g i) (g j)) ∧ ∀ i, g i < a := by
  choose! g g₁ g₂ g₃ using linked l h
  have s (n : ℕ) : g^[n] c < a ∧ R1 (g^[n] c) a := by
    induction n with
    | zero => exact ⟨hc,r⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨g₂ _ ih.1,g₃ _ ih.1⟩
  have m : StrictMono fun n => g^[n] c := strictMono_nat_of_lt_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact g₁ _ (s n).1
  exact ⟨fun n => g^[n] c,m,rfl,fun i j hij => R1_between (s i).2 (m.monotone hij) (s j).1.le,fun i => (s i).1⟩

theorem starts_below {a b : Ordinal.{0}} (l : a < b) (h : R2 a b) (ξ : Ordinal.{0}) (hξ : ξ < a) :
    ∃ c, ξ < c ∧ c < a ∧ Starts c := by
  obtain ⟨c,u,v,r⟩ := linked l h ξ hξ
  exact ⟨c,u,v,(chain_linked l h v r).elim fun g k => ⟨g,k.1,k.2.1,k.2.2.1⟩⟩

/-- Below μ there are, as high as one likes, chains in the relation r of every finite length. -/
def FullIn (r : Ordinal.{0} → Ordinal.{0} → Prop) (μ : Ordinal.{0}) : Prop :=
  ∀ (n : ℕ), ∀ ξ < μ, ∃ Y : Finset Ordinal.{0}, Y.card = n ∧
    (∀ y ∈ Y, ξ < y ∧ y < μ) ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≤ y → r x y

/-- The same for R₁. -/
abbrev Full (μ : Ordinal.{0}) : Prop := FullIn R1 μ

theorem Starts.full {x : Ordinal.{0}} (h : Starts x) : Full x := by
  obtain ⟨c,m,rfl,k⟩ := h
  intro n ξ hξ
  let F := (Finset.range n).image c
  have hF : ∀ z ∈ F, z < c n ∧ c 0 ≤ z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨m (Finset.mem_range.mp hi),m.monotone (Nat.zero_le _)⟩
  obtain ⟨f,p,q⟩ := R1_copy (k 0 n (Nat.zero_le _)) F (fun z hz => (hF z hz).1) ξ hξ
  have inj : Set.InjOn f F := by
    intro x hx y hy e
    rcases lt_trichotomy x y with l|l|l
    · exact absurd e (p.2.2.1 x hx y hy l).ne
    · exact l
    · exact absurd e (p.2.2.1 y hy x hx l).ne'
  refine ⟨F.image f,?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn inj,Finset.card_image_of_injective _ m.injective,Finset.card_range]
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨q z hz (hF z hz).2,p.1 z hz⟩
  · intro x hx y hy l
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have zw : z ≤ w := by
      by_contra t
      exact absurd (p.2.2.1 w hw z hz (not_le.mp t)) (not_lt.mpr l)
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hw
    exact p.2.2.2.1 _ hz _ hw (k i j (m.le_iff_le.mp zw))

theorem Full.limit {μ d : Ordinal.{0}} (h : Full μ) (l : d < μ) : d + 1 < μ := by
  obtain ⟨Y,c,b,-⟩ := h 1 d l
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [c]; exact Nat.one_pos)
  exact (Order.add_one_le_of_lt (b y hy).1).trans_lt (b y hy).2

/-- No pair of different points below b is in the relation R₂. -/
def NoTwo (b : Ordinal.{0}) : Prop := ∀ x y, x < y → y < b → ¬ R2 x y

theorem NoTwo.mono {a b : Ordinal.{0}} (h : NoTwo b) (l : a ≤ b) : NoTwo a := fun x y k m => h x y k (m.trans_le l)

theorem R1_of_copies {a b : Ordinal.{0}} (l : a ≤ b)
    (h : ∀ F : Finset Ordinal.{0}, (∀ z ∈ F, z < b) → ∃ f, CoveringCopy R1 R2 F f a) : R1 a b :=
  (R1_iff a b).mpr ⟨l,fun F hF => (h F hF).elim fun f k => ⟨f,k.prefix l⟩⟩

/-- Long chains below μ replace any finite set above μ, if no pair in the relation R₂ goes across μ, and if the chains
are chains in the relation R₂ as soon as such a pair occurs above μ. -/
theorem FullIn.one {r : Ordinal.{0} → Ordinal.{0} → Prop} {μ b : Ordinal.{0}} (h : FullIn r μ) (p : 0 < μ) (l : μ ≤ b)
    (hr : ∀ x y, r x y → R1 x y) (cross : ∀ z < μ, ∀ w < b, μ ≤ w → ¬ R2 z w)
    (t : ∀ z w, μ ≤ z → z < w → w < b → R2 z w → ∀ x y, r x y → R2 x y) : R1 μ b := by
  classical
  refine R1_of_copies l fun F hF => ?_
  let L := F.filter (· < μ)
  let U := F.filter (μ ≤ ·)
  have hξ : L.sup id < μ := (Finset.sup_lt_iff p).mpr fun z hz => (Finset.mem_filter.mp hz).2
  obtain ⟨Y,cY,bY,rY⟩ := h U.card _ hξ
  let e : U ≃o Y := (U.orderIsoOfFin rfl).symm.trans (Y.orderIsoOfFin cY)
  let f : Ordinal.{0} → Ordinal.{0} := fun z => if m : z ∈ U then (e ⟨z,m⟩).val else z
  have up {z} (m : z ∈ U) : f z = (e ⟨z,m⟩).val := dif_pos m
  have inU {z} (hz : z ∈ F) (k : μ ≤ z) : z ∈ U := Finset.mem_filter.mpr ⟨hz,k⟩
  have low {z} (k : z < μ) : f z = z := dif_neg fun m => absurd (Finset.mem_filter.mp m).2 (not_le.mpr k)
  have big {z} (hz : z ∈ F) (k : μ ≤ z) : L.sup id < f z ∧ f z < μ := by
    rw [up (inU hz k)]; exact bY _ (e _).property
  have below {z} (hz : z ∈ F) (k : z < μ) : z ≤ L.sup id := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hz,k⟩)
  have one : ∀ z ∈ F, ∀ w ∈ F, R1 z w → R1 (f z) (f w) := by
    intro z hz w hw r
    have zw := R1_le r
    rcases lt_or_ge z μ with kz|kz
    · rcases lt_or_ge w μ with kw|kw
      · rwa [low kz,low kw]
      · rw [low kz]
        exact R1_between r ((below hz kz).trans (big hw kw).1.le) ((big hw kw).2.le.trans kw)
    · have kw := kz.trans zw
      rw [up (inU hz kz),up (inU hw kw)]
      exact hr _ _ (rY _ (e _).property _ (e _).property (e.monotone zw))
  refine ⟨f,?_,fun z _ k => low k,?_,one,?_⟩
  · intro z hz
    rcases lt_or_ge z μ with k|k
    · rwa [low k]
    · exact (big hz k).2
  · intro z hz w hw zw
    rcases lt_or_ge z μ with kz|kz
    · rcases lt_or_ge w μ with kw|kw
      · rwa [low kz,low kw]
      · rw [low kz]; exact (below hz kz).trans_lt (big hw kw).1
    · have kw := kz.trans zw.le
      rw [up (inU hz kz),up (inU hw kw)]
      exact e.strictMono zw
  · intro z hz w hw r
    rcases (R2_le r).lt_or_eq with k|rfl
    · rcases lt_or_ge z μ with kz|kz
      · rcases lt_or_ge w μ with kw|kw
        · rwa [low kz,low kw]
        · exact (cross z kz w (hF w hw) kw r).elim
      · have kw := kz.trans k.le
        rw [up (inU hz kz),up (inU hw kw)]
        exact t z w kz k (hF w hw) r _ _ (rY _ (e _).property _ (e _).property (e.monotone k.le))
    · exact R2_refl _

theorem Full.one {μ b : Ordinal.{0}} (h : Full μ) (p : 0 < μ) (l : μ ≤ b) (t : NoTwo b) : R1 μ b :=
  FullIn.one h p l (fun _ _ => id) (fun z hz w hw k => t z w (hz.trans_le k) hw)
    fun z w _ k hw r => (t z w k hw r).elim

theorem R1_limit {a b : Ordinal.{0}} (l : a < b) (lim : ∀ d < b, d + 1 < b)
    (h : ∀ c < b, a ≤ c → R1 a c) : R1 a b := by
  refine R1_of_copies l.le fun F hF => ?_
  have p : 0 < b := (bot_le : (0 : Ordinal.{0}) ≤ a).trans_lt l
  have s : F.sup id < b := (Finset.sup_lt_iff p).mpr hF
  refine R1_copy' (h (max a (F.sup id + 1)) (max_lt l (lim _ s)) (le_max_left _ _)) F fun z hz => ?_
  exact (Order.lt_add_one_iff.mpr (Finset.le_sup (f := id) hz)).trans_le (le_max_right _ _)

/-! ### The first pair in the relation R₂, and the first infinite chain -/

/-- The least ordinal that is the upper point of a pair in the relation R₂. -/
noncomputable def top : Ordinal.{0} := sInf {y | ∃ x < y, R2 x y}

theorem top_mem : ∃ x < top, R2 x top :=
  csInf_mem (s := {y : Ordinal.{0} | ∃ x < y, R2 x y}) (core_pair.elim fun a h => h.elim fun b k => ⟨b,a,k.1,k.2.2⟩)

/-- The least lower point for it. -/
noncomputable def base : Ordinal.{0} := sInf {x | x < top ∧ R2 x top}

theorem base_mem : base < top ∧ R2 base top :=
  csInf_mem (s := {x : Ordinal.{0} | x < top ∧ R2 x top}) (top_mem.elim fun x h => ⟨x,h⟩)

theorem base_top : base < top := base_mem.1
theorem base_two : R2 base top := base_mem.2

theorem noTwo_top : NoTwo top := fun x _ l k r => absurd (csInf_le' (s := {y : Ordinal.{0} | ∃ x < y, R2 x y}) ⟨x,l,r⟩)
  (not_le.mpr k)

theorem top_le {x y : Ordinal.{0}} (l : x < y) (r : R2 x y) : top ≤ y := by
  by_contra t
  exact noTwo_top x y l (not_le.mp t) r

/-- `base` is the least lower point of all pairs in the relation R₂. -/
theorem base_le {x y : Ordinal.{0}} (l : x < y) (r : R2 x y) : base ≤ x := by
  rcases (top_le l r).lt_or_eq with k|rfl
  · by_contra t
    obtain ⟨f,k₁,-,k₃,-,k₅⟩ := R1_copy' (R2_R1 r) {base,top} (by
      intro z m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact base_top.trans k
      · rw [Finset.mem_singleton.mp m]; exact k)
    have m : base ∈ ({base,top} : Finset Ordinal.{0}) := by simp
    have m' : top ∈ ({base,top} : Finset Ordinal.{0}) := by simp
    have := top_le (k₃ _ m _ m' base_top) (k₅ _ m _ m' base_two)
    exact absurd ((k₁ _ m').trans ((not_le.mp t).trans base_top)) (not_lt.mpr this)
  · exact csInf_le' (s := {x : Ordinal.{0} | x < top ∧ R2 x top}) ⟨l,r⟩

theorem top_core : top < coreBound := by
  obtain ⟨a,b,l,k,r⟩ := core_pair
  exact (csInf_le' (s := {y : Ordinal.{0} | ∃ x < y, R2 x y}) ⟨a,l,r⟩).trans_lt k

theorem base_pos : 0 < base := by
  rcases eq_or_ne base 0 with h|h
  · have r := R2_R1 base_two
    have l := base_top
    rw [h] at r l
    exact (zero_free l r).elim
  · exact pos_iff_ne_zero.mpr h

/-- The least ordinal that starts an infinite chain in the relation R₁. -/
noncomputable def first : Ordinal.{0} := sInf {x | Starts x}

theorem first_starts : Starts first := by
  obtain ⟨c,-,-,s⟩ := starts_below base_top base_two 0 base_pos
  exact csInf_mem (s := {x | Starts x}) ⟨c,s⟩

theorem first_le {x : Ordinal.{0}} (h : Starts x) : first ≤ x := csInf_le' (s := {x | Starts x}) h

theorem first_base : first < base := by
  obtain ⟨c,-,l,s⟩ := starts_below base_top base_two 0 base_pos
  exact (first_le s).trans_lt l

theorem noTwo_first : NoTwo first := noTwo_top.mono (first_base.trans base_top).le

theorem first_pos : 0 < first := by
  obtain ⟨c,m,e,k⟩ := first_starts
  by_contra h
  rw [not_lt] at h
  have z : first = 0 := le_antisymm h bot_le
  have r := k 0 1 (by omega)
  have l := m (show 0 < 1 by omega)
  rw [e,z] at r l
  exact zero_free l r

/-- No point below `first` is ≤₁ a point from `first` on. -/
theorem low_free {z w : Ordinal.{0}} (hz : z < first) (hw : first ≤ w) : ¬ R1 z w := fun r =>
  absurd (first_le (first_starts.cons hz (R1_between r hz.le hw))) (not_le.mpr hz)

/-! ### The relation R₁ between μ and μ + first -/

theorem add_split {μ z : Ordinal.{0}} (h : μ ≤ z) : μ + (z - μ) = z := Ordinal.add_sub_cancel_of_le h

/-- **Moving a block up changes nothing in the relation R₁**, as long as no pair in the relation R₂ occurs. -/
theorem block_iff (μ : Ordinal.{0}) : ∀ σ : Ordinal.{0}, σ < first → NoTwo (μ+σ) → ∀ ρ, 0 < ρ → ρ ≤ σ →
    (R1 (μ+ρ) (μ+σ) ↔ R1 ρ σ) := by
  classical
  intro σ
  induction σ using WellFoundedLT.induction with
  | ind σ ih =>
  intro hσ t ρ pρ ρσ
  have IH {x y : Ordinal.{0}} (px : 0 < x) (xy : x ≤ y) (yσ : y < σ) : R1 (μ+x) (μ+y) ↔ R1 x y :=
    ih y yσ (yσ.trans hσ) (t.mono ((add_le_add_iff_left μ).mpr yσ.le)) x px xy
  constructor
  · intro r
    refine R1_of_copies ρσ fun T hT => ?_
    let F := insert μ (T.image (μ + ·))
    have mF : μ ∈ F := Finset.mem_insert_self _ _
    have mT {τ} (h : τ ∈ T) : μ + τ ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
    have pσ : 0 < σ := pρ.trans_le ρσ
    obtain ⟨f,k₁,k₂,k₃,k₄,-⟩ := R1_copy' r F (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact lt_add_of_pos_right _ pσ
      · obtain ⟨τ,h,rfl⟩ := Finset.mem_image.mp hz
        exact (add_lt_add_iff_left μ).mpr (hT τ h))
    have fμ : f μ = μ := k₂ μ mF (lt_add_of_pos_right _ pρ)
    have ge {τ} (h : τ ∈ T) : μ ≤ f (μ+τ) := by
      rcases zero_or τ with p|p
      · exact (fμ.symm.le.trans_lt (k₃ μ mF _ (mT h) (lt_add_of_pos_right _ p))).le
      · rw [p,add_zero,fμ]
    have sp {τ} (h : τ ∈ T) : μ + (f (μ+τ) - μ) = f (μ+τ) := add_split (ge h)
    have lt {τ} (h : τ ∈ T) : f (μ+τ) - μ < ρ := by
      have := k₁ _ (mT h)
      rw [← sp h] at this
      exact (add_lt_add_iff_left μ).mp this
    have mono {τ υ} (h : τ ∈ T) (h' : υ ∈ T) (l : τ < υ) : f (μ+τ) - μ < f (μ+υ) - μ := by
      have := k₃ _ (mT h) _ (mT h') ((add_lt_add_iff_left μ).mpr l)
      rw [← sp h,← sp h'] at this
      exact (add_lt_add_iff_left μ).mp this
    refine ⟨fun τ => f (μ+τ) - μ,fun τ h => lt h,?_,fun τ h υ h' l => mono h h' l,?_,?_⟩
    · intro τ h l
      have := k₂ _ (mT h) ((add_lt_add_iff_left μ).mpr l)
      rw [← sp h] at this
      exact (add_right_injective μ) this
    · intro τ h υ h' q
      rcases (R1_le q).lt_or_eq with l|rfl
      swap
      · exact R1_refl _
      have p : 0 < τ := by
        rcases zero_or τ with p|rfl
        · exact p
        · exact (zero_free l q).elim
      have g := k₄ _ (mT h) _ (mT h') ((IH p l.le (hT υ h')).mpr q)
      rw [← sp h,← sp h'] at g
      have p' : 0 < f (μ+τ) - μ := by
        have := k₃ μ mF _ (mT h) (lt_add_of_pos_right _ p)
        rw [fμ,← sp h] at this
        exact (lt_add_iff_pos_right μ).mp this
      exact (IH p' (mono h h' l).le ((lt h').trans_le ρσ)).mp g
    · intro τ h υ h' q
      rcases (R2_le q).lt_or_eq with l|rfl
      · exact (noTwo_first τ υ l ((hT υ h').trans hσ) q).elim
      · exact R2_refl _
  · intro r
    refine R1_of_copies ((add_le_add_iff_left μ).mpr ρσ) fun F hF => ?_
    let T := (F.filter (μ < ·)).image (· - μ)
    have mT {z} (hz : z ∈ F) (l : μ < z) : z - μ ∈ T :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz,l⟩)
    have hT : ∀ τ ∈ T, τ < σ := by
      intro τ h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hz,l⟩ := Finset.mem_filter.mp hz
      have := hF z hz
      rw [← add_split l.le] at this
      exact (add_lt_add_iff_left μ).mp this
    obtain ⟨f,⟨k₁,k₂,k₃,k₄,-⟩,k₆⟩ := R1_copy r T hT 0 pρ
    have pos {z : Ordinal.{0}} (l : μ < z) : 0 < z - μ := by
      have := l
      rw [← add_split l.le] at this
      exact (lt_add_iff_pos_right μ).mp this
    have fpos {τ} (h : τ ∈ T) (p : 0 < τ) : 0 < f τ := by
      rcases lt_or_ge τ ρ with l|l
      · rwa [k₂ τ h l]
      · exact k₆ τ h l
    have fle {τ} (h : τ ∈ T) : f τ ≤ τ := by
      rcases lt_or_ge τ ρ with l|l
      · rw [k₂ τ h l]
      · exact (k₁ τ h).le.trans l
    let g : Ordinal.{0} → Ordinal.{0} := fun z => if z ≤ μ then z else μ + f (z - μ)
    have gl {z} (l : z ≤ μ) : g z = z := if_pos l
    have gh {z} (l : μ < z) : g z = μ + f (z - μ) := if_neg (not_le.mpr l)
    refine ⟨g,?_,?_,?_,?_,?_⟩
    · intro z hz
      rcases le_or_gt z μ with l|l
      · rw [gl l]; exact l.trans_lt (lt_add_of_pos_right _ pρ)
      · rw [gh l]; exact (add_lt_add_iff_left μ).mpr (k₁ _ (mT hz l))
    · intro z hz k
      rcases le_or_gt z μ with l|l
      · exact gl l
      · have : z - μ < ρ := by
          rw [← add_split l.le] at k
          exact (add_lt_add_iff_left μ).mp k
        rw [gh l,k₂ _ (mT hz l) this,add_split l.le]
    · intro z hz w hw zw
      rcases le_or_gt w μ with lw|lw
      · rwa [gl lw,gl (zw.le.trans lw)]
      · rcases le_or_gt z μ with lz|lz
        · rw [gl lz,gh lw]
          exact lz.trans_lt (lt_add_of_pos_right _ (fpos (mT hw lw) (pos lw)))
        · rw [gh lz,gh lw]
          refine (add_lt_add_iff_left μ).mpr (k₃ _ (mT hz lz) _ (mT hw lw) ?_)
          rw [← add_split lz.le,← add_split lw.le] at zw
          exact (add_lt_add_iff_left μ).mp zw
    · intro z hz w hw q
      have zw := R1_le q
      rcases le_or_gt w μ with lw|lw
      · rwa [gl lw,gl (zw.trans lw)]
      · have low : g w ≤ w := by
          rw [gh lw]
          exact ((add_le_add_iff_left μ).mpr (fle (mT hw lw))).trans (add_split lw.le).le
        rcases le_or_gt z μ with lz|lz
        · rw [gl lz]
          refine R1_between q ?_ low
          rw [gh lw]; exact lz.trans le_self_add
        · rw [gh lz,gh lw]
          rw [← add_split lz.le,← add_split lw.le] at q zw
          have zw' := (add_le_add_iff_left μ).mp zw
          have q' := k₄ _ (mT hz lz) _ (mT hw lw) ((IH (pos lz) zw' (hT _ (mT hw lw))).mp q)
          exact (IH (fpos (mT hz lz) (pos lz)) (R1_le q') ((k₁ _ (mT hw lw)).trans_le ρσ)).mpr q'
    · intro z hz w hw q
      rcases (R2_le q).lt_or_eq with l|rfl
      · exact (t z w l (hF w hw) q).elim
      · exact R2_refl _

section
variable {μ ρ : Ordinal.{0}}

/-- An inner point of the block is not ≤₁ any point from the end of the block on. -/
theorem block_free (t : NoTwo (μ+first)) (p : 0 < ρ) (l : ρ < first) {w : Ordinal.{0}} (hw : μ + first ≤ w) :
    ¬ R1 (μ+ρ) w := by
  intro r
  refine low_free l le_rfl (R1_limit l (fun d h => first_starts.full.limit h) fun σ hσ ρσ => ?_)
  have s : μ + σ < μ + first := (add_lt_add_iff_left μ).mpr hσ
  exact (block_iff μ σ hσ (t.mono s.le) ρ p ρσ).mp
    (R1_between r ((add_le_add_iff_left μ).mpr ρσ) (s.le.trans hw))

omit ρ in
/-- An infinite chain that begins inside a block and stays below its end begins at `first` or later. -/
theorem chain_in_block {c : ℕ → Ordinal.{0}} (m : StrictMono c) (k : ∀ i j, i ≤ j → R1 (c i) (c j)) (g : μ < c 0)
    (lt : ∀ j, c j < μ + first) (t : ∀ j, NoTwo (c j)) : μ + first ≤ c 0 := by
  have sp (j : ℕ) : μ + (c j - μ) = c j := add_split (g.le.trans (m.monotone (Nat.zero_le j)))
  have lt' (j : ℕ) : c j - μ < first := (add_lt_add_iff_left μ).mp ((sp j).symm ▸ lt j)
  have mono : StrictMono fun j => c j - μ := fun i j h =>
    (add_lt_add_iff_left μ).mp ((sp i).symm ▸ (sp j).symm ▸ m h)
  have p : 0 < c 0 - μ := (lt_add_iff_pos_right μ).mp ((sp 0).symm ▸ g)
  have st : Starts (c 0 - μ) := by
    refine ⟨_,mono,rfl,fun i j h => ?_⟩
    have pi : 0 < c i - μ := p.trans_le (mono.monotone (Nat.zero_le i))
    refine (block_iff μ _ (lt' j) ((sp j).symm ▸ t j) _ pi (mono.monotone h)).mp ?_
    rw [sp,sp]
    exact k i j h
  rw [← sp 0]
  exact (add_le_add_iff_left μ).mpr (first_le st)

theorem block_not_starts (t : NoTwo (μ+first)) (p : 0 < ρ) (l : ρ < first) : ¬ Starts (μ+ρ) := by
  rintro ⟨c,m,e,k⟩
  have lt (j : ℕ) : c j < μ + first := by
    by_contra h
    exact block_free t p l (not_lt.mp h) (e ▸ k 0 j (Nat.zero_le j))
  have h := chain_in_block m k (e ▸ lt_add_of_pos_right _ p) lt fun j => t.mono (lt j).le
  rw [e] at h
  exact absurd h (not_le.mpr ((add_lt_add_iff_left μ).mpr l))

theorem block_full (t : NoTwo (μ+first)) : Full (μ+first) := by
  classical
  intro n ξ hξ
  have h : ξ - μ < first := by
    rcases le_or_gt μ ξ with l|l
    · exact (add_lt_add_iff_left μ).mp ((add_split l).symm ▸ hξ)
    · rw [Ordinal.sub_eq_zero_iff_le.mpr l.le]; exact first_pos
  obtain ⟨Y,c,b,r⟩ := first_starts.full n _ h
  refine ⟨Y.image (μ + ·),?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (add_right_injective μ),c]
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(Ordinal.le_add_sub ξ μ).trans_lt ((add_lt_add_iff_left μ).mpr (b z hz).1),
      (add_lt_add_iff_left μ).mpr (b z hz).2⟩
  · intro x hx y hy l
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have zw := (add_le_add_iff_left μ).mp l
    exact (block_iff μ w (b w hw).2 (t.mono ((add_le_add_iff_left μ).mpr (b w hw).2.le)) z
      ((bot_le : (0 : Ordinal.{0}) ≤ _).trans_lt (b z hz).1) zw).mpr (r z hz w hw zw)

end

/-! ### The marks -/

/-- The marks: first·1, first·2, … -/
noncomputable def mark (n : ℕ) : Ordinal.{0} := first * (n+1 : ℕ)

theorem mark_zero : mark 0 = first := by simp [mark]

theorem mark_succ (n : ℕ) : mark (n+1) = mark n + first := by
  rw [mark,mark,Nat.cast_succ (n+1),mul_add,mul_one]

theorem mark_mono : StrictMono mark := strictMono_nat_of_lt_succ fun n => by
  rw [mark_succ]; exact lt_add_of_pos_right _ first_pos

theorem first_mark (n : ℕ) : first ≤ mark n := mark_zero ▸ mark_mono.monotone (Nat.zero_le n)

theorem mark_base (n : ℕ) : mark n < base := by
  induction n with
  | zero => rw [mark_zero]; exact first_base
  | succ n ih =>
    by_contra h
    rw [not_lt,mark_succ] at h
    obtain ⟨c,l,k,r⟩ := linked base_top base_two _ ih
    obtain ⟨g,m,rfl,r',b⟩ := chain_linked base_top base_two k r
    exact absurd (chain_in_block m r' l (fun j => (b j).trans_le h)
      fun j => noTwo_top.mono ((b j).trans base_top).le) (not_le.mpr (k.trans_le h))

theorem mark_noTwo (n : ℕ) : NoTwo (mark n) := noTwo_top.mono ((mark_base n).trans base_top).le

theorem mark_full (n : ℕ) : Full (mark n) := by
  cases n with
  | zero => rw [mark_zero]; exact first_starts.full
  | succ n => rw [mark_succ]; exact block_full (mark_succ n ▸ mark_noTwo (n+1))

theorem mark_pos (n : ℕ) : 0 < mark n := first_pos.trans_le (first_mark n)

/-- **A mark is ≤₁ exactly the points up to `top`.** In particular the marks are a chain. -/
theorem mark_one (n : ℕ) {b : Ordinal.{0}} (l : mark n ≤ b) : R1 (mark n) b ↔ b ≤ top := by
  refine ⟨fun r => ?_,fun h => (mark_full n).one (mark_pos n) l (noTwo_top.mono h)⟩
  by_contra h
  rw [not_le] at h
  obtain ⟨f,k₁,-,k₃,-,k₅⟩ := R1_copy' r {base,top} (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact base_top.trans h
    · rw [Finset.mem_singleton.mp m]; exact h)
  have m : base ∈ ({base,top} : Finset Ordinal.{0}) := by simp
  have m' : top ∈ ({base,top} : Finset Ordinal.{0}) := by simp
  exact mark_noTwo n _ _ (k₃ _ m _ m' base_top) (k₁ _ m') (k₅ _ m _ m' base_two)

theorem marks_chain {m n : ℕ} (h : m ≤ n) : R1 (mark m) (mark n) :=
  (mark_one m (mark_mono.monotone h)).mpr ((mark_base n).trans base_top).le

theorem mark_starts (n : ℕ) : Starts (mark n) :=
  ⟨fun k => mark (n+k),fun _ _ h => mark_mono (by omega),rfl,fun _ _ h => marks_chain (by omega)⟩

/-- A point between two marks is not ≤₁ any point from the next mark on. -/
theorem inner_free (n : ℕ) {ρ w : Ordinal.{0}} (p : 0 < ρ) (l : ρ < first) (h : mark (n+1) ≤ w) :
    ¬ R1 (mark n + ρ) w :=
  block_free (mark_succ n ▸ mark_noTwo (n+1)) p l (mark_succ n ▸ h)

theorem inner_not_starts (n : ℕ) {ρ : Ordinal.{0}} (p : 0 < ρ) (l : ρ < first) : ¬ Starts (mark n + ρ) :=
  block_not_starts (mark_succ n ▸ mark_noTwo (n+1)) p l

theorem inner_iff (n : ℕ) {ρ σ : Ordinal.{0}} (p : 0 < ρ) (q : ρ ≤ σ) (l : σ < first) :
    R1 (mark n + ρ) (mark n + σ) ↔ R1 ρ σ :=
  block_iff _ σ l ((mark_succ n ▸ mark_noTwo (n+1)).mono ((add_le_add_iff_left _).mpr l.le)) ρ p q

/-- Every ordinal lies below `first`, in the block of one mark, or above all marks. -/
theorem places (x : Ordinal.{0}) : x < first ∨ (∃ n : ℕ, ∃ ρ < first, x = mark n + ρ) ∨ ∀ n, mark n ≤ x := by
  have e : first * (x / first) + x % first = x := Ordinal.div_add_mod x first
  have r : x % first < first := Ordinal.mod_lt x first_pos.ne'
  rcases lt_or_ge (x / first) ω with q|q
  · obtain ⟨k,hk⟩ := lt_omega0.mp q
    cases k with
    | zero =>
      left
      rw [hk,Nat.cast_zero,mul_zero,zero_add] at e
      exact e ▸ r
    | succ n => exact Or.inr (Or.inl ⟨n,_,r,by rw [mark,← hk,e]⟩)
  · refine Or.inr (Or.inr fun n => ?_)
    calc mark n ≤ first * (x / first) := mul_le_mul_right ((natCast_lt_omega0 (n+1)).le.trans q) first
      _ ≤ first * (x / first) + x % first := le_self_add
      _ = x := e

theorem block_lt {n : ℕ} {ρ : Ordinal.{0}} (h : ρ < first) : mark n + ρ < mark (n+1) := by
  rw [mark_succ]; exact (add_lt_add_iff_left _).mpr h

theorem below_starts (n : ℕ) {ρ : Ordinal.{0}} (h : ρ < first) {c : Ordinal.{0}} (s : Starts c) (l : c < mark n + ρ) :
    ∃ m ≤ n, c = mark m := by
  rcases places c with k|⟨m,σ,k,rfl⟩|k
  · exact absurd (first_le s) (not_le.mpr k)
  · have z : σ = 0 := by
      by_contra z
      exact inner_not_starts m (pos_iff_ne_zero.mpr z) k s
    refine ⟨m,?_,by rw [z,add_zero]⟩
    by_contra t
    have := mark_mono.monotone (show n + 1 ≤ m by omega)
    exact absurd (l.trans (block_lt h)) (not_lt.mpr (this.trans le_self_add))
  · exact absurd (l.trans (block_lt h)) (not_lt.mpr (k (n+1)))

/-- No point below a mark is the lower point of a pair in the relation R₂. -/
theorem low_two {x y : Ordinal.{0}} (n : ℕ) (h : x < mark n) (l : x < y) : ¬ R2 x y := by
  intro r
  rcases places x with k|⟨m,ρ,k,rfl⟩|k
  · have p : 0 < x := by
      rcases zero_or x with p|rfl
      · exact p
      · exact (zero_free l (R2_R1 r)).elim
    obtain ⟨c,-,u,s⟩ := starts_below l r 0 p
    exact absurd (first_le s) (not_le.mpr (u.trans k))
  · rcases zero_or ρ with p|p
    · obtain ⟨c,v,u,s⟩ := starts_below l r (mark m) (lt_add_of_pos_right _ p)
      obtain ⟨j,hj,rfl⟩ := below_starts m k s u
      exact absurd (mark_mono.monotone hj) (not_le.mpr v)
    · rw [p,add_zero] at l r
      cases m with
      | zero =>
        obtain ⟨c,-,u,s⟩ := starts_below l r 0 (mark_pos 0)
        exact absurd (first_le s) (not_le.mpr (mark_zero ▸ u))
      | succ m =>
        obtain ⟨c,v,u,s⟩ := starts_below l r (mark m) (mark_mono (Nat.lt_succ_self m))
        obtain ⟨j,hj,rfl⟩ := below_starts (m+1) first_pos s (by rwa [add_zero])
        have := mark_mono.lt_iff_lt.mp v
        have := mark_mono.lt_iff_lt.mp u
        omega
  · exact absurd h (not_lt.mpr (k n))

end Chain

end LogicUnity.CrossRepo.MainTrack
