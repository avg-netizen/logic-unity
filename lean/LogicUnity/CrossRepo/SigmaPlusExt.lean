import LogicUnity.CrossRepo.SigmaPlusDiagramLaws
import LogicUnity.CrossRepo.ReflectionGameCertificateMerge

/-! # Σ₁⁺ suitable facts as an extension problem

A partial Σ₁⁺ map is represented by its graph `G : Set (Ω × Ω)`.
`Legal R e c high G`: every pair lies in `[0,e] × [0,c]`, rows among
domain points go forward, and every finite target set pulls back with
the range points pinned to their preimages (`PosMap.back` relativized to
the domain). Legality is inherited by subgraphs (`Legal.mono`), closed
under unions of chains (`legal_sUnion`), forces an injective, strictly
increasing function (`Legal.func`, `Legal.src_lt`, `Legal.tgt_lt`), and
a total legal graph is exactly a `PosMap` (`posMap_of_total`,
`graph_legal`).

The reduction for D⁺ (`pinned a a₁ e e₁ c` is the graph of g₀):

* `fact_iff_total`: `Fact [a,a₁,e,e₁,c] 2` iff the five points increase
  and some total legal graph contains g₀.
* `fact_of_ext`: g₀ legal and **Ext** (every legal extension of g₀
  extends legally at its least missing point) give the fact.
  Ext is only sufficient (see the draft): the exact form is
* `fact_iff_strategy`: the fact holds iff some chain-closed family of
  legal extensions of g₀, containing g₀, gives every non-total member a
  strictly larger member.
* Game form: `losing_not_total`, `not_fact_of_trap` (an ordinal trap at
  g₀ refutes the fact, any `e`), and for countable `[0,e]`
  `fact_iff_not_losing`, `fact_iff_no_trap` (exact dichotomy).
* Ordinals: `Legal.succ_forced` (the value at `u+1` is `g u + 1`), and
  `ext_iff_succ_lim`: Ext splits into a successor clause with a forced
  answer and a limit clause. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram
namespace ExtProblem

open ReflectionCompletion DiagramGame

universe u

section Legal

variable {Ω : Type u} [LinearOrder Ω]

/-- A legal partial Σ₁⁺ map from the view at `e` to the view at `c`, as a graph. -/
structure Legal (R : Data Ω) (e c : Ω) (high : Bool) (G : Set (Ω × Ω)) : Prop where
  bound : ∀ p ∈ G, p.1 ≤ e ∧ p.2 ≤ c
  fwd : ∀ (ps : List (Ω × Ω)) (m : ℕ), (∀ p ∈ ps, p ∈ G) →
    Vis R e high (ps.map Prod.fst) m → Vis R c high (ps.map Prod.snd) m
  back : ∀ F : Finset Ω, (∀ x ∈ F, x ≤ c) → ∃ h : Ω → Ω, (∀ x ∈ F, h x ≤ e) ∧
    (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
    (∀ x ∈ F, ∀ p, (p, x) ∈ G → h x = p) ∧
    (∀ ys m, (∀ y ∈ ys, y ∈ F) → Vis R c high ys m → Vis R e high (ys.map h) m)

variable {R : Data Ω} {e c : Ω} {high : Bool}

theorem Legal.mono {G G' : Set (Ω × Ω)} (L : Legal R e c high G) (sub : G' ⊆ G) :
    Legal R e c high G' where
  bound := fun p hp => L.bound p (sub hp)
  fwd := fun ps m hps v => L.fwd ps m (fun p hp => sub (hps p hp)) v
  back := by
    intro F hF
    obtain ⟨h, h1, h2, h3, h4⟩ := L.back F hF
    exact ⟨h, h1, h2, fun x hx p hp => h3 x hx p (sub hp), h4⟩

theorem Legal.src_lt {G : Set (Ω × Ω)} (L : Legal R e c high G) {p q x y : Ω}
    (hx : (p, x) ∈ G) (hy : (q, y) ∈ G) (lt : x < y) : p < q := by
  classical
  obtain ⟨h, -, hm, hp, -⟩ := L.back {x, y} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (L.bound _ hx).2
    · rw [Finset.mem_singleton.mp hz]; exact (L.bound _ hy).2)
  have := hm x (by simp) y (by simp) lt
  rwa [hp x (by simp) p hx, hp y (by simp) q hy] at this

theorem Legal.func {G : Set (Ω × Ω)} (L : Legal R e c high G) {p x y : Ω}
    (hx : (p, x) ∈ G) (hy : (p, y) ∈ G) : x = y := by
  rcases lt_trichotomy x y with lt | eq | gt
  · exact absurd (L.src_lt hx hy lt) (lt_irrefl p)
  · exact eq
  · exact absurd (L.src_lt hy hx gt) (lt_irrefl p)

theorem Legal.inj {G : Set (Ω × Ω)} (L : Legal R e c high G) {p q x : Ω}
    (hp : (p, x) ∈ G) (hq : (q, x) ∈ G) : p = q := by
  classical
  obtain ⟨h, -, -, pin, -⟩ := L.back {x} (by simpa using (L.bound _ hp).2)
  rw [← pin x (by simp) p hp, pin x (by simp) q hq]

theorem Legal.tgt_lt {G : Set (Ω × Ω)} (L : Legal R e c high G) {p q x y : Ω}
    (hx : (p, x) ∈ G) (hy : (q, y) ∈ G) (lt : p < q) : x < y := by
  rcases lt_trichotomy x y with l | rfl | g
  · exact l
  · exact absurd (L.inj hx hy) (ne_of_lt lt)
  · exact absurd (L.src_lt hy hx g) (not_lt_of_gt lt)

omit [LinearOrder Ω] in
/-- Finitely many requirements, each met by some member of a chain, are
met by one member. -/
theorem gather {ι : Type*} [DecidableEq ι] {C : Set (Set (Ω × Ω))}
    (hC : IsChain (· ⊆ ·) C) (ne : C.Nonempty)
    (P : ι → Set (Ω × Ω) → Prop) (mono : ∀ i G G', G ⊆ G' → P i G → P i G')
    (s : Finset ι) (each : ∀ i ∈ s, ∃ G ∈ C, P i G) : ∃ G ∈ C, ∀ i ∈ s, P i G := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨G, hG⟩ := ne
    exact ⟨G, hG, by simp⟩
  | insert i s _ ih =>
    obtain ⟨G₁, h₁, p₁⟩ := each i (Finset.mem_insert_self _ _)
    obtain ⟨G₂, h₂, p₂⟩ := ih (fun j hj => each j (Finset.mem_insert_of_mem hj))
    rcases hC.total h₁ h₂ with s12 | s21
    · refine ⟨G₂, h₂, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact mono _ _ _ s12 p₁
      · exact p₂ j hj
    · refine ⟨G₁, h₁, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact p₁
      · exact mono _ _ _ s21 (p₂ j hj)

/-- Legality has finite character: the union of a nonempty chain of
legal graphs is legal. -/
theorem legal_sUnion {C : Set (Set (Ω × Ω))} (hC : IsChain (· ⊆ ·) C) (ne : C.Nonempty)
    (hL : ∀ G ∈ C, Legal R e c high G) : Legal R e c high (⋃₀ C) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨G, hG, hpG⟩ := Set.mem_sUnion.mp hp
    exact (hL G hG).bound p hpG
  · intro ps m hps v
    obtain ⟨G, hG, all⟩ := gather hC ne (fun p G => p ∈ G) (fun _ _ _ s h => s h)
      ps.toFinset (by
        intro p hp
        obtain ⟨G, hG, hpG⟩ := Set.mem_sUnion.mp (hps p (List.mem_toFinset.mp hp))
        exact ⟨G, hG, hpG⟩)
    exact (hL G hG).fwd ps m (fun p hp => all p (List.mem_toFinset.mpr hp)) v
  · intro F hF
    obtain ⟨G, hG, all⟩ := gather hC ne
      (fun x G => (∃ p, (p, x) ∈ ⋃₀ C) → ∃ p, (p, x) ∈ G)
      (fun _ _ _ s h ex => (h ex).elim fun p hp => ⟨p, s hp⟩) F (by
        intro x _
        by_cases ex : ∃ p, (p, x) ∈ ⋃₀ C
        · obtain ⟨p, hp⟩ := ex
          obtain ⟨G, hG, hpG⟩ := Set.mem_sUnion.mp hp
          exact ⟨G, hG, fun _ => ⟨p, hpG⟩⟩
        · obtain ⟨G, hG⟩ := ne
          exact ⟨G, hG, fun h => absurd h ex⟩)
    obtain ⟨h, h1, h2, h3, h4⟩ := (hL G hG).back F hF
    refine ⟨h, h1, h2, ?_, h4⟩
    intro x hx p hp
    obtain ⟨p', hp'⟩ := all x hx ⟨p, hp⟩
    obtain ⟨G', hG', hpG'⟩ := Set.mem_sUnion.mp hp
    rcases hC.total hG hG' with s | s
    · rw [h3 x hx p' hp']
      exact (hL G' hG').inj (s hp') hpG'
    · exact h3 x hx p (s hpG')

/-- A graph is total on `[0,e]`. -/
def Total (e : Ω) (G : Set (Ω × Ω)) : Prop := ∀ x ≤ e, ∃ y, (x, y) ∈ G

/-- The graph of a Σ₁⁺ map, read on ambient points. -/
def graph {R₀ : Data (Point e)} {R₁ : Data (Point c)} (f : PosMap R₀ R₁) : Set (Ω × Ω) :=
  {p | ∃ x : Point e, p = (x.val, (f.fn x).val)}

theorem graph_total {R₀ : Data (Point e)} {R₁ : Data (Point c)} (f : PosMap R₀ R₁) :
    Total e (graph f) := fun x hx => ⟨_, ⟨x, hx⟩, rfl⟩

theorem mem_graph_snd {R₀ : Data (Point e)} {R₁ : Data (Point c)} (f : PosMap R₀ R₁)
    {p : Ω × Ω} (hp : p ∈ graph f) : p.1 ≤ e ∧ p.2 = ext f p.1 := by
  obtain ⟨x, rfl⟩ := hp
  exact ⟨x.prop, (ext_apply f x).symm⟩

theorem graph_legal {h₀ : Bool} (f : PosMap (view R e h₀) (view R c h₀)) :
    Legal R e c h₀ (graph f) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.prop, (f.fn x).prop⟩
  · intro ps m hps v
    have eq : ps.map Prod.snd = (ps.map Prod.fst).map (ext f) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      exact (mem_graph_snd f (hps p hp)).2
    rw [eq]
    apply fwd_ambient f _ m _ v
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (mem_graph_snd f (hps p hp)).1
  · intro F hF
    obtain ⟨h, hb, hm, hp, hr⟩ := back_ambient f F hF
    refine ⟨h, hb, hm, ?_, hr⟩
    rintro x hx p ⟨y, hy⟩
    simp only [Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    exact hp _ hx y rfl

/-- A total legal graph is a Σ₁⁺ map. -/
noncomputable def posMap_of_total {G : Set (Ω × Ω)} (L : Legal R e c high G)
    (T : Total e G) : PosMap (view R e high) (view R c high) where
  fn x := ⟨Classical.choose (T x.val x.prop),
    (L.bound _ (Classical.choose_spec (T x.val x.prop))).2⟩
  mono := by
    intro x y xy
    exact L.tgt_lt (Classical.choose_spec (T x.val x.prop))
      (Classical.choose_spec (T y.val y.prop)) xy
  fwd := by
    intro zs l v
    rw [view_iff] at v ⊢
    let ps : List (Ω × Ω) :=
      zs.map (fun x => (x.val, Classical.choose (T x.val x.prop)))
    have h1 : ps.map Prod.fst = zs.map Subtype.val := by simp [ps]
    have h2 : ps.map Prod.snd =
        (zs.map (fun x : Point e => (⟨Classical.choose (T x.val x.prop),
          (L.bound _ (Classical.choose_spec (T x.val x.prop))).2⟩ : Point c))).map
          Subtype.val := by simp [ps]
    rw [← h2]
    apply L.fwd ps l _ (by rw [h1]; exact v)
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact Classical.choose_spec (T x.val x.prop)
  back := by
    classical
    intro F
    obtain ⟨h, hb, hm, hp, hr⟩ := L.back (F.map ⟨Subtype.val, Subtype.val_injective⟩)
      (by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
        exact y.prop)
    have memF (y : Point c) (hy : y ∈ F) : y.val ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map_of_mem _ hy
    let h' (y : Point c) : Point e := if hy : h y.val ≤ e then ⟨h y.val, hy⟩ else ⟨e, le_rfl⟩
    have hv (y : Point c) (hy : y ∈ F) : (h' y).val = h y.val := by
      simp [h', hb _ (memF y hy)]
    refine ⟨h', ?_, ?_, ?_⟩
    · intro x hx y hy xy
      change (h' x).val < (h' y).val
      rw [hv x hx, hv y hy]
      exact hm _ (memF x hx) _ (memF y hy) xy
    · intro x hx p hpx
      apply Subtype.ext
      rw [hv x hx]
      apply hp _ (memF x hx)
      have := Classical.choose_spec (T p.val p.prop)
      have eq : Classical.choose (T p.val p.prop) = x.val := congrArg Subtype.val hpx
      rwa [eq] at this
    · intro zs l v sub
      rw [view_iff] at v ⊢
      have out := hr (zs.map Subtype.val) l (by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact memF z (sub z hz)) v
      have eq : (zs.map h').map Subtype.val = (zs.map Subtype.val).map h := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro z hz
        exact hv z (sub z hz)
      rwa [eq]

theorem posMap_of_total_apply {G : Set (Ω × Ω)} (L : Legal R e c high G) (T : Total e G)
    (x : Point e) : (x.val, ((posMap_of_total L T).fn x).val) ∈ G :=
  Classical.choose_spec (T x.val x.prop)

/-! ## Extension principles -/

/-- **Exact** (strategy form): a total legal graph through `G₀` exists iff some
chain-closed family of legal graphs through `G₀`, containing `G₀`, gives every
non-total member a strictly larger member. -/
theorem total_iff_strategy (G₀ : Set (Ω × Ω)) :
    (∃ G, Legal R e c high G ∧ G₀ ⊆ G ∧ Total e G) ↔
    ∃ W : Set (Set (Ω × Ω)), G₀ ∈ W ∧ (∀ G ∈ W, Legal R e c high G ∧ G₀ ⊆ G) ∧
      (∀ C ⊆ W, IsChain (· ⊆ ·) C → C.Nonempty → ⋃₀ C ∈ W) ∧
      (∀ G ∈ W, ¬ Total e G → ∃ G' ∈ W, G ⊂ G') := by
  constructor
  · rintro ⟨T, LT, sub, tot⟩
    refine ⟨{G | G₀ ⊆ G ∧ G ⊆ T}, ⟨le_rfl, sub⟩, ?_, ?_, ?_⟩
    · rintro G ⟨h0, hT⟩
      exact ⟨LT.mono hT, h0⟩
    · intro C hCW _ ne
      obtain ⟨G, hG⟩ := ne
      exact ⟨(hCW hG).1.trans (Set.subset_sUnion_of_mem hG),
        Set.sUnion_subset fun G' hG' => (hCW hG').2⟩
    · rintro G ⟨h0, hT⟩ nt
      unfold Total at nt
      push Not at nt
      obtain ⟨x, hx, miss⟩ := nt
      obtain ⟨y, hy⟩ := tot x hx
      refine ⟨insert (x, y) G, ⟨h0.trans (Set.subset_insert _ _),
        Set.insert_subset hy hT⟩, Set.ssubset_insert (miss y)⟩
  · rintro ⟨W, start, legal, chains, grow⟩
    obtain ⟨m, hm, max⟩ := zorn_subset_nonempty W (fun C hCW hC ne =>
      ⟨⋃₀ C, chains C hCW hC ne, fun _ h => Set.subset_sUnion_of_mem h⟩) G₀ start
    refine ⟨m, (legal m max.prop).1, hm, ?_⟩
    by_contra nt
    obtain ⟨G', hG', lt⟩ := grow m max.prop nt
    exact lt.2 (max.2 hG' lt.1)

/-- **Ext** at least missing points, for all legal extensions of `G₀`. -/
def Ext [WellFoundedLT Ω] (R : Data Ω) (e c : Ω) (high : Bool) (G₀ : Set (Ω × Ω)) : Prop :=
  ∀ G, Legal R e c high G → G₀ ⊆ G → ∀ x ≤ e, (∀ y, (x, y) ∉ G) →
    (∀ z < x, ∃ y, (z, y) ∈ G) → ∃ y, Legal R e c high (insert (x, y) G)

theorem least_missing [WellFoundedLT Ω] {G : Set (Ω × Ω)} (nt : ¬ Total e G) :
    ∃ x ≤ e, (∀ y, (x, y) ∉ G) ∧ ∀ z < x, ∃ y, (z, y) ∈ G := by
  classical
  unfold Total at nt
  push Not at nt
  let S : Set Ω := {x | x ≤ e ∧ ∀ y, (x, y) ∉ G}
  have ne : S.Nonempty := nt
  obtain ⟨x, ⟨hx, miss⟩, least⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).has_min S ne
  refine ⟨x, hx, miss, ?_⟩
  intro z zx
  by_contra none
  push Not at none
  exact least z ⟨(zx.le.trans hx), none⟩ zx

/-- Ext (sufficient form) gives a total legal graph through `G₀`. -/
theorem total_of_ext [WellFoundedLT Ω] {G₀ : Set (Ω × Ω)} (L₀ : Legal R e c high G₀)
    (E : Ext R e c high G₀) : ∃ G, Legal R e c high G ∧ G₀ ⊆ G ∧ Total e G := by
  refine (total_iff_strategy G₀).2 ⟨{G | Legal R e c high G ∧ G₀ ⊆ G}, ⟨L₀, le_rfl⟩,
    fun G hG => hG, ?_, ?_⟩
  · intro C hCW hC ne
    obtain ⟨G, hG⟩ := ne
    exact ⟨legal_sUnion hC ⟨G, hG⟩ (fun G' hG' => (hCW hG').1),
      (hCW hG).2.trans (Set.subset_sUnion_of_mem hG)⟩
  · rintro G ⟨LG, h0⟩ nt
    obtain ⟨x, hx, miss, below⟩ := least_missing nt
    obtain ⟨y, Ly⟩ := E G LG h0 x hx miss below
    exact ⟨insert (x, y) G, ⟨Ly, h0.trans (Set.subset_insert _ _)⟩,
      Set.ssubset_insert (miss y)⟩

/-! ## The game form -/

/-- The map game: a position is a graph, a request a source point, an
answer a target point. Requests outside `[0,e]` change nothing. -/
def arena (R : Data Ω) (e c : Ω) (high : Bool) (G₀ : Set (Ω × Ω)) :
    Arena (Set (Ω × Ω)) Ω Ω where
  legal G := Legal R e c high G ∧ G₀ ⊆ G
  move G x y := by
    classical
    exact if x ≤ e then insert (x, y) G else G

theorem move_sub (G₀ G : Set (Ω × Ω)) (x y : Ω) : G ⊆ (arena R e c high G₀).move G x y := by
  classical
  unfold arena
  dsimp only
  split_ifs
  · exact Set.subset_insert _ _
  · exact le_rfl

/-- A losing position has no total legal extension. -/
theorem losing_not_total {G₀ G : Set (Ω × Ω)} (lose : Losing (arena R e c high G₀) G)
    (h0 : G₀ ⊆ G) : ¬ ∃ T, Legal R e c high T ∧ G ⊆ T ∧ Total e T := by
  classical
  induction lose with
  | illegal bad =>
    rintro ⟨T, LT, sub, _⟩
    exact bad ⟨LT.mono sub, h0⟩
  | @trapped G q _ ih =>
    rintro ⟨T, LT, sub, tot⟩
    by_cases hq : q ≤ e
    · obtain ⟨r, hr⟩ := tot q hq
      have eq : (arena R e c high G₀).move G q r = insert (q, r) G := by
        simp [arena, hq]
      apply ih r (h0.trans (move_sub G₀ G q r))
      exact ⟨T, LT, by rw [eq]; exact Set.insert_subset hr sub, tot⟩
    · have eq : (arena R e c high G₀).move G q q = G := by simp [arena, hq]
      apply ih q (h0.trans (move_sub G₀ G q q))
      exact ⟨T, LT, by rw [eq]; exact sub, tot⟩

/-- For countable `[0,e]`, a position that is not losing has a total legal
extension (play the supported strategy along an enumeration). -/
theorem total_of_not_losing {G₀ : Set (Ω × Ω)} (count : (Set.Iic e).Countable)
    (live : ¬ Losing (arena R e c high G₀) G₀) :
    ∃ T, Legal R e c high T ∧ G₀ ⊆ T ∧ Total e T := by
  classical
  obtain ⟨enum, henum⟩ := count.exists_eq_range ⟨e, le_rfl⟩
  obtain ⟨X, ans, X0, good, step⟩ :=
    (not_losing_support (arena R e c high G₀)).play live enum
  have mono : Monotone X := by
    apply monotone_nat_of_le_succ
    intro i
    rw [step i]
    exact move_sub G₀ _ _ _
  have chain : IsChain (· ⊆ ·) (Set.range X) := mono.isChain_range
  refine ⟨⋃₀ Set.range X, legal_sUnion chain ⟨X 0, 0, rfl⟩
    (by rintro _ ⟨i, rfl⟩; exact (good i).2.1), ?_, ?_⟩
  · rw [← X0]
    exact Set.subset_sUnion_of_mem ⟨0, rfl⟩
  · intro x hx
    have : x ∈ Set.range enum := henum ▸ hx
    obtain ⟨i, rfl⟩ := this
    refine ⟨ans i, Set.mem_sUnion.mpr ⟨X (i+1), ⟨i+1, rfl⟩, ?_⟩⟩
    rw [step i]
    simp [arena, hx]

/-- Ordinal-labelled traps from obstructions. -/
noncomputable def trapOfObstruction {S Q A : Type u} {G : Arena S Q A} (O : Obstruction G) :
    OrdinalTrap G := by
  haveI : IsWellFounded S O.below := ⟨O.wf⟩
  exact ⟨O.marked, IsWellFounded.rank O.below, fun s hs ok => by
    obtain ⟨q, H⟩ := O.trap s hs ok
    exact ⟨q, fun r okr => ⟨(H r okr).1, IsWellFounded.rank_lt_of_rel (H r okr).2⟩⟩⟩

theorem losing_iff_trap {S Q A : Type u} (G : Arena S Q A) (s : S) :
    Losing G s ↔ ∃ T : OrdinalTrap G, s ∈ T.marked := by
  rw [losing_iff_obstructed]
  constructor
  · rintro ⟨O, hO⟩
    exact ⟨trapOfObstruction O, hO⟩
  · rintro ⟨T, hT⟩
    exact ⟨T.toObstruction, hT⟩

end Legal

/-! ## The suitable fact in D⁺ -/

section Suitable

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The graph of the pinned map g₀: identity below `a`, `a ↦ e`, `a₁ ↦ e₁`, `e ↦ c`. -/
def pinned (a a₁ e e₁ c : Ω) : Set (Ω × Ω) :=
  {p | p.1 < a ∧ p.2 = p.1} ∪ {(a, e), (a₁, e₁), (e, c)}

/-- The five points increase. -/
def Chain5 (a a₁ e e₁ c : Ω) : Prop := a < a₁ ∧ a₁ < e ∧ e < e₁ ∧ e₁ < c

omit [WellFoundedLT Ω] in
theorem chain5_pairwise {a a₁ e e₁ c : Ω} (h : Chain5 a a₁ e e₁ c) :
    [a, a₁, e, e₁, c].Pairwise (· < ·) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [← List.isChain_iff_pairwise]
  simp [h1, h2, h3, h4]

/-- **Reduction, exact form.** A suitable fact is a total legal graph through g₀. -/
theorem fact_iff_total {a a₁ e e₁ c : Ω} :
    Fact [a, a₁, e, e₁, c] 2 ↔ Chain5 a a₁ e e₁ c ∧
      ∃ G, Legal Fact e c true G ∧ pinned a a₁ e e₁ c ⊆ G ∧ Total e G := by
  classical
  have endp : [a, a₁, e, e₁, c].getLast? = some c := rfl
  rw [fact_iff_candidate endp]
  constructor
  · rintro ⟨⟨sorted, _, _⟩, _, a', e', hd, cap, ec, f, pins⟩
    have ha : a' = a := by simpa using hd.symm
    have he : e' = e := by simpa using cap.symm
    subst ha he
    have ch : Chain5 a' a₁ e' e₁ c :=
      ⟨lt_of_idx sorted (i := 0) (j := 1) rfl rfl (by norm_num),
        lt_of_idx sorted (i := 1) (j := 2) rfl rfl (by norm_num),
        lt_of_idx sorted (i := 2) (j := 3) rfl rfl (by norm_num),
        lt_of_idx sorted (i := 3) (j := 4) rfl rfl (by norm_num)⟩
    refine ⟨ch, graph f, graph_legal f, ?_, graph_total f⟩
    have ae : a' ≤ e' := (ch.1.trans ch.2.1).le
    have a1e : a₁ ≤ e' := ch.2.1.le
    rintro p (⟨pa, pe⟩ | hp)
    · refine ⟨⟨p.1, pa.le.trans ae⟩, ?_⟩
      rw [pins.fixed ⟨p.1, pa.le.trans ae⟩ pa]
      ext <;> simp [pe]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨⟨a', ae⟩, by rw [pins.row 0 ⟨a', ae⟩ e' rfl rfl]⟩
      · exact ⟨⟨a₁, a1e⟩, by rw [pins.row 1 ⟨a₁, a1e⟩ e₁ rfl rfl]⟩
      · exact ⟨⟨e', le_rfl⟩, by rw [pins.cap]⟩
  · rintro ⟨ch, G, L, sub, tot⟩
    let f := posMap_of_total L tot
    have val (x : Point e) (y : Ω) (hy : (x.val, y) ∈ G) : (f.fn x).val = y :=
      L.func (posMap_of_total_apply L tot x) hy
    refine ⟨⟨chain5_pairwise ch, by norm_num, by norm_num⟩, by norm_num, a, e, rfl, rfl,
      ch.2.2.1.trans ch.2.2.2, f, ?_, ?_, ?_⟩
    · intro x xa
      exact val x x.val (sub (Or.inl ⟨xa, rfl⟩))
    · intro i x y hx hy
      have mem : (x.val, y) ∈ pinned a a₁ e e₁ c := by
        rcases i with _ | _ | _ | i
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          simp only [zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hy
          right; simp [← hx, ← hy]
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hx
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hy
          right; simp [← hx, ← hy]
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hx
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hy
          right; simp [← hx, ← hy]
        · simp at hy
      exact val x y (sub mem)
    · exact val ⟨e, le_rfl⟩ c (sub (Or.inr (by simp)))

/-- **Exact strategy form** of the reduction. -/
theorem fact_iff_strategy {a a₁ e e₁ c : Ω} :
    Fact [a, a₁, e, e₁, c] 2 ↔ Chain5 a a₁ e e₁ c ∧
      ∃ W : Set (Set (Ω × Ω)), pinned a a₁ e e₁ c ∈ W ∧
        (∀ G ∈ W, Legal Fact e c true G ∧ pinned a a₁ e e₁ c ⊆ G) ∧
        (∀ C ⊆ W, IsChain (· ⊆ ·) C → C.Nonempty → ⋃₀ C ∈ W) ∧
        (∀ G ∈ W, ¬ Total e G → ∃ G' ∈ W, G ⊂ G') := by
  rw [fact_iff_total, total_iff_strategy]

/-- A suitable fact makes g₀ legal. -/
theorem pinned_legal_of_fact {a a₁ e e₁ c : Ω} (S : Fact [a, a₁, e, e₁, c] 2) :
    Legal Fact e c true (pinned a a₁ e e₁ c) := by
  obtain ⟨_, G, L, sub, _⟩ := fact_iff_total.1 S
  exact L.mono sub

/-- **Sufficient form**: g₀ legal and Ext give the suitable fact. -/
theorem fact_of_ext {a a₁ e e₁ c : Ω} (ch : Chain5 a a₁ e e₁ c)
    (L₀ : Legal Fact e c true (pinned a a₁ e e₁ c))
    (E : Ext Fact e c true (pinned a a₁ e e₁ c)) : Fact [a, a₁, e, e₁, c] 2 :=
  fact_iff_total.2 ⟨ch, total_of_ext L₀ E⟩

/-- An ordinal trap at g₀ refutes the suitable fact (no countability needed). -/
theorem not_fact_of_trap {a a₁ e e₁ c : Ω}
    (T : OrdinalTrap (arena Fact e c true (pinned a a₁ e e₁ c)))
    (hT : pinned a a₁ e e₁ c ∈ T.marked) : ¬ Fact [a, a₁, e, e₁, c] 2 := by
  intro S
  obtain ⟨_, tot⟩ := fact_iff_total.1 S
  have lose := T.toObstruction.losing _ hT
  obtain ⟨G, L, sub, t⟩ := tot
  exact losing_not_total lose le_rfl ⟨G, L, sub, t⟩

/-- **Exact game form** for countable tops: a suitable fact exists iff the
pinned position is not losing, iff no ordinal trap marks it. -/
theorem fact_iff_not_losing {a a₁ e e₁ c : Ω} (count : (Set.Iic e).Countable) :
    Fact [a, a₁, e, e₁, c] 2 ↔ Chain5 a a₁ e e₁ c ∧
      ¬ Losing (arena Fact e c true (pinned a a₁ e e₁ c)) (pinned a a₁ e e₁ c) := by
  constructor
  · intro S
    obtain ⟨ch, tot⟩ := fact_iff_total.1 S
    exact ⟨ch, fun lose => losing_not_total lose le_rfl tot⟩
  · rintro ⟨ch, live⟩
    exact fact_iff_total.2 ⟨ch, total_of_not_losing count live⟩

theorem fact_iff_no_trap {a a₁ e e₁ c : Ω} (count : (Set.Iic e).Countable) :
    Fact [a, a₁, e, e₁, c] 2 ↔ Chain5 a a₁ e e₁ c ∧
      ¬ ∃ T : OrdinalTrap (arena Fact e c true (pinned a a₁ e e₁ c)),
        pinned a a₁ e e₁ c ∈ T.marked := by
  rw [fact_iff_not_losing count, losing_iff_trap]

end Suitable

/-! ## Ordinals: successor answers are forced -/

section Ordinals

variable {R : Data Ordinal.{0}} {e c : Ordinal.{0}} {high : Bool}

/-- In a legal graph the value at `u+1` is the value at `u` plus one. -/
theorem Legal.succ_forced {G : Set (Ordinal.{0} × Ordinal.{0})} (L : Legal R e c high G)
    {u v w : Ordinal.{0}} (hu : (u, v) ∈ G) (hw : (u + 1, w) ∈ G) : w = v + 1 := by
  classical
  have vw : v < w := L.tgt_lt hu hw (lt_add_one u)
  apply le_antisymm _ (Order.add_one_le_iff.mpr vw)
  by_contra gap
  push Not at gap
  have wc := (L.bound _ hw).2
  obtain ⟨h, -, hm, hp, -⟩ := L.back {v, v + 1, w} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (L.bound _ hu).2
    · exact gap.le.trans wc
    · exact wc)
  have hv : h v = u := hp v (by simp) u hu
  have hw' : h w = u + 1 := hp w (by simp) (u + 1) hw
  have l1 := hm v (by simp) (v + 1) (by simp) (lt_add_one v)
  have l2 := hm (v + 1) (by simp) w (by simp) gap
  rw [hv] at l1
  rw [hw'] at l2
  exact not_lt_of_ge (Order.add_one_le_iff.mpr l1) l2

/-- The successor clause of Ext: the forced answer is legal. -/
def ExtSucc (R : Data Ordinal.{0}) (e c : Ordinal.{0}) (high : Bool)
    (G₀ : Set (Ordinal.{0} × Ordinal.{0})) : Prop :=
  ∀ G, Legal R e c high G → G₀ ⊆ G → ∀ u v, u + 1 ≤ e → (u, v) ∈ G →
    (∀ y, (u + 1, y) ∉ G) → (∀ z < u + 1, ∃ y, (z, y) ∈ G) →
    Legal R e c high (insert (u + 1, v + 1) G)

/-- The limit clause of Ext (including `0`): some answer is legal. -/
def ExtLim (R : Data Ordinal.{0}) (e c : Ordinal.{0}) (high : Bool)
    (G₀ : Set (Ordinal.{0} × Ordinal.{0})) : Prop :=
  ∀ G, Legal R e c high G → G₀ ⊆ G → ∀ x ≤ e, (∀ u, x ≠ u + 1) → (∀ y, (x, y) ∉ G) →
    (∀ z < x, ∃ y, (z, y) ∈ G) → ∃ y, Legal R e c high (insert (x, y) G)

/-- Ext splits into a successor clause with a forced answer and a limit clause. -/
theorem ext_iff_succ_lim (G₀ : Set (Ordinal.{0} × Ordinal.{0})) :
    Ext R e c high G₀ ↔ ExtSucc R e c high G₀ ∧ ExtLim R e c high G₀ := by
  constructor
  · intro E
    refine ⟨?_, fun G L h0 x hx _ miss below => E G L h0 x hx miss below⟩
    intro G L h0 u v hu huv miss below
    obtain ⟨y, Ly⟩ := E G L h0 (u + 1) hu miss below
    have := Ly.succ_forced (Set.mem_insert_of_mem _ huv) (Set.mem_insert _ _)
    rwa [this] at Ly
  · rintro ⟨ES, EL⟩ G L h0 x hx miss below
    by_cases succ : ∃ u, x = u + 1
    · obtain ⟨u, rfl⟩ := succ
      obtain ⟨v, huv⟩ := below u (lt_add_one u)
      exact ⟨v + 1, ES G L h0 u v hx huv miss below⟩
    · push Not at succ
      exact EL G L h0 x hx succ miss below

/-- Sufficient criterion for a suitable fact in D⁺, split at successors and limits. -/
theorem fact_of_succ_lim {a a₁ e e₁ c : Ordinal.{0}} (ch : Chain5 a a₁ e e₁ c)
    (L₀ : Legal Fact e c true (pinned a a₁ e e₁ c))
    (ES : ExtSucc Fact e c true (pinned a a₁ e e₁ c))
    (EL : ExtLim Fact e c true (pinned a a₁ e e₁ c)) : Fact [a, a₁, e, e₁, c] 2 :=
  fact_of_ext ch L₀ ((ext_iff_succ_lim _).2 ⟨ES, EL⟩)

end Ordinals

end ExtProblem
end LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.ExtProblem in
#print axioms legal_sUnion
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.ExtProblem in
#print axioms total_iff_strategy
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.ExtProblem in
#print axioms fact_iff_total
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.ExtProblem in
#print axioms fact_iff_strategy
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.ExtProblem in
#print axioms fact_of_ext
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.ExtProblem in
#print axioms not_fact_of_trap
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.ExtProblem in
#print axioms fact_iff_no_trap
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.ExtProblem in
#print axioms ext_iff_succ_lim
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.ExtProblem in
#print axioms fact_of_succ_lim
