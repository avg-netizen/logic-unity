import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoParam

/-!
# The iterate with its image measure is a structure of the same kind

`Fam g F`, `Fas T S`: the function F on the iterate, or the relation S, has the name g, or T, with parameters
from the iterate. `imageD`: the image measure as a filter on the iterate.
`Rich M I`: every large set of the iterate along I has a member. This is needed for the filter to be proper,
and for nothing else. It holds if M has definable choice (`rich_of_choice`), and without choice if I is not
empty and has no last element (`rich_of_noMax`).
`iterate`: the structure. `iterate_choice`: it has definable choice if M has it. `iterate_constants`: it has
all constants, whether M has them or not.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Measured
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) {I : Type v} [LinearOrder I] {n : ℕ}

/-- The values of the chosen names. -/
noncomputable abbrev vals {J : Type w} (p : J → M.Iter I) (s : I → Ω) : J → Ω := fun k => M.nm (p k) s

/-- F has the name g. -/
def Fam (g : (I ⊕ₗ Fin n → Ω) → Ω) (F : (Fin n → M.Iter I) → M.Iter I) : Prop :=
  ∀ p, M.ae {s : I → Ω | M.nm (F p) s = g (join s (M.vals p s))}

/-- S has the name T. -/
def Fas (T : Set (I ⊕ₗ Fin n → Ω)) (S : Set (Fin n → M.Iter I)) : Prop :=
  ∀ p, p ∈ S ↔ M.ae {s : I → Ω | join s (M.vals p s) ∈ T}

variable {M}

/-- Names of the entries of a joined point. -/
theorem join_names {J : Type w} [LinearOrder J] (q : J → M.Iter I) (k : I ⊕ₗ J) :
    (fun s : I → Ω => join s (M.vals q s) k) ∈ M.names I := by
  rcases lex_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact M.coord_names i
  · exact M.nm_mem _

theorem tame_at {J : Type w} [LinearOrder J] {T : Set (I ⊕ₗ J → Ω)} (h : M.Tame T) (p : J → M.Iter I) :
    M.Tame {s : I → Ω | join s (M.vals p s) ∈ T} := h.subst fun k => join_names p k

theorem names_at {J : Type w} [LinearOrder J] {g : (I ⊕ₗ J → Ω) → Ω} (h : g ∈ M.names (I ⊕ₗ J))
    (p : J → M.Iter I) : (fun s : I → Ω => g (join s (M.vals p s))) ∈ M.names I :=
  names_subst h fun k => join_names p k

theorem vals_snoc (p : Fin n → M.Iter I) (x : M.Iter I) (s : I → Ω) :
    M.vals (sn p x) s = sn (M.vals p s) (M.nm x s) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [sn, vals]

/-- The section at p of a set with n+1 further variables, as a set with one further variable. -/
def cut (T : Set (I ⊕ₗ Fin (n+1) → Ω)) (p : Fin n → M.Iter I) : Set (I ⊕ₗ Fin 1 → Ω) :=
  {t | join (fun i => t (Sum.inlₗ i)) (sn (M.vals p fun i => t (Sum.inlₗ i)) (t (Sum.inrₗ 0))) ∈ T}

theorem put_cut (T : Set (I ⊕ₗ Fin (n+1) → Ω)) (p : Fin n → M.Iter I) (s : I → Ω) (x : Ω) :
    put s x ∈ cut T p ↔ join s (sn (M.vals p s) x) ∈ T := Iff.rfl

theorem cut_names (p : Fin n → M.Iter I) (k : I ⊕ₗ Fin (n+1)) :
    (fun t : I ⊕ₗ Fin 1 → Ω => join (fun i => t (Sum.inlₗ i))
      (sn (M.vals p fun i => t (Sum.inlₗ i)) (t (Sum.inrₗ 0))) k) ∈ M.names (I ⊕ₗ Fin 1) := by
  rcases lex_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact M.coord_names _
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [sn] using M.coord_names (Sum.inrₗ (0 : Fin 1) : I ⊕ₗ Fin 1)
    · simpa [sn] using names_reindex (M.nm_mem (p j)) (Sum.inlₗ : I → I ⊕ₗ Fin 1)

theorem tame_cut {T : Set (I ⊕ₗ Fin (n+1) → Ω)} (h : M.Tame T) (p : Fin n → M.Iter I) : M.Tame (cut T p) :=
  h.subst fun k => cut_names p k

variable (M)

/-- Members of a set with one further variable. -/
def mem1 (T : Set (I ⊕ₗ Fin 1 → Ω)) : Set (M.Iter I) := {x | M.ae {s : I → Ω | put s (M.nm x s) ∈ T}}

/-- Its image measure. -/
def big1 (T : Set (I ⊕ₗ Fin 1 → Ω)) : Prop := M.ae {s : I → Ω | {x | put s x ∈ T} ∈ M.D}

variable (I) in
/-- Every large set of the iterate has a member. -/
def Rich : Prop := ∀ T : Set (I ⊕ₗ Fin 1 → Ω), M.Tame T → M.big1 T → (M.mem1 T).Nonempty

theorem rich_of_choice (ch : M.Choice) : M.Rich I := by
  intro T hT b
  obtain ⟨g, hg, c⟩ := names_choice ch hT
  refine ⟨M.el g hg, AE.mono (AE.inter b (M.nm_el hg)) ?_⟩
  rintro s ⟨m, e⟩
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (show {x | put s x ∈ T} ∈ M.D from m)
  have e : M.nm (M.el g hg) s = g s := e
  change put s (M.nm (M.el g hg) s) ∈ T
  rw [e]; exact c s x hx

theorem rich_of_noMax [Nonempty I] [NoMaxOrder I] : M.Rich I := by
  classical
  intro T hT b
  rcases hT.last with ⟨T', h', e⟩ | ⟨m, R, a, hR, e⟩
  · obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨M.seed i, AE.mono b fun s m => ?_⟩
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (show {x | put s x ∈ T} ∈ M.D from m)
    exact (e _ _).mpr ((e _ _).mp hx)
  · obtain ⟨i, hi⟩ : ∃ i, ∀ k, a k < i := by
      obtain ⟨j, hj⟩ := (Finset.univ.image a).exists_le
      obtain ⟨i, hi⟩ := exists_gt j
      exact ⟨i, fun k => (hj _ (Finset.mem_image_of_mem a (Finset.mem_univ k))).trans_lt hi⟩
    refine ⟨M.seed i, ?_⟩
    have := (M.seed_mem_iff hR a hi).mpr (AE.mono b fun s m => by
      change {x | sn (s ∘ a) x ∈ R} ∈ M.D
      simpa only [mem_setOf_eq, e] using m)
    exact AE.mono this fun s m => (e _ _).mpr m

variable {M} in
theorem tame_univ : M.Tame (univ : Set (I → Ω)) := by
  obtain ⟨R, hR⟩ := M.rel_nonempty 0
  have h : M.Tame {s : I → Ω | s ∘ Fin.elim0 ∈ R} := ⟨0, R, Fin.elim0, hR, rfl⟩
  have := (h.compl.inter h).compl
  rwa [compl_inter_self, compl_empty] at this

variable (I) in
/-- **The image measure.** -/
def imageD : Filter (M.Iter I) where
  sets := {X | ∃ T, M.Tame T ∧ M.big1 T ∧ M.mem1 T ⊆ X}
  univ_sets := by
    exact ⟨univ, tame_univ, ae_of_forall _ fun s => by simp, subset_univ _⟩
  sets_of_superset := by
    rintro X Y ⟨T, h, b, s⟩ xy
    exact ⟨T, h, b, s.trans xy⟩
  inter_sets := by
    rintro X Y ⟨T, h, b, s⟩ ⟨T', h', b', s'⟩
    refine ⟨T ∩ T', h.inter h', AE.mono (AE.inter b b') fun s m => Filter.inter_mem m.1 m.2, ?_⟩
    intro x hx
    exact ⟨s (AE.mono hx fun _ m => m.1), s' (AE.mono hx fun _ m => m.2)⟩

variable {M}

theorem big1_compl {T : Set (I ⊕ₗ Fin 1 → Ω)} (h : M.Tame T) : M.big1 Tᶜ ↔ ¬ M.big1 T := by
  unfold big1
  rw [← M.ae_compl h.amen]
  have e : {s : I → Ω | {x | put s x ∈ Tᶜ} ∈ M.D} = {s : I → Ω | {x | put s x ∈ T} ∈ M.D}ᶜ := by
    ext s
    refine ⟨fun h1 h2 => ?_, fun h' => (h.decide s).resolve_left h'⟩
    obtain ⟨x, m, m'⟩ := Filter.nonempty_of_mem (Filter.inter_mem h1 h2)
    exact m m'
  rw [e]

theorem mem1_compl {T : Set (I ⊕ₗ Fin 1 → Ω)} (h : M.Tame T) : M.mem1 Tᶜ = (M.mem1 T)ᶜ := by
  ext x
  exact M.ae_compl (tame_at h fun _ => x)

theorem imageD_neBot (r : M.Rich I) : (M.imageD I).NeBot := by
  refine Filter.neBot_iff.mpr fun e => ?_
  have h : (∅ : Set (M.Iter I)) ∈ M.imageD I := by rw [e]; exact Filter.mem_bot
  obtain ⟨T, hT, b, s⟩ := h
  obtain ⟨x, hx⟩ := r T hT b
  exact s hx

/-- The condition `Rich` says exactly that the image measure is a proper filter. -/
theorem imageD_neBot_iff : (M.imageD I).NeBot ↔ M.Rich I := by
  refine ⟨fun h T hT b => ?_, imageD_neBot⟩
  exact Filter.nonempty_of_mem (show M.mem1 T ∈ M.imageD I from ⟨T, hT, b, subset_rfl⟩)

/-- The filter tests the image measure of the named sets. -/
theorem mem_imageD (r : M.Rich I) {T : Set (I ⊕ₗ Fin 1 → Ω)} (h : M.Tame T) :
    M.mem1 T ∈ M.imageD I ↔ M.big1 T := by
  refine ⟨fun m => ?_, fun b => ⟨T, h, b, subset_rfl⟩⟩
  by_contra b
  have m' : M.mem1 Tᶜ ∈ M.imageD I := ⟨_, h.compl, (big1_compl h).mpr b, subset_rfl⟩
  have := imageD_neBot r
  obtain ⟨x, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem m m')
  rw [mem1_compl h] at h2
  exact h2 h1

/-- The section of a named relation. -/
theorem section_eq {T : Set (I ⊕ₗ Fin (n+1) → Ω)} {S : Set (Fin (n+1) → M.Iter I)} (h : M.Fas T S)
    (p : Fin n → M.Iter I) : {x | sn p x ∈ S} = M.mem1 (cut T p) := by
  ext x
  refine (h _).trans ?_
  simp only [vals_snoc]; rfl

theorem section_large (r : M.Rich I) {T : Set (I ⊕ₗ Fin (n+1) → Ω)} (hT : M.Tame T)
    {S : Set (Fin (n+1) → M.Iter I)} (h : M.Fas T S) (p : Fin n → M.Iter I) :
    {x | sn p x ∈ S} ∈ M.imageD I ↔ M.ae {s : I → Ω | {x | join s (sn (M.vals p s) x) ∈ T} ∈ M.D} := by
  rw [section_eq h, mem_imageD r (tame_cut hT p)]; rfl

/-- A function of names gives a function on the iterate. -/
noncomputable def app {g : (I ⊕ₗ Fin n → Ω) → Ω} (h : g ∈ M.names (I ⊕ₗ Fin n)) (p : Fin n → M.Iter I) : M.Iter I :=
  M.el _ (names_at h p)

theorem app_fam {g : (I ⊕ₗ Fin n → Ω) → Ω} (h : g ∈ M.names (I ⊕ₗ Fin n)) : M.Fam g (app h) :=
  fun _ => M.nm_el _

theorem fam_eq {g : (I ⊕ₗ Fin n → Ω) → Ω} (h : g ∈ M.names (I ⊕ₗ Fin n)) {F : (Fin n → M.Iter I) → M.Iter I}
    (e : M.Fam g F) : F = app h := by
  funext p
  exact (M.el_nm _).symm.trans (M.el_eq.mpr (e p))

/-- Names of the variables of a set after substitution of names with parameters. -/
def subs {J : Type w} {m : ℕ} (g : Fin m → (I ⊕ₗ J → Ω) → Ω) (t : I ⊕ₗ J → Ω) : I ⊕ₗ Fin m → Ω :=
  join (fun i => t (Sum.inlₗ i)) fun k => g k t

theorem subs_names {J : Type w} [LinearOrder J] {m : ℕ} {g : Fin m → (I ⊕ₗ J → Ω) → Ω}
    (h : ∀ k, g k ∈ M.names (I ⊕ₗ J)) (k : I ⊕ₗ Fin m) : (fun t => subs g t k) ∈ M.names (I ⊕ₗ J) := by
  rcases lex_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact M.coord_names _
  · exact h j

theorem vals_fam {m : ℕ} {g : Fin m → (I ⊕ₗ Fin n → Ω) → Ω} {F : Fin m → (Fin n → M.Iter I) → M.Iter I}
    (h : ∀ k, M.Fam (g k) (F k)) (p : Fin n → M.Iter I) :
    M.ae {s : I → Ω | join s (M.vals (fun k => F k p) s) = subs g (join s (M.vals p s))} := by
  have all : M.ae {s : I → Ω | ∀ k, M.nm (F k p) s = g k (join s (M.vals p s))} := by
    rw [← mem_prod]
    exact Filter.eventually_all.mpr fun k => h k p
  refine AE.mono all fun s (m : ∀ k, _) => ?_
  change join s (fun k => M.nm (F k p) s) = join s fun k => g k (join s (M.vals p s))
  rw [funext m]

theorem ae_congr {A B C : Set (I → Ω)} (h : M.ae C) (e : ∀ s ∈ C, (s ∈ A ↔ s ∈ B)) : M.ae A ↔ M.ae B :=
  ⟨fun m => AE.mono (AE.inter h m) fun s x => (e s x.1).mp x.2,
    fun m => AE.mono (AE.inter h m) fun s x => (e s x.1).mpr x.2⟩

theorem fas_pull {m : ℕ} {T : Set (I ⊕ₗ Fin m → Ω)} {S : Set (Fin m → M.Iter I)}
    {g : Fin m → (I ⊕ₗ Fin n → Ω) → Ω} {F : Fin m → (Fin n → M.Iter I) → M.Iter I} (hS : M.Fas T S)
    (h : ∀ k, M.Fam (g k) (F k)) : M.Fas {t | subs g t ∈ T} {p | (fun k => F k p) ∈ S} := by
  intro p
  refine (hS _).trans (ae_congr (vals_fam h p) fun s e => ?_)
  have e : join s (M.vals (fun k => F k p) s) = subs g (join s (M.vals p s)) := e
  change join s (M.vals (fun k => F k p) s) ∈ T ↔ subs g (join s (M.vals p s)) ∈ T
  rw [e]

theorem fas_lt {g g' : (I ⊕ₗ Fin n → Ω) → Ω} {F F' : (Fin n → M.Iter I) → M.Iter I} (h : M.Fam g F)
    (h' : M.Fam g' F') : M.Fas {t | g t < g' t} {p | F p < F' p} := by
  intro p
  change F p < F' p ↔ _
  rw [← M.el_nm (F p), ← M.el_nm (F' p), M.el_lt]
  refine ae_congr (AE.inter (h p) (h' p)) fun s e => ?_
  obtain ⟨e, e'⟩ := e
  have e : M.nm (F p) s = _ := e
  have e' : M.nm (F' p) s = _ := e'
  simp only [mem_setOf_eq, e, e']

theorem fas_compl {T : Set (I ⊕ₗ Fin n → Ω)} (hT : M.Tame T) {S : Set (Fin n → M.Iter I)} (h : M.Fas T S) :
    M.Fas Tᶜ Sᶜ := by
  intro p
  exact (not_congr (h p)).trans (M.ae_compl (tame_at hT p)).symm

theorem fas_inter {T T' : Set (I ⊕ₗ Fin n → Ω)} {S S' : Set (Fin n → M.Iter I)} (h : M.Fas T S)
    (h' : M.Fas T' S') : M.Fas (T ∩ T') (S ∩ S') := by
  intro p
  exact (and_congr (h p) (h' p)).trans ⟨fun m => AE.inter m.1 m.2,
    fun m => ⟨AE.mono m fun _ x => x.1, AE.mono m fun _ x => x.2⟩⟩

/-- The set of the pairs (s, t) for which almost all x are in the section, as one with n further variables. -/
theorem tame_large {T : Set (I ⊕ₗ Fin (n+1) → Ω)} (h : M.Tame T) :
    M.Tame {t : I ⊕ₗ Fin n → Ω | {x | join (fun i => t (Sum.inlₗ i))
      (sn (fun k => t (Sum.inrₗ k)) x) ∈ T} ∈ M.D} := by
  have := h.subst (J := (I ⊕ₗ Fin n) ⊕ₗ Fin 1)
    (q := fun k t => join (fun i => t (Sum.inlₗ (Sum.inlₗ i)))
      (sn (fun k => t (Sum.inlₗ (Sum.inrₗ k))) (t (Sum.inrₗ 0))) k) (fun k => by
        rcases lex_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact M.coord_names _
        · refine Fin.lastCases ?_ (fun j => ?_) j
          · simpa [sn] using M.coord_names (Sum.inrₗ (0 : Fin 1) : (I ⊕ₗ Fin n) ⊕ₗ Fin 1)
          · simpa [sn] using M.coord_names (Sum.inlₗ (Sum.inrₗ j) : (I ⊕ₗ Fin n) ⊕ₗ Fin 1))
  exact this.amen

/-- **Pressing down on the iterate.** -/
theorem image_press (r : M.Rich I) {g : (I ⊕ₗ Fin (n+1) → Ω) → Ω} (hg : g ∈ M.names (I ⊕ₗ Fin (n+1)))
    {F : (Fin (n+1) → M.Iter I) → M.Iter I} (hF : M.Fam g F) :
    ∃ k, ∃ hk : k ∈ M.names (I ⊕ₗ Fin n), ∀ p : Fin n → M.Iter I,
      {x | F (sn p x) < x} ∈ M.imageD I → {x | F (sn p x) = app hk p} ∈ M.imageD I := by
  -- g with the last variable set apart
  let q : I ⊕ₗ Fin (n+1) → ((I ⊕ₗ Fin n) ⊕ₗ Fin 1 → Ω) → Ω := fun k t =>
    join (fun i => t (Sum.inlₗ (Sum.inlₗ i))) (sn (fun k => t (Sum.inlₗ (Sum.inrₗ k))) (t (Sum.inrₗ 0))) k
  have hq (k) : q k ∈ M.names ((I ⊕ₗ Fin n) ⊕ₗ Fin 1) := by
    rcases lex_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact M.coord_names _
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [sn, q] using M.coord_names (Sum.inrₗ (0 : Fin 1) : (I ⊕ₗ Fin n) ⊕ₗ Fin 1)
      · simpa [sn, q] using M.coord_names (Sum.inlₗ (Sum.inrₗ j) : (I ⊕ₗ Fin n) ⊕ₗ Fin 1)
  obtain ⟨k, hk, pr⟩ := names_press (names_subst hg hq)
  refine ⟨k, hk, fun p l => ?_⟩
  have co : M.Fam (fun t : I ⊕ₗ Fin (n+1) → Ω => t (Sum.inrₗ (Fin.last n))) fun p => p (Fin.last n) :=
    fun p => ae_of_forall _ fun s => rfl
  have ho : (fun t : I ⊕ₗ Fin (n+1) → Ω => k fun j => join (fun i => t (Sum.inlₗ i))
      (fun j => t (Sum.inrₗ j.castSucc)) j) ∈ M.names (I ⊕ₗ Fin (n+1)) := names_subst hk fun j => by
    rcases lex_cases j with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> exact M.coord_names _
  have old : M.Fam (fun t : I ⊕ₗ Fin (n+1) → Ω => k fun j => join (fun i => t (Sum.inlₗ i))
      (fun j => t (Sum.inrₗ j.castSucc)) j) fun p => app hk (p ∘ Fin.castSucc) := fun p => app_fam hk _
  have tl : M.Tame {t : I ⊕ₗ Fin (n+1) → Ω | g t < t (Sum.inrₗ (Fin.last n))} := M.tame_lt hg (M.coord_names _)
  have te : M.Tame ({t : I ⊕ₗ Fin (n+1) → Ω | g t < k fun j => join (fun i => t (Sum.inlₗ i))
      (fun j => t (Sum.inrₗ j.castSucc)) j}ᶜ ∩ {t : I ⊕ₗ Fin (n+1) → Ω | (k fun j =>
        join (fun i => t (Sum.inlₗ i)) (fun j => t (Sum.inrₗ j.castSucc)) j) < g t}ᶜ) :=
    (M.tame_lt hg ho).compl.inter (M.tame_lt ho hg).compl
  have l1 := (section_large r tl (fas_lt hF co) p).mp (by simpa [sn] using l)
  have goal := (section_large r te (fas_inter (fas_compl (M.tame_lt hg ho) (fas_lt hF old))
    (fas_compl (M.tame_lt ho hg) (fas_lt old hF))) p).mpr (AE.mono l1 fun s m => by
      have m1 : {x | g (join s (sn (M.vals p s) x)) < x} ∈ M.D := by simpa [sn] using m
      have m2 := pr (join s (M.vals p s)) m1
      refine Filter.mem_of_superset m2 fun x hx => ?_
      have hx : g (join s (sn (M.vals p s) x)) = k (join s (M.vals p s)) := hx
      have e : (fun j => join (fun i => join s (sn (M.vals p s) x) (Sum.inlₗ i))
          (fun j => join s (sn (M.vals p s) x) (Sum.inrₗ j.castSucc)) j) = join s (M.vals p s) := by
        change join s (fun j : Fin n => sn (M.vals p s) x j.castSucc) = _
        congr 1
        funext j; simp [sn]
      constructor
      · change ¬ g _ < k _
        rw [e, hx]; exact lt_irrefl _
      · change ¬ k _ < g _
        rw [e, hx]; exact lt_irrefl _)
  refine Filter.mem_of_superset goal fun x hx => ?_
  obtain ⟨h1, h2⟩ := hx
  have h1 : ¬ F (sn p x) < app hk (sn p x ∘ Fin.castSucc) := h1
  have h2 : ¬ app hk (sn p x ∘ Fin.castSucc) < F (sn p x) := h2
  have e : sn p x ∘ Fin.castSucc = p := by funext j; simp [sn]
  rw [e] at h1 h2
  exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)

variable (M I)

/-- **The iterate with its image measure.** -/
def iterate (r : M.Rich I) : Measured (M.Iter I) where
  fn n := {F | ∃ g ∈ M.names (I ⊕ₗ Fin n), M.Fam g F}
  rel n := {S | ∃ T, M.Tame T ∧ M.Fas T S}
  D := M.imageD I
  neBot := imageD_neBot r
  coord i := ⟨_, M.coord_names (Sum.inrₗ i), fun _ => ae_of_forall _ fun _ => rfl⟩
  comp := by
    intro n m f g ⟨f', hf, ef⟩ hg
    choose g' hg' eg using hg
    refine ⟨_, names_subst hf (subs_names hg'), fun p => ?_⟩
    refine AE.mono (AE.inter (ef fun k => g k p) (vals_fam eg p)) ?_
    rintro s ⟨h1, h2⟩
    have h2 : join s (M.vals (fun k => g k p) s) = subs g' (join s (M.vals p s)) := h2
    exact Eq.trans h1 (congrArg f' h2)
  lt := by
    rintro n f g ⟨f', hf, ef⟩ ⟨g', hg, eg⟩
    exact ⟨_, M.tame_lt hf hg, fas_lt ef eg⟩
  compl := by
    rintro n S ⟨T, h, e⟩
    exact ⟨_, h.compl, fas_compl h e⟩
  inter := by
    rintro n S S' ⟨T, h, e⟩ ⟨T', h', e'⟩
    exact ⟨_, h.inter h', fas_inter e e'⟩
  pull := by
    intro n m S F ⟨T, h, e⟩ hF
    choose g hg eg using hF
    exact ⟨_, h.subst (subs_names hg), fas_pull e eg⟩
  tail p := by
    have h : M.Tame {t : I ⊕ₗ Fin 1 → Ω | M.nm p (fun i => t (Sum.inlₗ i)) < t (Sum.inrₗ 0)} :=
      M.tame_lt (names_reindex (M.nm_mem p) _) (M.coord_names _)
    refine ⟨_, h, ae_of_forall _ fun s => M.tail (M.nm p s), fun x hx => ?_⟩
    change p < x
    rw [← M.el_nm p, ← M.el_nm x, M.el_lt]
    exact hx
  decide := by
    rintro n S ⟨T, h, e⟩ p
    by_cases b : M.big1 (cut T p)
    · exact .inl (by rw [section_eq e]; exact (mem_imageD r (tame_cut h p)).mpr b)
    · right
      rw [section_eq e, ← mem1_compl (tame_cut h p)]
      exact (mem_imageD r (tame_cut h p).compl).mpr ((big1_compl (tame_cut h p)).mpr b)
  amen := by
    rintro n S ⟨T, h, e⟩
    exact ⟨_, tame_large h, fun p => section_large r h e p⟩
  press := by
    rintro n F ⟨g, hg, e⟩
    obtain ⟨k, hk, pr⟩ := image_press r hg e
    exact ⟨_, ⟨k, hk, app_fam hk⟩, pr⟩

variable {M I}

/-- **Constants come for free.** -/
theorem iterate_constants (r : M.Rich I) : (M.iterate I r).Constants := fun p =>
  ⟨_, names_reindex (M.nm_mem p) (Sum.inlₗ : I → I ⊕ₗ Fin 0), fun _ => ae_of_forall _ fun _ => rfl⟩

/-- **Definable choice is inherited.** -/
theorem iterate_choice (ch : M.Choice) (r : M.Rich I) : (M.iterate I r).Choice := by
  rintro n S ⟨T, h, e⟩
  -- T with the last variable set apart
  have h' := h.subst (J := (I ⊕ₗ Fin n) ⊕ₗ Fin 1)
    (q := fun k t => join (fun i => t (Sum.inlₗ (Sum.inlₗ i)))
      (sn (fun k => t (Sum.inlₗ (Sum.inrₗ k))) (t (Sum.inrₗ 0))) k) (fun k => by
        rcases lex_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact M.coord_names _
        · refine Fin.lastCases ?_ (fun j => ?_) j
          · simpa [sn] using M.coord_names (Sum.inrₗ (0 : Fin 1) : (I ⊕ₗ Fin n) ⊕ₗ Fin 1)
          · simpa [sn] using M.coord_names (Sum.inlₗ (Sum.inrₗ j) : (I ⊕ₗ Fin n) ⊕ₗ Fin 1))
  obtain ⟨g, hg, c⟩ := names_choice ch h'
  refine ⟨_, ⟨g, hg, app_fam hg⟩, fun p x hx => ?_⟩
  have hx := (e _).mp hx
  refine (e _).mpr (AE.mono (AE.inter hx (app_fam hg p)) ?_)
  rintro s ⟨m, a⟩
  have m : join s (M.vals (sn p x) s) ∈ T := m
  have a : M.nm (app hg p) s = g (join s (M.vals p s)) := a
  change join s (M.vals (sn p (app hg p)) s) ∈ T
  rw [vals_snoc] at m ⊢
  rw [a]
  exact c (join s (M.vals p s)) _ m

end Measured
end LogicUnity.CrossRepo.MainCoitPart
