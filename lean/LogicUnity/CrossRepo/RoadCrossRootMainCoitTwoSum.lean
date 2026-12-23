import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoIterate

/-!
# The iterate along I + J is the iterate along J of the iterate along I

`fubini`: a set named over I ⊕ₗ J is large for M exactly if the set it gives over J is large for the iterate
along I. `sumIso`: the isomorphism of orders. It sends the seeds of J to seeds (`sumIso_inr`), the elements of
the iterate along I to constants (`sumIso_ext`), and commutes with maps of J (`sumIso_map`).
`sumIso_rel`, `sumIso_fn`: it respects every relation and function of M; `sumIso_formula`: hence all formulas.
`Iterable`: all iterates along well-orders are well-ordered. `iterable_iff_countable`: the countable ones
suffice. `iterable_iterate`: the property passes to the iterates along well-orders.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open MixedIter (srt srt_snoc Sup)
open Set FirstOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w x

namespace Measured

section Step
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) {J : Type w} [LinearOrder J]

/-- `ae_snoc` for a set that depends on a finite set of earlier indices. -/
theorem ae_step {F : Finset J} {j : J} (hF : ∀ k ∈ F, k < j) (P : (J → Ω) → Set Ω)
    (hP : ∀ u u', (∀ k ∈ F, u k = u' k) → P u = P u') (l : M.ae {u | P u ∈ M.D}) :
    M.ae {u : J → Ω | u j ∈ P u} := by
  let a := F.orderEmbOfFin rfl
  have ha (k) : a k ∈ F := F.orderEmbOfFin_mem rfl k
  obtain ⟨x0⟩ := Filter.nonempty_of_neBot M.D
  classical
  -- P as a function of the values at F
  let ex (t : Fin F.card → Ω) : J → Ω := fun k => if h : ∃ i, a i = k then t h.choose else x0
  have e (u : J → Ω) : P (ex (u ∘ a)) = P u := by
    refine hP _ _ fun k hk => ?_
    have h : ∃ i, a i = k := by
      have : k ∈ range a := by rw [Finset.range_orderEmbOfFin]; exact hk
      exact this
    simp only [ex, dif_pos h, Function.comp, h.choose_spec]
  have := M.ae_snoc (a := a) (i := j) (fun k => hF _ (ha k)) (fun t => P (ex t)) (AE.mono l fun u m => by
    change P (ex (u ∘ a)) ∈ M.D
    rw [e]; exact m)
  refine AE.mono this fun u m => ?_
  have m : u j ∈ P (ex (u ∘ a)) := m
  rwa [e] at m

end Step

variable {Ω : Type u} [LinearOrder Ω] {M : Measured Ω} {I : Type v} [LinearOrder I] {J : Type v} [LinearOrder J]

/-- A set over I ⊕ₗ J as a set of sample points of the iterate. -/
def lift (M : Measured Ω) (T : Set (I ⊕ₗ J → Ω)) : Set (J → M.Iter I) :=
  {u | M.ae {s : I → Ω | join s (M.vals u s) ∈ T}}

/-- A name over I ⊕ₗ J uses finitely many places of J. -/
theorem split {n : ℕ} (a : Fin n → I ⊕ₗ J) : ∃ (m : ℕ) (b : Fin m → J) (c : Fin n → I ⊕ₗ Fin m),
    ∀ (s : I → Ω) (t : J → Ω), join s t ∘ a = join s (t ∘ b) ∘ c := by
  classical
  let G : Finset J := Finset.univ.biUnion fun k => Sum.elim (fun _ => ∅) (fun j => {j}) (ofLex (a k))
  let b := G.orderEmbOfFin rfl
  have ex (k : Fin n) : ∃ c : I ⊕ₗ Fin G.card, ∀ (s : I → Ω) (t : J → Ω), join s t (a k) = join s (t ∘ b) c := by
    rcases lex_cases (a k) with ⟨i, e⟩ | ⟨j, e⟩
    · exact ⟨Sum.inlₗ i, fun s t => by rw [e]; rfl⟩
    · have hj : j ∈ G := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, by rw [e]; exact Finset.mem_singleton_self j⟩
      have : j ∈ range b := by rw [Finset.range_orderEmbOfFin]; exact hj
      obtain ⟨l, hl⟩ := this
      exact ⟨Sum.inrₗ l, fun s t => by rw [e]; change t j = t (b l); rw [hl]⟩
  choose c hc using ex
  exact ⟨_, b, c, fun s t => funext fun k => hc k s t⟩

variable (r : M.Rich I)

theorem lift_tame {T : Set (I ⊕ₗ J → Ω)} (h : M.Tame T) : (M.iterate I r).Tame (lift M T) := by
  obtain ⟨n, R, a, hR, rfl⟩ := h
  obtain ⟨m, b, c, e⟩ := split (Ω := Ω) a
  refine ⟨m, {p | M.ae {s : I → Ω | join s (M.vals p s) ∈ {t | t ∘ c ∈ R}}}, b,
    ⟨_, ⟨n, R, c, hR, rfl⟩, fun p => Iff.rfl⟩, ?_⟩
  ext u
  change M.ae {s : I → Ω | join s (M.vals u s) ∘ a ∈ R} ↔ M.ae {s : I → Ω | join s (M.vals u s ∘ b) ∘ c ∈ R}
  simp only [e]

theorem lift_compl {T : Set (I ⊕ₗ J → Ω)} (h : M.Tame T) : lift M Tᶜ = (lift M T)ᶜ := by
  ext u
  exact M.ae_compl (tame_at h u)

/-- One direction, by induction on the length of an increasing tuple. -/
theorem fubini_aux : ∀ {n : ℕ} {R : Set (Fin n → Ω)} {a : Fin n → I ⊕ₗ J}, R ∈ M.rel n → StrictMono a →
    M.ae {s : I ⊕ₗ J → Ω | s ∘ a ∈ R} → (M.iterate I r).ae (lift M {s : I ⊕ₗ J → Ω | s ∘ a ∈ R}) := by
  -- if no index of J occurs, there is nothing to iterate
  have low {n : ℕ} {R : Set (Fin n → Ω)} (b : Fin n → I) (hR : R ∈ M.rel n)
      (h : M.ae {s : I ⊕ₗ J → Ω | s ∘ (fun k => Sum.inlₗ (b k)) ∈ R}) :
      (M.iterate I r).ae (lift M {s : I ⊕ₗ J → Ω | s ∘ (fun k => Sum.inlₗ (b k)) ∈ R}) := by
    refine ae_of_forall _ fun u => ?_
    exact (M.ae_map_iff (σ := (Sum.inlₗ : I → I ⊕ₗ J)) Sum.Lex.inl_strictMono ⟨n, R, b, hR, rfl⟩).mp h
  intro n
  induction n with
  | zero =>
    intro R a hR ha h
    have e : a = fun k => Sum.inlₗ ((fun k => k.elim0 : Fin 0 → I) k) := funext fun k => k.elim0
    rw [e] at h ⊢
    exact low _ hR h
  | succ n ih =>
    intro R a hR ha h
    rcases lex_cases (a (Fin.last n)) with ⟨i, hi⟩ | ⟨j, hj⟩
    · have all (k) : ∃ i, a k = Sum.inlₗ i := by
        rcases lex_cases (a k) with e | ⟨j, e⟩
        · exact e
        · have := ha.monotone (Fin.le_last k)
          rw [hi, e] at this
          exact absurd this Sum.Lex.not_inr_le_inl
      choose b hb using all
      obtain rfl : a = fun k => Sum.inlₗ (b k) := funext hb
      exact low b hR h
    · have lt : ∀ k, (a ∘ Fin.castSucc) k < a (Fin.last n) := fun k => ha (Fin.castSucc_lt_last k)
      have h1 := (M.ae_last (a := a ∘ Fin.castSucc) hR lt).mp (AE.mono h fun s m => by
        change sn (s ∘ a ∘ Fin.castSucc) (s (a (Fin.last n))) ∈ R
        rw [sn_comp]; exact m)
      have h2 := ih (M.amen hR) (ha.comp Fin.strictMono_castSucc) h1
      obtain ⟨m, b, c, e⟩ := split (Ω := Ω) (a ∘ Fin.castSucc)
      -- the section, with the parameters from u
      let T (u : J → M.Iter I) : Set (I ⊕ₗ Fin 1 → Ω) :=
        {t | sn (join (fun i => t (Sum.inlₗ i)) (M.vals u fun i => t (Sum.inlₗ i)) ∘ a ∘ Fin.castSucc)
          (t (Sum.inrₗ 0)) ∈ R}
      have hT (u) : M.Tame (T u) := by
        have := M.tame_names hR (Fin.lastCases (motive := fun _ => (I ⊕ₗ Fin 1 → Ω) → Ω)
          (fun t => t (Sum.inrₗ 0)) fun k t => join (fun i => t (Sum.inlₗ i))
            (M.vals u fun i => t (Sum.inlₗ i)) (a k.castSucc)) (fun k => by
          refine Fin.lastCases ?_ (fun k => ?_) k
          · simpa using M.coord_names _
          · simpa using names_reindex (join_names u (a k.castSucc)) (Sum.inlₗ : I → I ⊕ₗ Fin 1))
        convert this using 1
        ext t
        refine iff_of_eq (congrArg (· ∈ R) ?_)
        funext k
        refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [sn]
      have h3 : (M.iterate I r).ae {u : J → M.Iter I | M.mem1 (T u) ∈ (M.iterate I r).D} :=
        AE.mono h2 fun u m => (mem_imageD r (hT u)).mpr m
      -- the indices of J that occur earlier
      let G : Finset J := Finset.univ.biUnion fun k : Fin n =>
        Sum.elim (fun _ => ∅) (fun j => {j}) (ofLex (a k.castSucc))
      have mG (k : Fin n) (j' : J) (e : a k.castSucc = Sum.inrₗ j') : j' ∈ G :=
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, by rw [e]; exact Finset.mem_singleton_self j'⟩
      have hG : ∀ k ∈ G, k < j := by
        intro j' hj'
        obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hj'
        rcases lex_cases (a k.castSucc) with ⟨i, e⟩ | ⟨j2, e⟩
        · rw [e] at hk; exact absurd hk (Finset.notMem_empty _)
        · rw [e] at hk
          obtain rfl : j' = j2 := Finset.mem_singleton.mp hk
          have := ha (Fin.castSucc_lt_last k)
          rw [e, hj] at this
          exact Sum.Lex.inr_lt_inr_iff.mp this
      have h4 := (M.iterate I r).ae_step hG (fun u => M.mem1 (T u)) (fun u u' eq => by
        have : T u = T u' := by
          ext t
          refine iff_of_eq (congrArg (· ∈ R) (congrArg (sn · _) ?_))
          funext k
          change join _ (M.vals u _) (a k.castSucc) = join _ (M.vals u' _) (a k.castSucc)
          rcases lex_cases (a k.castSucc) with ⟨i, e⟩ | ⟨j2, e⟩
          · rw [e]; rfl
          · rw [e]
            change M.nm (u j2) _ = M.nm (u' j2) _
            rw [eq _ (mG k j2 e)]
        rw [this]) h3
      refine AE.mono h4 fun u m => AE.mono (show M.ae _ from m) fun s x => ?_
      have x : sn (join s (M.vals u s) ∘ a ∘ Fin.castSucc) (M.nm (u j) s) ∈ R := x
      change join s (M.vals u s) ∘ a ∈ R
      have : join s (M.vals u s) (a (Fin.last n)) = M.nm (u j) s := by rw [hj]; rfl
      rwa [← this, sn_comp] at x

/-- **The product over I ⊕ₗ J is the product over J of the product over I.** -/
theorem fubini {T : Set (I ⊕ₗ J → Ω)} (h : M.Tame T) : (M.iterate I r).ae (lift M T) ↔ M.ae T := by
  have one {T : Set (I ⊕ₗ J → Ω)} (h : M.Tame T) (m : M.ae T) : (M.iterate I r).ae (lift M T) := by
    obtain ⟨n, R, a, hR, ha, rfl⟩ := h.increasing
    exact fubini_aux r hR ha m
  refine ⟨fun m => ?_, one h⟩
  by_contra c
  have := one h.compl ((M.ae_compl h).mpr c)
  rw [lift_compl h] at this
  exact ((M.iterate I r).ae_compl (lift_tame r h)).mp this m

/-! ### The isomorphism -/

/-- A name over I ⊕ₗ J gives a name of the iterate over J. -/
noncomputable def up {g : (I ⊕ₗ J → Ω) → Ω} (h : g ∈ M.names (I ⊕ₗ J)) (u : J → M.Iter I) : M.Iter I :=
  M.el _ (names_at h u)

theorem up_names {g : (I ⊕ₗ J → Ω) → Ω} (h : g ∈ M.names (I ⊕ₗ J)) : up h ∈ (M.iterate I r).names J := by
  obtain ⟨n, f, a, hf, rfl⟩ := id h
  obtain ⟨m, b, c, e⟩ := split (Ω := Ω) a
  have hg : (fun t : I ⊕ₗ Fin m → Ω => f (t ∘ c)) ∈ M.names (I ⊕ₗ Fin m) := ⟨n, f, c, hf, rfl⟩
  refine ⟨m, app hg, b, ⟨_, hg, app_fam hg⟩, ?_⟩
  funext u
  refine M.el_congr ?_ _ _
  funext s
  change f (join s (M.vals u s) ∘ a) = f (join s (M.vals (u ∘ b) s) ∘ c)
  rw [e]; rfl

/-- Two names compare over I ⊕ₗ J as they compare in the iterate. -/
theorem up_rel {g g' : (I ⊕ₗ J → Ω) → Ω} (h : g ∈ M.names (I ⊕ₗ J)) (h' : g' ∈ M.names (I ⊕ₗ J)) :
    (M.iterate I r).ae {u | up h u < up h' u} ↔ M.ae {s | g s < g' s} := by
  rw [← fubini r (M.tame_lt h h')]
  have : {u : J → M.Iter I | up h u < up h' u} = lift M {s | g s < g' s} := by
    ext u; exact M.el_lt
  rw [this]

theorem up_eq {g g' : (I ⊕ₗ J → Ω) → Ω} (h : g ∈ M.names (I ⊕ₗ J)) (h' : g' ∈ M.names (I ⊕ₗ J))
    (e : M.ae {s | g s = g' s}) : (M.iterate I r).el _ (up_names r h) = (M.iterate I r).el _ (up_names r h') := by
  refine le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_)
  · obtain ⟨s, a, b⟩ := M.ae_ne (AE.inter ((up_rel r h' h).mp ((M.iterate I r).el_lt.mp l)) e)
    exact absurd (show g' s < g s from a) (not_lt.mpr (le_of_eq b))
  · obtain ⟨s, a, b⟩ := M.ae_ne (AE.inter ((up_rel r h h').mp ((M.iterate I r).el_lt.mp l)) e)
    exact absurd (show g s < g' s from a) (not_lt.mpr (ge_of_eq b))

/-- The map from the iterate along I ⊕ₗ J. -/
noncomputable def sumMap (p : M.Iter (I ⊕ₗ J)) : (M.iterate I r).Iter J :=
  (M.iterate I r).el _ (up_names r (M.nm_mem p))

theorem sumMap_el {g : (I ⊕ₗ J → Ω) → Ω} (h : g ∈ M.names (I ⊕ₗ J)) :
    sumMap r (M.el g h) = (M.iterate I r).el _ (up_names r h) := up_eq r _ _ (M.nm_el h)

theorem sumMap_strict : StrictMono (sumMap (J := J) r) := by
  intro p q h
  rw [← M.el_nm p, ← M.el_nm q, el_lt] at h
  exact (M.iterate I r).el_lt.mpr ((up_rel r (M.nm_mem p) (M.nm_mem q)).mpr h)

theorem sumMap_onto : Function.Surjective (sumMap (J := J) r) := by
  intro q
  obtain ⟨m, F, b, ⟨g, hg, e⟩, h⟩ := (M.iterate I r).nm_mem q
  let σ : I ⊕ₗ Fin m → I ⊕ₗ J := fun k => join (fun i => Sum.inlₗ i) (fun j => Sum.inrₗ (b j)) k
  have hn := names_reindex hg σ
  refine ⟨M.el _ hn, ?_⟩
  rw [sumMap_el, ← (M.iterate I r).el_nm q]
  refine (M.iterate I r).el_congr ?_ _ _
  rw [h]
  funext u
  refine (M.el_congr ?_ _ (names_at hg (u ∘ b))).trans (congrFun (fam_eq hg e) (u ∘ b)).symm
  funext s
  refine congrArg g (funext fun k => ?_)
  rcases lex_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rfl

variable (J) in
/-- **The iterate along I ⊕ₗ J is the iterate along J of the iterate along I.** -/
noncomputable def sumIso : M.Iter (I ⊕ₗ J) ≃o (M.iterate I r).Iter J :=
  StrictMono.orderIsoOfSurjective (sumMap r) (sumMap_strict r) (sumMap_onto r)

theorem sumIso_el {g : (I ⊕ₗ J → Ω) → Ω} (h : g ∈ M.names (I ⊕ₗ J)) :
    sumIso J r (M.el g h) = (M.iterate I r).el _ (up_names r h) := sumMap_el r h

/-- The seeds of the second part go to the seeds. -/
theorem sumIso_inr (j : J) : sumIso J r (M.seed (Sum.inrₗ j)) = (M.iterate I r).seed j := by
  refine (sumIso_el r _).trans ((M.iterate I r).el_congr ?_ _ _)
  funext u
  exact M.el_nm (u j)

/-- The first iterate goes to the constants, along the embedding of stages. -/
theorem sumIso_ext (p : M.Iter I) :
    sumIso J r (M.ext (σ := (Sum.inlₗ : I → I ⊕ₗ J)) Sum.Lex.inl_strictMono p) =
      const J (iterate_constants r) p := by
  refine (sumIso_el r _).trans ((M.iterate I r).el_congr ?_ _ _)
  funext u
  exact M.el_nm p

theorem sumIso_inl (i : I) :
    sumIso J r (M.seed (Sum.inlₗ i)) = const J (iterate_constants r) (M.seed i) := by
  rw [← sumIso_ext, M.ext_seed]

section Maps
variable {K : Type v} [LinearOrder K] {σ : J → K}

theorem sum_strict (hσ : StrictMono σ) :
    StrictMono (fun k : I ⊕ₗ J => join (fun i => Sum.inlₗ i) (fun j => Sum.inrₗ (σ j)) k : I ⊕ₗ J → I ⊕ₗ K) := by
  intro a b h
  rcases lex_cases a with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases lex_cases b with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · exact Sum.Lex.inl_strictMono (Sum.Lex.inl_strictMono.lt_iff_lt.mp h)
  · exact Sum.Lex.inl_lt_inr _ _
  · exact absurd h Sum.Lex.not_inr_lt_inl
  · exact Sum.Lex.inr_strictMono (hσ (Sum.Lex.inr_strictMono.lt_iff_lt.mp h))

/-- The isomorphism commutes with the maps between the stages. -/
theorem sumIso_map (hσ : StrictMono σ) (p : M.Iter (I ⊕ₗ J)) :
    sumIso K r (M.ext (sum_strict hσ) p) = (M.iterate I r).ext hσ (sumIso J r p) := by
  obtain ⟨g, h, rfl⟩ : ∃ g, ∃ h : g ∈ M.names (I ⊕ₗ J), p = M.el g h := ⟨_, M.nm_mem p, (M.el_nm p).symm⟩
  rw [M.ext_el, sumIso_el, sumIso_el, ext_el]
  refine (M.iterate I r).el_congr ?_ _ _
  funext u
  refine M.el_congr ?_ _ _
  funext s
  refine congrArg g (funext fun k => ?_)
  rcases lex_cases k with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rfl

end Maps

/-! ### Relations, functions, formulas -/

/-- A relation of M on the iterate. -/
def star (M : Measured Ω) (I : Type v) [LinearOrder I] {n : ℕ} (R : Set (Fin n → Ω)) : Set (Fin n → M.Iter I) :=
  {p | M.ae {s : I → Ω | M.vals p s ∈ R}}

theorem star_mem {n : ℕ} {R : Set (Fin n → Ω)} (hR : R ∈ M.rel n) : star M I R ∈ (M.iterate I r).rel n :=
  ⟨_, ⟨n, R, Sum.inrₗ, hR, rfl⟩, fun _ => Iff.rfl⟩

/-- A function of M on the iterate. -/
noncomputable def act {n : ℕ} {f : (Fin n → Ω) → Ω} (hf : f ∈ M.fn n) (p : Fin n → M.Iter I) : M.Iter I :=
  M.el _ (M.comp_names hf (fun k => M.nm (p k)) fun k => M.nm_mem (p k))

theorem act_mem {n : ℕ} {f : (Fin n → Ω) → Ω} (hf : f ∈ M.fn n) : act (I := I) hf ∈ (M.iterate I r).fn n :=
  ⟨_, ⟨n, f, Sum.inrₗ, hf, rfl⟩, fun _ => M.nm_el _⟩

theorem nm_sumIso (p : M.Iter (I ⊕ₗ J)) :
    (M.iterate I r).ae {u : J → M.Iter I | (M.iterate I r).nm (sumIso J r p) u = up (M.nm_mem p) u} :=
  (M.iterate I r).nm_el (up_names r (M.nm_mem p))

/-- **The isomorphism respects the relations of M.** -/
theorem sumIso_rel {n : ℕ} {R : Set (Fin n → Ω)} (hR : R ∈ M.rel n) (p : Fin n → M.Iter (I ⊕ₗ J)) :
    (fun k => sumIso J r (p k)) ∈ star (M.iterate I r) J (star M I R) ↔ p ∈ star M (I ⊕ₗ J) R := by
  have h := M.tame_names hR (fun k => M.nm (p k)) fun k => M.nm_mem _
  refine Iff.trans ?_ (fubini r h)
  have all : (M.iterate I r).ae {u : J → M.Iter I | ∀ k, (M.iterate I r).nm (sumIso J r (p k)) u =
      up (M.nm_mem (p k)) u} := by
    rw [← mem_prod]
    exact Filter.eventually_all.mpr fun k => nm_sumIso r (p k)
  refine ae_congr all fun u e => ?_
  have e : ∀ k, (M.iterate I r).nm (sumIso J r (p k)) u = up (M.nm_mem (p k)) u := e
  change M.ae {s : I → Ω | (fun k => M.nm ((M.iterate I r).nm (sumIso J r (p k)) u) s) ∈ R} ↔
    M.ae {s : I → Ω | (fun k => M.nm (p k) (join s (M.vals u s))) ∈ R}
  simp only [e]
  have all' : M.ae {s : I → Ω | ∀ k, M.nm (up (M.nm_mem (p k)) u) s = M.nm (p k) (join s (M.vals u s))} := by
    rw [← mem_prod]
    exact Filter.eventually_all.mpr fun k => M.nm_el _
  refine ae_congr all' fun s e => ?_
  have e : ∀ k, M.nm (up (M.nm_mem (p k)) u) s = M.nm (p k) (join s (M.vals u s)) := e
  simp only [mem_setOf_eq, e]

/-- **The isomorphism respects the functions of M.** -/
theorem sumIso_fn {n : ℕ} {f : (Fin n → Ω) → Ω} (hf : f ∈ M.fn n) (p : Fin n → M.Iter (I ⊕ₗ J)) :
    sumIso J r (act hf p) = act (act_mem r hf) fun k => sumIso J r (p k) := by
  refine (sumIso_el r _).trans ((M.iterate I r).el_eq.mpr ?_)
  have all : (M.iterate I r).ae {u : J → M.Iter I | ∀ k, (M.iterate I r).nm (sumIso J r (p k)) u =
      up (M.nm_mem (p k)) u} := by
    rw [← mem_prod]
    exact Filter.eventually_all.mpr fun k => nm_sumIso r (p k)
  refine AE.mono all fun u (e : ∀ k, _) => ?_
  change up _ u = act hf fun k => (M.iterate I r).nm (sumIso J r (p k)) u
  rw [funext e]
  have all' : M.ae {s : I → Ω | ∀ k, M.nm (up (M.nm_mem (p k)) u) s = M.nm (p k) (join s (M.vals u s))} := by
    rw [← mem_prod]
    exact Filter.eventually_all.mpr fun k => M.nm_el _
  refine M.el_eq.mpr (AE.mono all' fun s (e : ∀ k, _) => ?_)
  change f (fun k => M.nm (p k) (join s (M.vals u s))) = f fun k => M.nm (up (M.nm_mem (p k)) u) s
  rw [funext e]

/-- The symbols of M as symbols of the iterate. -/
noncomputable def symbols : M.lang →ᴸ (M.iterate I r).lang where
  onFunction _ f := ⟨act f.2, act_mem r f.2⟩
  onRelation _ R := ⟨star M I R.1, star_mem r R.2⟩

/-- **The isomorphism respects all formulas of M.** No choice is needed. -/
theorem sumIso_formula {n : ℕ} (φ : M.lang.BoundedFormula Empty n) (p : Fin n → M.Iter (I ⊕ₗ J)) :
    ((symbols r).onBoundedFormula φ).Realize default (fun k => sumIso J r (p k)) ↔ φ.Realize default p := by
  letI : M.lang.Structure ((M.iterate I r).Iter J) := (symbols r).reduct _
  haveI : (symbols r).IsExpansionOn ((M.iterate I r).Iter J) := Language.LHom.isExpansionOn_reduct _ _
  rw [Language.LHom.realize_onBoundedFormula]
  let g : M.Iter (I ⊕ₗ J) ≃[M.lang] (M.iterate I r).Iter J :=
    { toEquiv := (sumIso J r).toEquiv
      map_fun' := fun f p => sumIso_fn r f.2 p
      map_rel' := fun R p => sumIso_rel r R.2 p }
  have := Language.StrongHomClass.realize_boundedFormula g φ (v := default) (xs := p)
  rw [← this]
  exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) rfl)

/-! ### Well-founded iterates of iterates -/

/-- All iterates along well-orders of the universe w are well-ordered. -/
def Iterable (M : Measured Ω) : Prop :=
  ∀ (K : Type w) [LinearOrder K] [WellFoundedLT K], WellFoundedLT (M.Iter K)

theorem iterable_of_common [WellFoundedLT Ω] (hc : Common M.D) : Iterable.{u, w} M :=
  fun _ _ _ => M.wellFounded hc

/-- **The countable iterates suffice.** -/
theorem iterable_iff_countable : Iterable.{u, w} M ↔
    ∀ (K : Type w) [LinearOrder K] [WellFoundedLT K], Countable K → WellFoundedLT (M.Iter K) :=
  ⟨fun h K _ _ _ => h K, fun h _ _ _ => M.wellFounded_of_countable fun J hJ => h J hJ.to_subtype⟩

theorem wellFounded_sum : WellFoundedLT ((M.iterate I r).Iter J) ↔ WellFoundedLT (M.Iter (I ⊕ₗ J)) :=
  ⟨fun _ => (sumIso J r).toRelIsoLT.toRelEmbedding.isWellFounded,
    fun _ => (sumIso J r).symm.toRelIsoLT.toRelEmbedding.isWellFounded⟩

end Measured

section Universe
variable {Ω : Type u} [LinearOrder Ω] {M : Measured Ω} {I : Type v} [LinearOrder I] [WellFoundedLT I]

/-- **The iterates of an iterable structure along well-orders are iterable.** With `iterable_iff_countable` for the iterate,
its well-founded iterates can again be tested on countable orders. -/
theorem Measured.iterable_iterate (r : M.Rich I) (h : Measured.Iterable.{u, v} M) :
    Measured.Iterable.{max u v, v} (M.iterate I r) := fun K _ _ =>
  have : WellFoundedLT (I ⊕ₗ K) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  (Measured.wellFounded_sum r).mpr (h (I ⊕ₗ K))

end Universe
end LogicUnity.CrossRepo.MainCoitPart
