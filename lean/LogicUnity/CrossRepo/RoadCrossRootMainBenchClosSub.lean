import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosDef

/-!
# What closed sets say about their subsets

* `clos_sub`: a choice of points of a copy has the same facts in all copies of the pattern. So the pattern of a closed set determines the patterns of its subsets.
* `hull_differs`: the converse fails: the sets {2} and {3} have the same facts, but no isomorphism between closed sets takes 2 to 3.
* `cov D`: a finite list of patterns of closed sets with chosen places, a primitive recursive function of the pattern D (`cov_primrec`): the closed sets of the minimal
  copies of D. `clos_names`: **in every world the minimal copies of an arbitrary pattern D are exactly the chosen parts of the least copies of these patterns.**
* `cp_gen`: the patterns of `clos true` are exactly the patterns of the hulls of finite lists of names.
* `clos_same_points`: so the level `lab` of all patterns and the level `clos` name the same points.
* `clos_not_exhausted`: **finitely many patterns of closed sets do not give all copies of an arbitrary pattern**: a place has at most one natural number as a value.
* `clos_const`: the points without seeds are constants of the level. `clos_moves`: in the world along ω these are the only constants.
* `clos_all`: the results on the level together.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Subsets of a copy -/

/-- **The pattern of a closed set determines the facts of all its subsets.** -/
theorem clos_sub (k : Bool) (D : KPat k) {w w' : Iterate.{u, v}} {y : Fin D.1.1 → (plus w.reg w.unc).Iter w.I} {z : Fin D.1.1 → (plus w'.reg w'.unc).Iter w'.I}
    (hy : (clos k).Copy D w y) (hz : (clos k).Copy D w' z) {n : ℕ} (s : Fin n → Fin D.1.1) :
    typ w.reg w.unc (y ∘ s) = typ w'.reg w'.unc (z ∘ s) ∧ lab.Same (w := w) (w' := w') (y ∘ s) (z ∘ s) := by
  have H (c) (hc : In n c) : yh w.reg w.unc (y ∘ s) c hc ↔ yh w'.reg w'.unc (z ∘ s) c hc :=
    (yh_comp w.reg w.unc y s c hc).trans ((copy_same w.reg w.unc w'.reg w'.unc D.2.1 hy hz _ _).trans (yh_comp w'.reg w'.unc z s c hc).symm)
  exact ⟨typ_eq _ _ _ _ H, fun q u => forall_congr' fun f => forall_congr' fun _ => forall_congr' fun hc => iff_congr
    ((yh_comp w.reg w.unc (y ∘ s) u f.1 hc).trans ((H _ _).trans (yh_comp w'.reg w'.unc (z ∘ s) u f.1 hc).symm)) Iff.rfl⟩

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

theorem nt_open {m : ℕ} (hm : 2 ≤ m) : ¬ Closed r h (nt r h m : (plus r h).Iter I) := fun c => by
  rcases closed_ind r h c with e | i
  · have : (nt r h m : (plus r h).Iter I) = nt r h 0 := e
    rw [nt_inj] at this; omega
  · have := nt_ind r h m i; omega

/-- The facts about one natural number ≥ 2. -/
theorem nt_facts {m : ℕ} (hm : 2 ≤ m) (c : Cd) (hc : In 1 c) : ¬ yh r h (fun _ : Fin 1 => (nt r h m : (plus r h).Iter I)) c hc := by
  have ni : ¬ Ind r h (nt r h m : (plus r h).Iter I) := fun i => by have := nt_ind r h m i; omega
  have nm : ¬ Mark r h (nt r h m : (plus r h).Iter I) := fun ⟨j, e⟩ => ni (by rw [e]; exact ind_pt r h _)
  rw [yh_split]
  split_ifs with c1 c2 c3
  · unfold factx fact
    split_ifs
    · exact lt_irrefl _
    · intro e
      have e : iadd r h (nt r h m) (nt r h m) = (nt r h m : (plus r h).Iter I) := e
      rw [nt_add, nt_inj] at e; omega
    · exact nt_open r h hm
    · intro e
      have e : (nt r h m : (plus r h).Iter I) = nt r h 1 := e
      rw [nt_inj] at e; omega
    · exact ni
    · omega
  · exact fun ⟨j, e, _⟩ => nm ⟨j, e⟩
  · exact nm
  · exact fun ⟨v, _, e⟩ => nm ⟨v, e⟩

/-- **A place of a pattern of closed sets has at most one natural number as a value.** -/
theorem place_nt [WellFoundedLT I] {k : Bool} {D : Dat} (P : CP k D) (i : Fin D.1) : ∃ m, ∀ y : Fin D.1 → (plus r h).Iter I, CopY r h D y → ∀ j, y i = nt r h j → j = m := by
  by_cases ex : ∃ y : Fin D.1 → (plus r h).Iter I, CopY r h D y
  · obtain ⟨y, hy⟩ := ex
    obtain ⟨e, -, C⟩ := cp_of_copy r h P hy
    obtain ⟨s, s1, -, G, cp⟩ := good_front r h (cls_ca r h C)
    obtain ⟨m, hm⟩ := built_nt r h (I := I) (((isFull_iff _).mp G.1).1 i.succ)
    refine ⟨m, fun z hz j ej => hm (z ∘ s) (cp z ?_) j ((congrArg z (s1 i)).trans ej)⟩
    exact (iff_of_eq (congrArg (fun E : Dat => ∀ f ∈ E.2, ∀ hc : In D.1 f.1, yh r h z f.1 hc ↔ f.2 = true) e)).mp hz
  · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ ex⟩

end

/-- **Isomorphic finite sets can lie in different closed sets**: {2} and {3} have the same facts, but in no pattern of closed sets, and at no place, two copies have the
values 2 and 3. -/
theorem hull_differs (k : Bool) (w : Iterate.{u, v}) :
    typ w.reg w.unc (fun _ : Fin 1 => nt w.reg w.unc (I := w.I) 2) = typ w.reg w.unc (fun _ : Fin 1 => nt w.reg w.unc (I := w.I) 3) ∧
    ∀ (D : KPat k) (i : Fin D.1.1) (y z : Fin D.1.1 → (plus w.reg w.unc).Iter w.I), (clos k).Copy D w y → (clos k).Copy D w z →
      ¬ (y i = nt w.reg w.unc 2 ∧ z i = nt w.reg w.unc 3) := by
  refine ⟨typ_eq _ _ _ _ fun c hc => iff_of_false (nt_facts _ _ le_rfl c hc) (nt_facts _ _ (by norm_num) c hc), fun D i y z hy hz ⟨e, e'⟩ => ?_⟩
  obtain ⟨m, hm⟩ := place_nt w.reg w.unc (I := w.I) D.2 i
  have := hm y hy _ e
  have := hm z hz _ e'
  omega

/-! ### The closed sets of the minimal copies, as a program -/

/-- The place of the point a of v in the hull. -/
def posIn (v : List (Tm ℕ)) (L : Tm ℕ) : ℕ := (hs v).findIdx fun K => decide (nrm K = nrm L)

/-- **The closed sets of the minimal copies of D**, with the places of the points of D. -/
def cov (D : Dat) : List (Dat × List ℕ) := (minY D).map fun v => (typN (hs v), v.map (posIn v))

theorem cov_primrec : Primrec cov := by
  have v : Primrec fun x : List (Tm ℕ) × Tm ℕ => x.1 := Primrec.fst
  have ps : Primrec₂ posIn := Primrec.list_findIdx (hs_primrec.comp v)
    ((Primrec.eq.comp (nrm_pr.comp Primrec.snd) (nrm_pr.comp (Primrec.snd.comp Primrec.fst))).decide.to₂ :
      Primrec₂ fun (x : List (Tm ℕ) × Tm ℕ) (K : Tm ℕ) => decide (nrm K = nrm x.2))
  have e : Primrec fun v : List (Tm ℕ) => ((typN (hs v), v.map (posIn v)) : Dat × List ℕ) := (typN_primrec.comp hs_primrec).pair (Primrec.list_map Primrec.id ps)
  exact Primrec.list_map minY_primrec (e.comp Primrec.snd).to₂

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

theorem pos_spec {v : List (Tm ℕ)} {L : Tm ℕ} (hL : L ∈ v) : ∃ l : posIn v L < (hs v).length, hx r h v ⟨posIn v L, l⟩ = pt r h L := by
  obtain ⟨i, hi⟩ := hx_cover r h hL
  have e : nrm (hs v)[i] = nrm L := (pt_eq_iff r h _ _).mp hi
  have l : posIn v L < (hs v).length := List.findIdx_lt_length_of_exists ⟨_, List.getElem_mem i.2, decide_eq_true e⟩
  have := List.findIdx_getElem (w := l)
  exact ⟨l, (pt_eq_iff r h _ _).mpr (of_decide_eq_true this)⟩

/-- The places of the points of D. -/
def sel {D : Dat} {v : List (Tm ℕ)} (len : v.length = D.1) (a : Fin D.1) : Fin (hs v).length :=
  ⟨posIn v (nmA v a), (pos_spec.{0} (isRegular_succ le_rfl) (Order.lt_succ ℵ₀) (v := v) (L := nmA v a) (by
    rw [nmA, List.getD_eq_getElem _ _ (len.symm ▸ a.2 : a.1 < v.length)]; exact List.getElem_mem _)).choose⟩

theorem sel_spec {D : Dat} {v : List (Tm ℕ)} (len : v.length = D.1) : hx r h v ∘ sel len = pts r h D.1 v := funext fun a =>
  (pos_spec r h (v := v) (L := nmA v a) (by rw [nmA, List.getD_eq_getElem _ _ (len.symm ▸ a.2 : a.1 < v.length)]; exact List.getElem_mem _)).choose_spec

/-- If the points of v use only the seeds below m, so do the points of the hull. -/
theorem hx_before {v : List (Tm ℕ)} {m : ℕ} (H : ∀ L ∈ v, pt r h L < pt r h [(some m, [])]) (i) : hx r h v i < pt r h [(some m, [])] := by
  obtain ⟨K, hK, e⟩ := ((hx_range r h v) ▸ ⟨i, rfl⟩ : hx r h v i ∈ ptS r h (hull v))
  rw [← e, before_iff]
  intro t ht j hj
  rcases List.mem_cons.mp hK with rfl | hK
  · exact absurd ht List.not_mem_nil
  rcases List.mem_cons.mp hK with rfl | hK
  · rw [List.mem_singleton.mp ht] at hj; exact absurd hj (by simp)
  obtain ⟨L, hL, hK⟩ := List.mem_flatMap.mp hK
  have b := H L hL
  rw [(pt_eq_iff r h L (nrm L)).mpr (nrm_idem L).symm, before_iff] at b
  rcases mem_hl.mp hK with rfl | ⟨K', e⟩ | ⟨t', ht', ⟨l, l', -, rfl⟩ | ⟨i, -, rfl⟩⟩
  · rw [List.mem_singleton.mp ht] at hj; exact absurd hj (by simp)
  · exact b t (by rw [e]; exact List.mem_append_left _ ht) j hj
  · rw [List.mem_singleton.mp ht] at hj; exact b t' ht' j hj
  · rw [List.mem_singleton.mp ht] at hj; exact absurd hj (by simp)

variable {θ' : Cardinal.{u}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {J : Type v} [LinearOrder J] [WellFoundedLT J] {D : Dat} {v : List (Tm ℕ)}

/-- The chosen part of a copy of the closed set is a copy of D. -/
theorem sel_copy (len : v.length = D.1) (cv : CopY r h D (pts r h D.1 v)) {X : Fin (hs v).length → (plus r' h').Iter J} (H : CopY r' h' (typ r h (hx r h v)) X) :
    CopY r' h' D (X ∘ sel len) := by
  have same := copy_same r h r' h' (canon_typ r h (hx r h v)) (typ_copy r h _) H
  intro f hf hc
  refine Iff.trans ?_ (cv f hf hc)
  rw [← sel_spec r h len]
  exact (yh_comp r' h' X (sel len) f.1 hc).trans ((same _ _).symm.trans (yh_comp r h (hx r h v) (sel len) f.1 hc).symm)

theorem sel_least (len : v.length = D.1) (cv : CopY r h D (pts r h D.1 v)) {y : Fin D.1 → (plus r' h').Iter J} (M : Minimal (CopY r' h' D) y)
    {X c : Fin (hs v).length → (plus r' h').Iter J} (e : X ∘ sel len = y) (hc : CopY r' h' (typ r h (hx r h v)) c) (lc : c ≤ X) : c ∘ sel len = y := by
  have a : c ∘ sel len ≤ y := e ▸ fun a => lc (sel len a)
  exact le_antisymm a (M.le_of_le (sel_copy r h r' h' len cv hc) a)

/-- The minimal copies of D are the chosen parts of the least copies. -/
theorem sel_min (J : Type v) [LinearOrder J] [WellFoundedLT J] (D : Dat) :
    (∀ y : Fin D.1 → (plus r h).Iter J, Minimal (CopY r h D) y → ∃ v, ∃ hv : v ∈ minY D, ∃ X : Fin (hs v).length → (plus r h).Iter J,
      CopY r h (typ r h (hx r h v)) X ∧ X ∘ sel (len_cndY (List.mem_filter.mp hv).1) = y) ∧
    ∀ v (hv : v ∈ minY D) (c : Fin (hs v).length → (plus r h).Iter J), CopY r h (typ r h (hx r h v)) c →
      (∀ d : Fin (hs v).length → (plus r h).Iter J, CopY r h (typ r h (hx r h v)) d → c ≤ d) → Minimal (CopY r h D) (c ∘ sel (len_cndY (List.mem_filter.mp hv).1)) := by
  have len {v} (hv : v ∈ minY D) : v.length = D.1 := len_cndY (List.mem_filter.mp hv).1
  have cv {v} (hv : v ∈ minY D) : Minimal (CopY r h D) (pts r h D.1 v) := (minY_iff r h D _).mpr ⟨v, hv, rfl⟩
  rcases finite_or_infinite J with fi | inf
  · obtain ⟨m, σ, hσ, hm⟩ := exists_begin J
    -- if v fits into J, so does its hull
    have fit {v} (hv : v ∈ minY D) (b : ∀ a, pts r h D.1 v a < pt r h [(some m, [])]) : ∃ X : Fin (hs v).length → (plus r h).Iter J,
        CopY r h (typ r h (hx r h v)) X ∧ shf r h r h σ ∘ (X ∘ sel (len hv)) = pts r h D.1 v := by
      obtain ⟨X, e⟩ := (shf_ranges r h r h hσ hm (hx r h v)).mp (hx_before r h fun L hL => by
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hL
        have := b ⟨a, len hv ▸ ha⟩
        rwa [pts, nmA, List.getD_eq_getElem _ _ ha] at this)
      refine ⟨X, (shf_copy r h r h hσ (typ r h (hx r h v)) X).mp ?_, ?_⟩
      · exact (iff_of_eq (congrArg (CopY r h (typ r h (hx r h v))) e)).mpr (typ_copy r h (hx r h v))
      · rw [← Function.comp_assoc, ← sel_spec r h (len hv)]
        exact congrArg (fun Z => Z ∘ sel (len hv)) e
    constructor
    · intro y M
      obtain ⟨v, hv, e⟩ := (minY_iff r h D _).mp ((min_fin r h r h hσ hm D y).mp M)
      obtain ⟨X, hX, eX⟩ := fit hv ((shf_ranges r h r h hσ hm _).mpr ⟨y, e⟩)
      exact ⟨v, hv, X, hX, shf_inj r h r h hσ (eX.trans e.symm)⟩
    · intro v hv c hc lc
      obtain ⟨c0, hc0, l0⟩ := least_ca r h (cls_ca r h (hx_cls r h true v))
      have e0 := sel_least r h r h (len hv) (cv hv).prop (cv hv) (sel_spec r h (len hv)) hc0 (l0 _ (typ_copy r h _))
      have up : c0 ≤ shf r h r h σ ∘ c := l0 _ ((shf_copy r h r h hσ (typ r h (hx r h v)) c).mpr hc)
      have b : ∀ a, pts r h D.1 v a < pt r h [(some m, [])] := fun a => by
        rw [← e0]
        exact (up (sel (len hv) a)).trans_lt ((shf_range r h r h hσ hm _).mpr ⟨_, rfl⟩)
      obtain ⟨X, hX, eX⟩ := fit hv b
      have M : Minimal (CopY r h D) (X ∘ sel (len hv)) := (min_fin r h r h hσ hm D _).mpr (eX ▸ cv hv)
      rw [sel_least r h r h (len hv) (cv hv).prop M rfl hc (lc X hX)]
      exact M
  · obtain ⟨en, hen⟩ := exists_first (J := J)
    have es := First.strict hen
    have cX (v) : CopY r h (typ r h (hx r h v)) (shf r h r h en ∘ hx r h v) := (shf_copy r h r h es (typ r h (hx r h v)) _).mpr (typ_copy r h _)
    have eX {v} (hv : v ∈ minY D) : (shf r h r h en ∘ hx r h v) ∘ sel (len hv) = shf r h r h en ∘ pts r h D.1 v := by
      rw [Function.comp_assoc, sel_spec r h (len hv)]
    constructor
    · intro y M
      obtain ⟨x, Mx, rfl⟩ := (min_inf r h r h hen D y).mp M
      obtain ⟨v, hv, rfl⟩ := (minY_iff r h D x).mp Mx
      exact ⟨v, hv, _, cX v, eX hv⟩
    · intro v hv c hc lc
      have M := (min_inf r h r h hen D _).mpr ⟨_, cv hv, rfl⟩
      rw [sel_least r h r h (len hv) (cv hv).prop M (eX hv) hc (lc _ (cX v))]
      exact M

end

/-- **The patterns are generated by names**: for the closure under the parts of the normal form, the patterns are exactly those of the hulls of finite lists of
names. This describes the class without a search for copies. -/
theorem cp_gen (D : Dat) : CP true D ↔ ∃ v : List (Tm ℕ), D = typN (hs v) := by
  have r : (Order.succ ℵ₀ : Cardinal.{0}).IsRegular := isRegular_succ le_rfl
  have h : ℵ₀ < (Order.succ ℵ₀ : Cardinal.{0}) := Order.lt_succ _
  constructor
  · intro P
    obtain ⟨x, hx⟩ := (MainMeasClos.occ_iff r h D).mp P.2.2.2
    obtain ⟨e, m, C⟩ := cp_of_copy r h P hx
    choose L hL using fun a => all_named r h (x a)
    have pv : ptS r h (List.ofFn L) = range x := by
      ext p; constructor
      · rintro ⟨K, hK, rfl⟩
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hK
        exact ⟨a, (hL a).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨L a, List.mem_ofFn.mpr ⟨a, rfl⟩, hL a⟩
    have rg : range x = range (MainMeasClos.hx r h (List.ofFn L)) := by
      rw [hx_range]
      exact Subset.antisymm (pv ▸ sub_hull r h _) (hull_least r h _ (C.1 rfl) pv.le)
    refine ⟨List.ofFn L, e.trans ?_⟩
    rw [typN_eq r h]
    obtain ⟨c, e2⟩ := mono_unique r h m (hx_strict r h _) rg
    have go {n m : ℕ} (c : n = m) (y : Fin m → (plus r h).Iter ℕ) : typ r h (y ∘ Fin.cast c) = typ r h y := by subst c; rfl
    rw [e2]; exact go c _
  · rintro ⟨v, rfl⟩
    rw [typN_eq r h]; exact cp_typ r h (hx_strict r h v) (hx_cls r h true v)

/-- y is the part of X at the places s. -/
def Part {A : Type*} {n m : ℕ} (s : List ℕ) (X : Fin m → A) (y : Fin n → A) : Prop := s.length = n ∧ ∀ a : Fin n, ∃ l : s.getD a 0 < m, y a = X ⟨_, l⟩

theorem part_sel {A : Type*} {D : Dat} {v : List (Tm ℕ)} (len : v.length = D.1) (X : Fin (hs v).length → A) (y : Fin D.1 → A) :
    Part (v.map (posIn v)) X y ↔ y = X ∘ sel len := by
  have e (a : Fin D.1) : (v.map (posIn v)).getD a 0 = (sel len a).1 := by
    have ha : a.1 < v.length := by rw [len]; exact a.2
    simp [sel, nmA, ha]
  constructor
  · rintro ⟨-, H⟩
    funext a
    obtain ⟨l, t⟩ := H a
    exact t.trans (congrArg X (Fin.ext (e a)))
  · rintro rfl
    exact ⟨by simpa using len, fun a => ⟨by rw [e]; exact (sel len a).2, congrArg X (Fin.ext (e a).symm)⟩⟩

/-- **The minimal copies of any pattern are the chosen parts of the least copies of finitely many patterns of closed sets**, which a program finds from the pattern
alone, in every world with the same list. And the chosen parts of all their copies are copies of the pattern. -/
theorem clos_names (k : Bool) (D : Dat) : (∀ q ∈ cov D, CP k q.1) ∧ ∀ w : Iterate.{u, v},
    (∀ q ∈ cov D, ∀ (P : CP k q.1) (X : Fin q.1.1 → (plus w.reg w.unc).Iter w.I) (y : Fin D.1 → (plus w.reg w.unc).Iter w.I),
      (clos k).Copy ⟨q.1, P⟩ w X → Part q.2 X y → lab.Copy D w y) ∧
    ∀ y : Fin D.1 → (plus w.reg w.unc).Iter w.I, Minimal (lab.Copy D w) y ↔
      ∃ q ∈ cov D, ∃ (P : CP k q.1) (X : Fin q.1.1 → (plus w.reg w.unc).Iter w.I), (clos k).LeastCopy ⟨q.1, P⟩ w X ∧ Part q.2 X y := by
  have len {v} (hv : v ∈ minY D) : v.length = D.1 := len_cndY (List.mem_filter.mp hv).1
  have cp {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (v : List (Tm ℕ)) : CP k (typ r h (hx r h v)) := cp_typ r h (hx_strict r h v) (hx_cls r h k v)
  constructor
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    have h0 := typN_eq.{0} (isRegular_succ le_rfl) (Order.lt_succ ℵ₀) (hs v)
    change CP k (typN (hs v))
    rw [h0]; exact cp_typ _ _ (hx_strict _ _ v) (hx_cls _ _ k v)
  rintro ⟨θ, r, h, J⟩
  have cv {v} (hv : v ∈ minY D) : Minimal (CopY r h D) (pts r h D.1 v) := (minY_iff r h D _).mpr ⟨v, hv, rfl⟩
  have cg (v) (X : Fin (hs v).length → (plus r h).Iter J) : CopY r h (typN (hs v)) X ↔ CopY r h (typ r h (hx r h v)) X :=
    iff_of_eq (congrArg (fun E : Dat => ∀ f ∈ E.2, ∀ hc : In (hs v).length f.1, yh r h X f.1 hc ↔ f.2 = true) (typN_eq r h (hs v)))
  obtain ⟨H1, H2⟩ := sel_min r h J D
  refine ⟨fun q hq => ?_, fun y => ⟨fun M => ?_, ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    intro P X y hX p
    rw [(part_sel (len hv) X y).mp p]
    exact sel_copy r h r h (len hv) (cv hv).prop ((cg v X).mp hX)
  · obtain ⟨v, hv, X, hX, e⟩ := H1 y M
    obtain ⟨c, hc, lc⟩ := least_cp r h (cp r h v) hX
    exact ⟨_, List.mem_map_of_mem hv, (typN_eq r h (hs v)).symm ▸ cp r h v, c, ⟨(cg v c).mpr hc, fun d hd => lc d ((cg v d).mp hd)⟩, (part_sel (len hv) c y).mpr (sel_least r h r h (len hv) (cv hv).prop M e hc (lc X hX)).symm⟩
  · rintro ⟨q, hq, H⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    obtain ⟨P, X, ⟨hX, lX⟩, p⟩ := H
    rw [(part_sel (len hv) X y).mp p]
    exact H2 v hv X ((cg v X).mp hX) fun d hd => lX d ((cg v d).mpr hd)

/-- **The two levels name the same points**, in every world: the points of minimal copies of arbitrary patterns are the points of least copies of closed sets. -/
theorem clos_same_points (k : Bool) (w : Iterate.{u, v}) (p : (plus w.reg w.unc).Iter w.I) :
    (∃ (D : Dat) (y : Fin D.1 → (plus w.reg w.unc).Iter w.I) (a : Fin D.1), Minimal (lab.Copy D w) y ∧ y a = p) ↔
      ∃ (E : KPat k) (X : Fin E.1.1 → (plus w.reg w.unc).Iter w.I) (i : Fin E.1.1), (clos k).LeastCopy E w X ∧ X i = p := by
  constructor
  · rintro ⟨D, y, a, M, rfl⟩
    obtain ⟨q, -, P, X, hX, -, e⟩ := (((clos_names.{u, v} k D).2 w).2 y).mp M
    obtain ⟨l, t⟩ := e a
    exact ⟨⟨q.1, P⟩, X, _, hX, t.symm⟩
  · rintro ⟨E, X, i, ⟨hX, lX⟩, rfl⟩
    exact ⟨E.1, X, i, ⟨hX, fun z hz _ => lX z hz⟩, rfl⟩

/-! ### Not all copies -/

/-- **Finitely many patterns of closed sets do not give all copies**, in any world: for the pattern with one point and no fact, of which every point is a copy, some
point is not a value of the given places. -/
theorem clos_not_exhausted (k : Bool) (w : Iterate.{u, v}) (R : List (Σ E : KPat k, Fin E.1.1)) : ∃ p : (plus w.reg w.unc).Iter w.I, lab.Copy (1, []) w (fun _ => p) ∧
    ∀ E ∈ R, ∀ X, (clos k).Copy E.1 w X → X E.2 ≠ p := by
  choose m hm using fun E : (Σ E : KPat k, Fin E.1.1) => place_nt w.reg w.unc (I := w.I) E.1.2 E.2
  refine ⟨nt w.reg w.unc ((R.map m).foldr max 0 + 1), fun _ hf => absurd hf List.not_mem_nil, fun E hE X hX e => ?_⟩
  have := hm E X hX _ e
  have := le_foldr_max (List.mem_map_of_mem (f := m) hE)
  omega

/-! ### Constants -/

/-- **Every point without a seed is a constant of the level.** -/
theorem clos_const (k : Bool) (L : List (List ℕ)) : ∃ (D : KPat k) (i : Fin D.1.1), (∀ w : Iterate.{u, v}, Infinite w.I → (clos k).Occurs D w) ∧
    ∀ (w : Iterate.{u, v}) (x : Fin D.1.1 → (plus w.reg w.unc).Iter w.I), (clos k).Copy D w x → x i = pt w.reg w.unc (con L w.I) := by
  obtain ⟨D, i, occ, H⟩ := lab_const.{u, v} L
  let w0 : Iterate.{u, v} := ⟨Order.succ ℵ₀, isRegular_succ le_rfl, Order.lt_succ _, ULift.{v} ℕ⟩
  obtain ⟨x, hx⟩ := occ w0 (inferInstanceAs (Infinite (ULift ℕ)))
  change Fin D.1 → (plus w0.reg w0.unc).Iter w0.I at x
  obtain ⟨m, y, s, hy, C, e, -⟩ := in_hull w0.reg w0.unc x
  let E : KPat k := ⟨typ w0.reg w0.unc y, cp_typ w0.reg w0.unc hy (cl_cls _ _ k C)⟩
  refine ⟨E, s i, fun w inf => (clos_rep k).2.2.2.2 w E inf, fun w z hz => H w (z ∘ s) ?_⟩
  have same := typ_same w0.reg w0.unc w.reg w.unc y z hz
  subst e
  intro f hf hc
  refine Iff.trans ?_ (hx f hf hc)
  exact (yh_comp w.reg w.unc z s f.1 hc).trans ((same _ _).symm.trans (yh_comp w0.reg w0.unc y s f.1 hc).symm)

/-- **Along ω there are no other constants**: a point that has the same value in all copies has no seed. -/
theorem clos_moves (k : Bool) {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (D : KPat k) (i : Fin D.1.1) (y : Fin D.1.1 → (plus r h).Iter ℕ) (hy : CopY r h D.1 y)
    (H : ∀ z : Fin D.1.1 → (plus r h).Iter ℕ, CopY r h D.1 z → z i = y i) : ∃ L : List (List ℕ), y i = pt r h (con L ℕ) := by
  have es : StrictMono Nat.succ := fun _ _ => Nat.succ_lt_succ
  have fx : shf r h r h Nat.succ (y i) = y i := H (shf r h r h Nat.succ ∘ y) ((shf_copy r h r h es D.1 y).mpr hy)
  obtain ⟨L, hL⟩ := all_named r h (y i)
  rw [← hL] at fx ⊢
  have step (m : ℕ) : pt r h L < pt r h [(some (m+1), [])] → pt r h L < pt r h [(some m, [])] := by
    intro l
    have e : pt r h [((some (m+1), []) : Nm ℕ)] = shf r h r h Nat.succ (pt r h [(some m, [])]) := by rw [shf_pt r h r h es]; rfl
    rw [e, ← fx] at l
    exact (shf_strict r h r h es).lt_iff_lt.mp l
  have all (m : ℕ) : pt r h L < pt r h [(some m, [])] → pt r h L < pt r h [(some 0, [])] := by
    induction m with
    | zero => exact id
    | succ m ih => exact fun l => ih (step m l)
  have b : pt r h L < pt r h [(some 0, [])] := all ((L.map fun t => t.1.getD 0).foldr max 0 + 1) ((before_iff r h L _).mpr fun t ht j e => by
    have := le_foldr_max (List.mem_map_of_mem (f := fun t : Nm ℕ => t.1.getD 0) ht)
    simp only [e, Option.getD_some] at this; omega)
  rw [before_iff] at b
  refine ⟨L.map Prod.snd, congrArg _ ?_⟩
  rw [con, List.map_map]
  refine (List.map_id L).symm.trans (List.map_congr_left fun t ht => ?_)
  obtain ⟨o, l⟩ := t
  cases o with
  | none => rfl
  | some j => exact absurd (b _ ht j rfl) (Nat.not_lt_zero _)

/-! ### Together -/

/-- **The level of closed sets**: the first score, condition F, conditions B and W for its sets, common worlds. -/
theorem clos_all (k : Bool) : (clos.{u, v} k).Passes ∧ (clos.{u, v} k).Few ∧ (clos.{u, v} k).Lies ∧ (clos.{u, v} k).Common ∧
    (∀ (w : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)), S.Finite ∧ Cls w.reg w.unc k S ↔ ∃ D : KPat k, Is w.reg w.unc D.1 S) ∧
    ∀ (w w' : Iterate.{u, v}) (S : Set ((plus w.reg w.unc).Iter w.I)) (S' : Set ((plus w'.reg w'.unc).Iter w'.I)) (D E : KPat k),
      Is w.reg w.unc D.1 S → Is w'.reg w'.unc E.1 S' → (D = E ↔ Iso w.reg w.unc w'.reg w'.unc S S') :=
  ⟨clos_passes k, clos_few k, clos_lies k, clos_common k, (clos_rep k).1, (clos_rep k).2.2.1⟩

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.hull_differs
#print axioms LogicUnity.CrossRepo.MainBench.cov_primrec
#print axioms LogicUnity.CrossRepo.MainBench.clos_names
#print axioms LogicUnity.CrossRepo.MainBench.clos_not_exhausted
#print axioms LogicUnity.CrossRepo.MainBench.clos_const
#print axioms LogicUnity.CrossRepo.MainBench.clos_moves
#print axioms LogicUnity.CrossRepo.MainBench.clos_all
#print axioms LogicUnity.CrossRepo.MainBench.cp_gen
