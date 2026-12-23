import LogicUnity.CrossRepo.RoadCrossRootMainBenchOrder
import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpComp

/-!
# Decomposed patterns with addition and the maps x ↦ x·ω^(ω^j) pass the test

The level `decomp`. A pattern is a number of points with finitely many signed facts x a < x b, x a + x b = x c, "x a is closed", x a = 1,
"x a is indecomposable", x a·ω^(ω^j) = x b, and it is decomposed (`Full`): every point is built by facts of the pattern from 0 and indecomposable
points, and the order of any two indecomposable points is a fact. The worlds are the iterates of the structure (order, addition) on a regular
uncountable θ along all well-orders I, finite or not; the points are all points of the iterate; a copy is a tuple with the facts; the embeddings are
the shifts by increasing maps of the index orders.

* `decomp_passes`: **this level passes the test**, for all these worlds, also between different θ. No large cardinal is used.
* `decomp_common`: two worlds embed in one.
* `emb_iff`: for the same θ the embeddings are the maps `ext` of the iterates.

Warning (audit 26): `Passes` says nothing about which tuples a level calls copies. Here the copies are given by signed facts in a fixed list of
relations of the points, one relation x·ω^(ω^j) = y for each number j. The list is infinite, so this is not a level of a finite language in the sense
of `Level.OfLang`; the restriction to decomposed patterns is a condition on the finite set of facts, not on the copies.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp

set_option autoImplicit false

universe u v w

/-! ### Renaming by increasing maps -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J]

theorem lt_ren {σ : I → J} (hσ : StrictMono σ) (L L' : Tm I) :
    pt r' h' (L.map (ren σ)) < pt r' h' (L'.map (ren σ)) ↔ pt r h L < pt r h L' :=
  ren_lt r h r' h' (B := fun _ => True) (fun _ _ _ _ l => hσ l) (fun _ _ _ _ => trivial) fun _ _ _ _ => trivial

theorem eq_ren {σ : I → J} (hσ : StrictMono σ) (L L' : Tm I) :
    pt r' h' (L.map (ren σ)) = pt r' h' (L'.map (ren σ)) ↔ pt r h L = pt r h L' := by
  simp only [le_antisymm_iff, ← not_lt, lt_ren r h r' h' hσ]

/-- Renaming by an increasing map keeps all facts. -/
theorem alk_map {n : ℕ} {σ : I → J} (hσ : StrictMono σ) (L : Fin n → Tm I) :
    Alk r h r' h' (fun _ => True) (fun a => pt r h (L a)) fun a => pt r' h' ((L a).map (ren σ)) := by
  obtain ⟨T, t, e⟩ := exists_table r h fun a => pt r h (L a)
  have := (alk_ren r h r' h' t σ fun i _ j _ l => hσ l).2
  have e' : (fun a => pt r' h' ((L a).map (ren σ))) = ptT r' h' (T.map fun x => (ren σ x.1, x.2)) := funext fun a => by
    rw [ptT, nmT_ren]
    exact (eq_ren r h r' h' hσ _ _).mpr (congrFun e a)
  rw [e', e]; exact this

theorem cop_map {n : ℕ} {σ : I → J} (hσ : StrictMono σ) (L : Fin n → Tm I) (P : List (Fx n × Bool)) :
    Cop r' h' P (fun a => pt r' h' ((L a).map (ren σ))) ↔ Cop r h P fun a => pt r h (L a) := by
  have all : ∀ f ∈ P, f.1.In fun _ => True := fun f _ => by rcases f with ⟨f | a | ⟨j, a, b⟩, c⟩ <;> trivial
  exact ⟨(alk_map r h r' h' hσ L).symm.copy all, (alk_map r h r' h' hσ L).copy all⟩

end

theorem First.strict {J : Type w} [LinearOrder J] [Infinite J] {en : ℕ → J} (hen : First en) : StrictMono en := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq J (k+2)
  exact (hen A).2 (k+1) (by omega) k (by omega)

theorem map_nrm_ren {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]
    {σ : I → J} (hσ : StrictMono σ) (L : Tm I) : pt r h ((nrm L).map (ren σ)) = pt r h (L.map (ren σ)) :=
  (eq_ren r h r h hσ _ _).mpr ((pt_eq_iff r h _ _).mpr (nrm_idem L))

/-! ### The level -/

/-- Decomposed patterns, as codes with a decidable property. -/
abbrev DPat : Type := {D : Dat // IsFull D}

instance : Primcodable DPat := Primcodable.subtype isFull_primrec

set_option linter.checkUnivs false in
/-- **Decomposed patterns with order, sums and all maps x ↦ x·ω^(ω^j).** -/
noncomputable def decomp : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := DPat
  size D := D.1.1
  size_comp := (Primrec.fst.comp Primrec.subtype_val).to_comp
  World := Iterate.{u, v}
  Pt w := (plus w.reg w.unc).Iter w.I
  Copy D w x := Cop w.reg w.unc (patx D.1) x
  Emb w w' g := ∃ σ : w.I → w'.I, StrictMono σ ∧ ∀ L, g (pt w.reg w.unc L) = pt w'.reg w'.unc (L.map (ren σ))

theorem full (D : DPat) : Full (patx D.1) := (isFull_iff D.1).mp D.2

/-- For one θ the embeddings are the shifts of the iterates. -/
theorem emb_iff {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I J : Type v} [LinearOrder I] [WellFoundedLT I] [LinearOrder J]
    [WellFoundedLT J] (g : (plus r h).Iter I → (plus r h).Iter J) :
    decomp.Emb ⟨θ, r, h, I⟩ ⟨θ, r, h, J⟩ g ↔ ∃ (σ : I → J) (hσ : StrictMono σ), g = (plus r h).ext hσ := by
  refine exists_congr fun σ => ⟨fun ⟨hσ, e⟩ => ⟨hσ, funext fun p => ?_⟩, fun ⟨hσ, e⟩ => ⟨hσ, fun L => ?_⟩⟩
  · obtain ⟨L, rfl⟩ := all_named r h p
    exact (e L).trans (ext_name r h hσ L).symm
  · rw [e]; exact ext_name r h hσ L

/-! ### Which patterns occur -/

theorem decomp_occ (w : Iterate.{u, v}) : decomp.Occ w := by
  obtain ⟨θ, r, h, I⟩ := w
  rcases finite_or_infinite I with f | i
  · have := Fintype.ofFinite I
    let e : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
    obtain ⟨_, k⟩ := occFin_primrec.comp (Primrec.const (Fintype.card I)) (Primrec.subtype_val (hp := isFull_primrec))
    refine computablePred_of k.to_comp fun D => decide_eq_true_iff.trans ((occFin_iff r h _ D.1).trans ?_)
    constructor
    · rintro ⟨x, H⟩
      choose L hL using fun a => all_named r h (x a)
      obtain rfl : (fun a => pt r h (L a)) = x := funext hL
      exact ⟨_, (cop_map r h r h e.strictMono L _).mpr H⟩
    · rintro ⟨x, H⟩
      choose L hL using fun a => all_named r h (x a)
      obtain rfl : (fun a => pt r h (L a)) = x := funext hL
      exact ⟨_, (cop_map r h r h e.symm.strictMono L _).mpr H⟩
  · obtain ⟨_, k⟩ := occ_primrec.comp (Primrec.subtype_val (hp := isFull_primrec))
    exact computablePred_of k.to_comp fun D => decide_eq_true_iff.trans (occ_infinite r h (J := I) D.1)

/-! ### Least copies and their comparison -/

/-- The least copies along a well-order and those along ω are compared in the same way. -/
theorem world_least {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I] [WellFoundedLT I] :
    ∃ F : ∀ D : DPat, (∃ x : Fin D.1.1 → (plus r h).Iter I, Cop r h (patx D.1) x) → Fin D.1.1 → (plus r h).Iter I,
      (∀ D o, IsLeast' r h (patx D.1) (F D o)) ∧ ∀ D D' o o', ∃ (x : Fin D.1.1 → (plus r h).Iter ℕ) (y : Fin D'.1.1 → (plus r h).Iter ℕ),
        IsLeast' r h (patx D.1) x ∧ IsLeast' r h (patx D'.1) y ∧ ∀ a b, F D' o' b < F D o a ↔ y b < x a := by
  -- it is enough to give names of both least copies that compare alike
  suffices H : ∃ (R : Tm I → Tm ℕ → Prop), (∀ {K K' : Tm I} {L L' : Tm ℕ}, R K L → R K' L' → (pt r h K < pt r h K' ↔ pt r h L < pt r h L')) ∧
      ∀ D : DPat, (∃ x : Fin D.1.1 → (plus r h).Iter I, Cop r h (patx D.1) x) → ∃ (K : Fin D.1.1 → Tm I) (L : Fin D.1.1 → Tm ℕ),
        (∀ a, R (K a) (L a)) ∧ IsLeast' r h (patx D.1) (fun a => pt r h (K a)) ∧ IsLeast' r h (patx D.1) fun a => pt r h (L a) by
    obtain ⟨R, hR, H⟩ := H
    choose K L h1 h2 h3 using H
    exact ⟨fun D o a => pt r h (K D o a), h2, fun D D' o o' => ⟨_, _, h3 D o, h3 D' o', fun a b => hR (h1 D' o' b) (h1 D o a)⟩⟩
  -- the least copy along ω
  have om (D : DPat) (ex : ∃ x : Fin D.1.1 → (plus r h).Iter ℕ, Cop r h (patx D.1) x) : ∃ L : Fin D.1.1 → Tm ℕ,
      (∀ a, nrm (L a) = L a) ∧ IsLeast' r h (patx D.1) fun a => pt r h (L a) := by
    obtain ⟨x, hx⟩ := least_nat r h (full D) ex
    choose L hL using fun a => all_named r h (x a)
    have e : (fun a => pt r h (nrm (L a))) = x := funext fun a => ((pt_eq_iff r h _ _).mpr (nrm_idem _)).trans (hL a)
    exact ⟨fun a => nrm (L a), fun a => nrm_idem _, e ▸ hx⟩
  rcases finite_or_infinite I with f | i
  · -- finitely many indices: the least copy along ω uses the first ones only
    have := Fintype.ofFinite I
    let e : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
    let σ : I → ℕ := fun i => (e.symm i).val
    have hσ : StrictMono σ := fun i j l => e.symm.strictMono l
    refine ⟨fun K L => L = K.map (ren σ), fun {K K' L L'} e e' => by rw [e, e']; exact (lt_ren r h r h hσ K K').symm, ?_⟩
    rintro D ⟨z, hz⟩
    choose Z hZ using fun a => all_named r h (z a)
    obtain rfl : (fun a => pt r h (Z a)) = z := funext hZ
    have cz := (cop_map r h r h hσ Z _).mpr hz
    obtain ⟨L, nL, hL⟩ := om D ⟨_, cz⟩
    have b (a) : ∀ t ∈ L a, ∀ i, t.1 = some i → i < Fintype.card I := by
      refine (before_iff r h _ _).mp ((hL.2 _ cz a).trans_lt ((before_iff r h _ _).mpr fun t ht i hi => ?_))
      obtain ⟨⟨o, l⟩, -, rfl⟩ := List.mem_map.mp ht
      cases o with
      | none => exact absurd hi (by simp [ren])
      | some j => rw [← Option.some.inj hi]; exact (e.symm j).2
    choose K hK using fun a => pull _ (b a)
    have key (a) : L a = ((K a).map (ren e)).map (ren σ) := by
      rw [← hK a, List.map_map]
      refine List.map_congr_left fun t _ => ?_
      obtain ⟨_ | i, l⟩ := t
      · rfl
      · simp [ren, σ]
    refine ⟨fun a => (K a).map (ren e), L, key, ⟨(cop_map r h r h hσ _ _).mp ?_, fun y hy a => ?_⟩, hL⟩
    · rw [← funext fun a => congrArg (pt r h) (key a)]; exact hL.1
    · choose Y hY using fun a => all_named r h (y a)
      obtain rfl : (fun a => pt r h (Y a)) = y := funext hY
      have := hL.2 _ ((cop_map r h r h hσ Y _).mpr hy) a
      change pt r h (L a) ≤ _ at this
      rw [key a] at this
      exact not_lt.mp ((lt_ren r h r h hσ _ _).not.mp (not_lt.mpr this))
  · obtain ⟨en, hen⟩ := exists_first (J := I)
    have hs := First.strict hen
    refine ⟨fun K L => K = L.map (ren en), fun {K K' L L'} e e' => by rw [e, e']; exact lt_ren r h r h hs L L', fun D o => ?_⟩
    obtain ⟨L, nL, hL⟩ := om D ((occ_iff r h D.1).mp ((occ_infinite r h D.1).mpr o))
    refine ⟨_, L, fun a => rfl, ?_, hL⟩
    have := least_agree r h r h hL hen o
    simpa only [nL] using this

/-- The codes of two names, in the other order. -/
def swapN (q : (DPat × ℕ) × (DPat × ℕ)) : (Dat × ℕ) × (Dat × ℕ) := ((q.2.1.1, q.2.2), (q.1.1.1, q.1.2))

theorem swapN_primrec : Primrec swapN := by
  have nm : Primrec fun p : DPat × ℕ => ((p.1.1, p.2) : Dat × ℕ) :=
    ((Primrec.subtype_val (hp := isFull_primrec)).comp Primrec.fst).pair Primrec.snd
  exact (nm.comp Primrec.snd).pair (nm.comp Primrec.fst)

/-- The comparison of names of `MeasExpProg`. -/
def cmpN (q : (Dat × ℕ) × (Dat × ℕ)) : Bool := cmpName q.1.1 q.1.2 q.2.1 q.2.2

/-- The test for all worlds. -/
def decompTest (q : (DPat × ℕ) × (DPat × ℕ)) : Bool := !cmpN (swapN q)

theorem decompTest_primrec : Primrec decompTest := Primrec.not.comp ((show Primrec cmpN from cmpName_primrec).comp swapN_primrec)

/-- **One comparison of names for all worlds.** -/
theorem decomp_uniform : (decomp.{u, v}).Uniform := by
  refine ⟨decompTest, decompTest_primrec.to_comp, fun w D D' o o' => ?_⟩
  obtain ⟨F, l, hF⟩ := world_least w.reg w.unc w.I
  obtain ⟨x, y, hx, hy, e⟩ := hF D D' o o'
  refine ⟨_, _, l D o, l D' o', fun a b => ?_⟩
  have := cmpName_iff w.reg w.unc hy hx b a
  refine Iff.trans ?_ (((e a b).trans this.symm).not.symm.trans not_lt)
  change (!cmpName D'.1 b D.1 a) = true ↔ _
  simp

/-! ### Recovery -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J]

/-- The decomposed pattern of all facts about the closure of a tuple of names, as a code. -/
noncomputable def tyP (N : ℕ) (v : List (Tm I)) : DPat := ⟨tyD r h N (ptl r h (clo v)), (isFull_iff _).mpr (ty_full r h N v)⟩

/-- A map that carries copies of decomposed patterns to copies comes from an increasing map of the indices. -/
theorem recover_dec [Nonempty J] {g : (plus r h).Iter I → (plus r' h').Iter J}
    (H : ∀ (D : DPat) x, Cop r h (patx D.1) x → Cop r' h' (patx D.1) (g ∘ x)) :
    ∃ σ : I → J, StrictMono σ ∧ ∀ L, g (pt r h L) = pt r' h' (L.map (ren σ)) := by
  have use (v : List (Tm I)) : ∃ σ : I → J, (∀ i i', Sd v i → Sd v i' → i < i' → σ i < σ i') ∧
      ∀ K ∈ v, g (pt r h K) = pt r' h' ((nrm K).map (ren σ)) := by
    obtain ⟨N, hN⟩ := exists_pw v
    obtain ⟨σ, h1, h2⟩ := rigid r h r' h' hN (H (tyP r h N v) (ptl r h (clo v)) ((cop_ty r h r h _).mpr fun _ _ => Iff.rfl))
    refine ⟨σ, h1, fun K hK => ?_⟩
    obtain ⟨a, e1, e2⟩ := ptl_mem r h (mem_clo.mpr (.inl hK) : K ∈ clo v)
    have := h2 a
    rw [e2] at this
    exact (congrArg g e1.symm).trans this
  have sd (i : I) : nrm ([(some i, [])] : Tm I) = [(some i, [])] := rfl
  have inj {j j' : J} (e : pt r' h' [(some j, [])] = pt r' h' [(some j', [])]) : j = j' := by
    have := (pt_eq_iff r' h' _ _).mp e
    have : ([(some j, [])] : Tm J) = [(some j', [])] := this
    simpa using this
  have one (i : I) : ∃ j : J, g (pt r h [(some i, [])]) = pt r' h' [(some j, [])] := by
    obtain ⟨σ, -, e⟩ := use [[(some i, [])]]
    exact ⟨σ i, e _ List.mem_cons_self⟩
  choose σ hσ using one
  have mono : StrictMono σ := fun i i' l => by
    obtain ⟨τ, t, e⟩ := use [[(some i, [])], [(some i', [])]]
    have e1 := e [(some i, [])] (by simp)
    have e2 := e [(some i', [])] (by simp)
    rw [hσ] at e1 e2
    rw [inj e1, inj e2]
    exact t i i' ⟨[(some i, [])], by simp, (some i, []), List.mem_cons_self, rfl⟩ ⟨[(some i', [])], by simp, (some i', []), List.mem_cons_self, rfl⟩ l
  refine ⟨σ, mono, fun L => ?_⟩
  obtain ⟨τ, -, e⟩ := use (L :: (nrm L).map fun t => [(t.1, [])])
  rw [e L List.mem_cons_self, ← map_nrm_ren r' h' mono]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨_ | i, l⟩ := t
  · rfl
  · have := e [(some i, [])] (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, ht, rfl⟩))
    rw [hσ] at this
    have : σ i = τ i := inj this
    simp [ren, this]

/-- The same without indices in J: then there are none in I. -/
theorem recover_empty [IsEmpty J] {g : (plus r h).Iter I → (plus r' h').Iter J}
    (H : ∀ (D : DPat) x, Cop r h (patx D.1) x → Cop r' h' (patx D.1) (g ∘ x)) :
    ∃ σ : I → J, StrictMono σ ∧ ∀ L, g (pt r h L) = pt r' h' (L.map (ren σ)) := by
  choose nm hnm using all_named r' h' (I := J)
  let τ : J → ℕ := isEmptyElim
  have hτ : StrictMono τ := fun j => isEmptyElim j
  obtain ⟨σ, hσ, e⟩ := recover_dec r h r' h' (J := ℕ) (g := fun p => pt r' h' ((nm (g p)).map (ren τ))) fun D x hx => by
    refine (cop_map r' h' r' h' hτ (fun a => nm (g (x a))) _).mpr ?_
    have := H D x hx
    rwa [show (fun a => pt r' h' (nm (g (x a)))) = g ∘ x from funext fun a => hnm _]
  have em : IsEmpty I := ⟨fun i => by
    have e := e [(some i, [])]
    have l : pt r' h' ((nm (g (pt r h [(some i, [])]))).map (ren τ)) < pt r' h' [(some 0, [])] := by
      refine (before_iff r' h' _ 0).mpr fun t ht k hk => ?_
      obtain ⟨⟨_ | j, l⟩, -, rfl⟩ := List.mem_map.mp ht
      · exact absurd hk (by simp [ren])
      · exact isEmptyElim j
    rw [e] at l
    exact absurd ((before_iff r' h' _ 0).mp l _ List.mem_cons_self (σ i) rfl) (Nat.not_lt_zero _)⟩
  refine ⟨isEmptyElim, fun i => isEmptyElim i, fun L => ?_⟩
  rw [← hnm (g (pt r h L)), ← eq_ren r' h' r' h' hτ]
  refine (e L).trans (congrArg _ ?_)
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨_ | i, l⟩ := t
  · rfl
  · exact isEmptyElim i

end

/-- **Recovery**: the maps that carry copies of decomposed patterns to copies are the shifts. -/
theorem decomp_recover (w w' : Iterate.{u, v}) : decomp.Recover w w' := by
  intro g
  constructor
  · intro H
    rcases isEmpty_or_nonempty w'.I with e | e
    · exact recover_empty w.reg w.unc w'.reg w'.unc H
    · exact recover_dec w.reg w.unc w'.reg w'.unc H
  · rintro ⟨σ, hσ, e⟩ D x hx
    choose L hL using fun a => all_named w.reg w.unc (x a)
    obtain rfl : (fun a => pt w.reg w.unc (L a)) = x := funext hL
    have := (cop_map w.reg w.unc w'.reg w'.unc hσ L _).mpr hx
    rwa [← funext fun a => e (L a)] at this

/-- **The decomposed patterns with addition and the maps x ↦ x·ω^(ω^j) pass the test**, for all regular uncountable θ and all well-orders of
the indices. -/
theorem decomp_passes : (decomp.{u, v}).Passes := Level.passes_of decomp_occ decomp_uniform decomp_recover

/-- Any two worlds embed in one world. -/
theorem decomp_common : (decomp.{u, v}).Common := by
  intro w w'
  have wf : WellFoundedLT (w.I ⊕ₗ w'.I) := ⟨Sum.lex_wf w.wf.wf w'.wf.wf⟩
  let W : Iterate.{u, v} := ⟨w.θ, w.reg, w.unc, w.I ⊕ₗ w'.I⟩
  have go (x : Iterate.{u, v}) (σ : x.I → W.I) (hσ : StrictMono σ) : ∃ g, decomp.Emb x W g := by
    choose nm hnm using all_named x.reg x.unc (I := x.I)
    exact ⟨fun p => pt W.reg W.unc ((nm p).map (ren σ)), σ, hσ, fun L => (eq_ren x.reg x.unc W.reg W.unc hσ _ _).mpr (hnm _)⟩
  obtain ⟨g, hg⟩ := go w (fun i => Sum.inlₗ i) Sum.Lex.inl_strictMono
  obtain ⟨g', hg'⟩ := go w' (fun i => Sum.inrₗ i) Sum.Lex.inr_strictMono
  exact ⟨W, g, g', hg, hg'⟩

/-- Not every world carries every pattern that occurs, but along infinite orders the same patterns occur, whatever θ is. -/
theorem decomp_occurs_eq (w w' : Iterate.{u, v}) [Infinite w.I] [Infinite w'.I] (D : DPat) : decomp.Occurs D w ↔ decomp.Occurs D w' :=
  (occ_infinite w.reg w.unc (J := w.I) D.1).symm.trans (occ_infinite w'.reg w'.unc (J := w'.I) D.1)

end LogicUnity.CrossRepo.MainBench
