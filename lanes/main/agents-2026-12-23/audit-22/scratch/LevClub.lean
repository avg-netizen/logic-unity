import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevSame

/-! audit-22: the predicate `cls (clubs θ)`, and the hypotheses of `measure_sets`.
`lev_low`: up to level θ + 1 the levels over the club filter are those of L. `lev_proper`: it makes no difference that `clubs θ` also has sets that are not
subsets of θ. `long`: a normal measure on all subsets gives iterates of `pairRule` longer than an ample ordinal above θ. -/
namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel
open MainCoit (Stage clubs ClubIn)
open SubtleOmega (NormalMeasure)
set_option autoImplicit false
universe u
variable {V V' X : Set ZFSet.{u}} {θ : Cardinal.{u}}

theorem def_congr (h : ∀ y ∈ X, y ∈ V ↔ y ∈ V') : Def V X = Def V' X := by
  have e : (fun x : X => x.1 ∈ V) = fun x : X => x.1 ∈ V' := funext fun x => propext (h _ x.2)
  unfold Def In'; rw [e]

/-- The levels depend only on the elements of the levels that are in the predicate. -/
theorem lev_congr (a : Ordinal.{u}) (h : ∀ b < a, ∀ y ∈ Lev V b, y ∈ V ↔ y ∈ V') : Lev V a = Lev V' a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    ext y
    rw [mem_lev, mem_lev]
    refine exists_congr fun b => and_congr_right fun hb => ?_
    rw [← ih b hb fun c hc => h c (hc.trans hb), def_congr (h b hb)]

/-- A set of the club class has rank at least θ. -/
theorem cls_rank {y : ZFSet.{u}} (h : y ∈ cls (clubs θ)) : θ.ord ≤ y.rank := by
  obtain ⟨⟨C, ⟨-, hC⟩, sub⟩, -⟩ := h
  by_contra l
  obtain ⟨c, hc, le⟩ := hC.isCofinal ⟨y.rank, not_le.mp l⟩
  have m : c.1.toZFSet ∈ y := sub hc
  have := ZFSet.rank_lt_of_mem m
  rw [Ordinal.rank_toZFSet] at this
  exact absurd this (not_lt.mpr le)

/-- **Up to θ + 1 the levels over the club filter are the levels of L.** -/
theorem lev_low {a : Ordinal.{u}} (h : a ≤ Order.succ θ.ord) : Lev (cls (clubs θ)) a = Lev ∅ a := by
  refine lev_congr a fun b hb y hy => iff_of_false (fun m => ?_) (notMem_empty y)
  exact absurd ((rank_lt hy).trans_le (Order.lt_succ_iff.mp (hb.trans_le h))) (not_lt.mpr (cls_rank m))

/-! ### The club filter as a filter on θ -/

/-- The subsets of θ that contain a club. -/
def proper (θ : Cardinal.{u}) : Set (Set Ordinal.{u}) := {X | X ⊆ Iio θ.ord ∧ X ∈ clubs θ}

/-- If V' is definable over (X, ∈, V), then definable sets for V' are definable for V. -/
theorem def_mono {m : ℕ} (ψ : F (m+1)) (q : Fin m → X) (h : ∀ z : X, z.1 ∈ V' ↔ In' V X ψ (Fin.snoc q z)) : Def V' X ⊆ Def V X := by
  have key : ∀ (n : ℕ) (φ : F n), ∃ χ : F (m+n), ∀ v : Fin n → X, In' V' X φ v ↔ In' V X χ (Fin.append q v) := by
    refine Rel.formula_ind ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun n => ⟨bot', fun v => Iff.rfl⟩
    · exact fun n i j => ⟨eq' (Fin.natAdd m i) (Fin.natAdd m j), fun v => by simp only [In', tr_eq, Fin.append_right]⟩
    · exact fun n i j => ⟨mem' (Fin.natAdd m i) (Fin.natAdd m j), fun v => by simp only [In', tr_mem, Fin.append_right]⟩
    · intro n i
      refine ⟨sub.{u+1} ψ (Fin.snoc (Fin.castAdd n) (Fin.natAdd m i)), fun v => ?_⟩
      rw [In', In', tr_sub, tr_big]
      refine (h (v i)).trans (iff_of_eq (congrArg (Tr _ _ ψ) ?_))
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
    · rintro n φ ψ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨imp' a b, fun v => imp_congr (ha v) (hb v)⟩
    · rintro n φ ⟨a, ha⟩
      refine ⟨all' (n := m+n) fun _ => a, fun v => forall_congr' fun x => (ha _).trans (iff_of_eq (congrArg (Tr _ _ a) ?_))⟩
      exact Fin.append_snoc q v x
  rintro y ⟨n, φ, p, e⟩
  obtain ⟨χ, hχ⟩ := key _ φ
  refine ⟨m+n, χ, Fin.append q p, fun z => (e z).trans (exists_congr fun hz => (hχ _).trans (iff_of_eq (congrArg (Tr _ _ χ) ?_)))⟩
  exact Fin.append_snoc q p _

theorem cls_proper {y : ZFSet.{u}} : y ∈ cls (proper θ) ↔ y ∈ cls (clubs θ) ∧ ∀ w ∈ y, w ∈ θ.ord.toZFSet := by
  constructor
  · rintro ⟨⟨s, c⟩, o⟩
    refine ⟨⟨c, o⟩, fun w hw => ?_⟩
    obtain ⟨a, rfl⟩ := o w hw
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (s hw)
  · rintro ⟨⟨c, o⟩, s⟩
    exact ⟨⟨fun a ha => Ordinal.toZFSet_mem_toZFSet_iff.mp (s _ ha), c⟩, o⟩

/-- **The levels over `clubs θ` are the levels over the club filter on θ in the usual sense**, a family of subsets of θ. -/
theorem lev_proper (a : Ordinal.{u}) : Lev (cls (clubs θ)) a = Lev (cls (proper θ)) a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have step : ∀ b < a, Def (cls (clubs θ)) (Lev (cls (clubs θ)) b) = Def (cls (proper θ)) (Lev (cls (proper θ)) b) := by
      intro b hb
      rw [← ih b hb]
      rcases le_or_gt b θ.ord with l | l
      · refine def_congr fun y hy => iff_of_false (fun m => ?_) fun m => ?_
        · exact absurd ((rank_lt hy).trans_le l) (not_lt.mpr (cls_rank m))
        · exact absurd ((rank_lt hy).trans_le l) (not_lt.mpr (cls_rank (cls_proper.mp m).1))
      · set X := Lev (cls (clubs θ)) b with hX
        have t : Trans' X := lev_transitive b
        let T : X := ⟨θ.ord.toZFSet, (ord_mem b θ.ord).mpr l⟩
        -- the part below θ of an element of the class is in X
        have part : ∀ z ∈ X, (∀ w ∈ z, ∃ o : Ordinal.{u}, o.toZFSet = w) → ∃ y ∈ X, ∀ w, w ∈ y ↔ w ∈ z ∧ w ∈ T.1 := by
          intro z hz o
          obtain ⟨c, hc, n, φ, p, e⟩ := mem_lev.mp hz
          rcases le_or_gt c θ.ord with l' | l'
          · refine ⟨z, hz, fun w => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩⟩
            obtain ⟨d, rfl⟩ := o w h
            have := (ord_mem c d).mp ((e _).mp h).1
            exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (this.trans_le l')
          · obtain ⟨y, hy, ey⟩ := lev_cut (V := cls (clubs θ)) (a := c)
              (and' (sub.{u+1} φ (Fin.snoc (fun i => i.succ.castSucc) (Fin.last (n+1)))) (mem' (Fin.last (n+1)) 0) : F (n+1+1))
              (Fin.cons (⟨θ.ord.toZFSet, (ord_mem c θ.ord).mpr l'⟩ : Lev (cls (clubs θ)) c) p : Fin (n+1) → Lev (cls (clubs θ)) c)
            refine ⟨y, lev_mono (Order.succ_le_of_lt hc) hy, fun w => ?_⟩
            rw [ey w, e w, ← exists_and_right]
            refine exists_congr fun hw => ?_
            rw [In', tr_and, tr_sub, tr_mem]
            refine and_congr (iff_of_eq (congrArg (Tr _ _ φ) ?_)) ?_
            · funext k
              refine Fin.lastCases ?_ (fun k => ?_) k
              · simp
              · simp only [Function.comp, Fin.snoc_castSucc]
                rw [Fin.cons_succ]
            · have : (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc := rfl
              rw [this, Fin.snoc_last, Fin.snoc_castSucc, Fin.cons_zero]
        refine subset_antisymm ?_ ?_
        · -- z ∈ clubs iff its elements are ordinals and its part below θ is in the proper filter
          let ψ : F 2 := and' (all' fun w => imp' (mem' w (1 : Fin 2).castSucc) (ordF w))
            (ex' fun y => and' (big' y) (all' fun w => iff' (mem' w y.castSucc)
              (and' (mem' w (1 : Fin 2).castSucc.castSucc) (mem' w (0 : Fin 2).castSucc.castSucc))))
          refine def_mono (m := 1) ψ (fun _ => T) fun z => ?_
          have ho (w : X) := tr_ordF (V := cls (proper θ)) t (Fin.last 2) (Fin.snoc (Fin.snoc (fun _ => T) z : Fin 2 → X) w : Fin 3 → X)
          have v0 : (Fin.snoc (fun _ => T) z : Fin 2 → X) 0 = T := rfl
          have v1 : (Fin.snoc (fun _ => T) z : Fin 2 → X) 1 = z := rfl
          simp only [In', Fin.snoc_last] at ho
          simp only [In', ψ, tr_and, tr_all, tr_imp, tr_ex, tr_iff, tr_mem, tr_big, Fin.snoc_last, Fin.snoc_castSucc, ho, v0, v1]
          constructor
          · intro h
            obtain ⟨y, hy, ey⟩ := part z.1 z.2 h.2
            refine ⟨fun w hw => ?_, ⟨y, hy⟩, cls_proper.mpr ⟨⟨?_, fun w hw => h.2 w ((ey w).mp hw).1⟩, fun w hw => ((ey w).mp hw).2⟩, fun w => ey w⟩
            · obtain ⟨o, e⟩ := h.2 w hw
              rw [← e]; exact ZFSet.isOrdinal_toZFSet o
            · obtain ⟨C, hC, s⟩ := h.1
              exact ⟨C, hC, fun c hc => (ey _).mpr ⟨s hc, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hC.1 hc)⟩⟩
          · rintro ⟨o, y, hy, ey⟩
            obtain ⟨⟨C, hC, s⟩, -⟩ := (cls_proper.mp hy).1
            refine ⟨⟨C, hC, fun c hc => ?_⟩, fun w hw => ?_⟩
            · have m : c.toZFSet ∈ y.1 := s hc
              exact ((ey ⟨_, t _ y.2 _ m⟩).mp m).1
            · have := o ⟨w, t _ z.2 w hw⟩ hw
              exact ⟨_, this.toZFSet_rank_eq⟩
        · let ψ : F 2 := and' (big' 1) (all' fun w => imp' (mem' w (1 : Fin 2).castSucc) (mem' w (0 : Fin 2).castSucc))
          refine def_mono (m := 1) ψ (fun _ => T) fun z => ?_
          have v0 : (Fin.snoc (fun _ => T) z : Fin 2 → X) 0 = T := rfl
          have v1 : (Fin.snoc (fun _ => T) z : Fin 2 → X) 1 = z := rfl
          simp only [In', ψ, tr_and, tr_all, tr_imp, tr_mem, tr_big, Fin.snoc_last, Fin.snoc_castSucc, v0, v1]
          rw [cls_proper]
          exact and_congr_right fun _ => ⟨fun h w hw => h w hw, fun h w hw => h ⟨w, t _ z.2 w hw⟩ hw⟩
    ext y
    rw [mem_lev, mem_lev]
    exact exists_congr fun b => and_congr_right fun hb => by rw [step b hb]

/-- The predicate is not empty at level θ + 2: θ itself is in it. -/
theorem theta_in (h : ℵ₀ < θ) : θ.ord.toZFSet ∈ cls (clubs θ) ∧ θ.ord.toZFSet ∈ Lev (cls (clubs θ)) (Order.succ θ.ord) := by
  refine ⟨⟨⟨Iio θ.ord, ⟨subset_rfl, ?_⟩, fun a ha => Ordinal.toZFSet_mem_toZFSet_iff.mpr ha⟩, fun z hz => ?_⟩, (ord_mem _ _).mpr (Order.lt_succ _)⟩
  · have : ((↑) ⁻¹' Iio θ.ord : Set (Iio θ.ord)) = Set.univ := eq_univ_of_forall fun x => x.2
    rw [this]; exact ⟨by simp, fun x => ⟨x, trivial, le_rfl⟩⟩
  · obtain ⟨a, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz; exact ⟨a, rfl⟩

/-! ### Long iterates -/

/-- The iterate for Ω + J is at least as long as J. -/
theorem iter_long {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) (E : Ordinal.{u}) (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    E ≤ typeLT ((ofRule E.ToType U pairRule).Iter I) := by
  let L := ofRule E.ToType U pairRule
  have nm (j : E.ToType) : (fun _ : I → Ω => (Sum.inrₗ j : Ω ⊕ₗ E.ToType)) ∈ L.names I := ⟨0, fun _ => Sum.inrₗ j, Fin.elim0, trivial, rfl⟩
  have st : StrictMono fun j : E.ToType => L.el _ (nm j) := fun i j l =>
    L.el_lt.mpr (ae_of_forall _ fun _ => Sum.Lex.inr_lt_inr_iff.mpr l)
  conv_lhs => rw [← Ordinal.type_toType E]
  exact Ordinal.type_le_iff'.mpr ⟨(OrderEmbedding.ofStrictMono _ st).ltEmbedding⟩

/-- **All hypotheses of `measure_sets` can be met with an ample E above θ**, if there is a normal measure on all subsets of Ω. -/
theorem long {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) : ∃ (θ : Cardinal.{u}) (E : Ordinal.{u}) (J : Type u)
    (_ : LinearOrder J) (_ : WellFoundedLT J), θ.IsRegular ∧ ℵ₀ < θ ∧ (allSets U).size < θ ∧ Ample E ∧ θ.ord < E ∧
      E ≤ typeLT ((ofRule J U pairRule).Iter (Stage θ)) := by
  let θ := Order.succ (max (allSets U).size ℵ₀)
  have h : ℵ₀ < θ := (le_max_right _ _).trans_lt (Order.lt_succ _)
  exact ⟨θ, (Order.succ θ).ord, (Order.succ θ).ord.ToType, inferInstance, inferInstance, isRegular_succ (le_max_right _ _), h,
    (le_max_left _ _).trans_lt (Order.lt_succ _), ample_card (h.trans (Order.lt_succ _)), ord_lt_ord.mpr (Order.lt_succ _), iter_long U _ _⟩
end LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainCoitPart
#print axioms lev_low
#print axioms lev_proper
#print axioms theta_in
#print axioms long
