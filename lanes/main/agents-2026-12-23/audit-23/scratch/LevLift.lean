import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnShort

/-! audit-23: `lev_lift`: the levels over `lift c U` are the levels over the class of the subsets of κ in U. So `numb_level` speaks of L_δ[U].
`numb_level_own` is `numb_level` in this form. Method: `lev_proper` of audit-22 (`LevClub.lean`). -/
namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel
set_option autoImplicit false
universe u
variable {V V' X : Set ZFSet.{u}} {κ : Ordinal.{u}} {U : Set (Set Ordinal.{u})}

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

/-- Sets of ordinals whose part below κ is in U. -/
def lf (κ : Ordinal.{u}) (U : Set (Set Ordinal.{u})) : Set (Set Ordinal.{u}) := {Y | Y ∩ Iio κ ∈ U}

/-- The subsets of κ in U. -/
def pt (κ : Ordinal.{u}) (U : Set (Set Ordinal.{u})) : Set (Set Ordinal.{u}) := {Y | Y ⊆ Iio κ ∧ Y ∈ U}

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

theorem cls_proper {y : ZFSet.{u}} : y ∈ cls (pt κ U) ↔ y ∈ cls (lf κ U) ∧ ∀ w ∈ y, w ∈ κ.toZFSet := by
  constructor
  · rintro ⟨⟨s, c⟩, o⟩
    refine ⟨⟨?_, o⟩, fun w hw => ?_⟩
    · rw [lf, mem_setOf_eq, inter_eq_left.mpr s]; exact c
    · obtain ⟨a, rfl⟩ := o w hw
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (s hw)
  · rintro ⟨⟨c, o⟩, s⟩
    have s' : {a : Ordinal.{u} | a.toZFSet ∈ y} ⊆ Iio κ := fun a ha => Ordinal.toZFSet_mem_toZFSet_iff.mp (s _ ha)
    refine ⟨⟨s', ?_⟩, o⟩
    rw [lf, mem_setOf_eq, inter_eq_left.mpr s'] at c; exact c

theorem same {y z : ZFSet.{u}} (e : ∀ w, w ∈ y ↔ w ∈ z ∧ w ∈ κ.toZFSet) :
    {a : Ordinal.{u} | a.toZFSet ∈ z} ∈ lf κ U ↔ {a : Ordinal.{u} | a.toZFSet ∈ y} ∈ lf κ U := by
  have : {a : Ordinal.{u} | a.toZFSet ∈ z} ∩ Iio κ = {a : Ordinal.{u} | a.toZFSet ∈ y} ∩ Iio κ := by
    ext a
    have k : a.toZFSet ∈ κ.toZFSet ↔ a < κ := Ordinal.toZFSet_mem_toZFSet_iff
    simp only [mem_inter_iff, mem_setOf_eq, mem_Iio, e, k]; tauto
  rw [lf, mem_setOf_eq, mem_setOf_eq, this]

/-- **The levels over the lifted class are the levels over U itself**, as a class of subsets of κ. -/
theorem lev_lift (a : Ordinal.{u}) : Lev (cls (lf κ U)) a = Lev (cls (pt κ U)) a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have step : ∀ b < a, Def (cls (lf κ U)) (Lev (cls (lf κ U)) b) = Def (cls (pt κ U)) (Lev (cls (pt κ U)) b) := by
      intro b hb
      rw [← ih b hb]
      rcases le_or_gt b κ with l | l
      · refine def_congr fun y hy => ⟨fun m => cls_proper.mpr ⟨m, fun w hw => ?_⟩, fun m => (cls_proper.mp m).1⟩
        obtain ⟨o, rfl⟩ := m.2 w hw
        have := (ZFSet.rank_lt_of_mem hw).trans (rank_lt hy)
        rw [Ordinal.rank_toZFSet] at this
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (this.trans_le l)
      · set X := Lev (cls (lf κ U)) b with hX
        have t : Trans' X := lev_transitive b
        let T : X := ⟨κ.toZFSet, (ord_mem b κ).mpr l⟩
        -- the part below θ of an element of the class is in X
        have part : ∀ z ∈ X, (∀ w ∈ z, ∃ o : Ordinal.{u}, o.toZFSet = w) → ∃ y ∈ X, ∀ w, w ∈ y ↔ w ∈ z ∧ w ∈ T.1 := by
          intro z hz o
          obtain ⟨c, hc, n, φ, p, e⟩ := mem_lev.mp hz
          rcases le_or_gt c κ with l' | l'
          · refine ⟨z, hz, fun w => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩⟩
            obtain ⟨d, rfl⟩ := o w h
            have := (ord_mem c d).mp ((e _).mp h).1
            exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (this.trans_le l')
          · obtain ⟨y, hy, ey⟩ := lev_cut (V := cls (lf κ U)) (a := c)
              (and' (sub.{u+1} φ (Fin.snoc (fun i => i.succ.castSucc) (Fin.last (n+1)))) (mem' (Fin.last (n+1)) 0) : F (n+1+1))
              (Fin.cons (⟨κ.toZFSet, (ord_mem c κ).mpr l'⟩ : Lev (cls (lf κ U)) c) p : Fin (n+1) → Lev (cls (lf κ U)) c)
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
          have ho (w : X) := tr_ordF (V := cls (pt κ U)) t (Fin.last 2) (Fin.snoc (Fin.snoc (fun _ => T) z : Fin 2 → X) w : Fin 3 → X)
          have v0 : (Fin.snoc (fun _ => T) z : Fin 2 → X) 0 = T := rfl
          have v1 : (Fin.snoc (fun _ => T) z : Fin 2 → X) 1 = z := rfl
          simp only [In', Fin.snoc_last] at ho
          simp only [In', ψ, tr_and, tr_all, tr_imp, tr_ex, tr_iff, tr_mem, tr_big, Fin.snoc_last, Fin.snoc_castSucc, ho, v0, v1]
          constructor
          · intro h
            obtain ⟨y, hy, ey⟩ := part z.1 z.2 h.2
            refine ⟨fun w hw => ?_, ⟨y, hy⟩, cls_proper.mpr ⟨⟨(same ey).mp h.1, fun w hw => h.2 w ((ey w).mp hw).1⟩, fun w hw => ((ey w).mp hw).2⟩, fun w => ey w⟩
            obtain ⟨o, e⟩ := h.2 w hw
            rw [← e]; exact ZFSet.isOrdinal_toZFSet o
          · rintro ⟨o, y, hy, ey⟩
            have ey' : ∀ w, w ∈ y.1 ↔ w ∈ z.1 ∧ w ∈ T.1 := fun w =>
              ⟨fun h => (ey ⟨w, t _ y.2 w h⟩).mp h, fun h => (ey ⟨w, t _ z.2 w h.1⟩).mpr h⟩
            refine ⟨(same ey').mpr (cls_proper.mp hy).1.1, fun w hw => ?_⟩
            have := o ⟨w, t _ z.2 w hw⟩ hw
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

/-- **`numb_level` for U itself**: for an ample δ the subsets of κ with a number below δ are the subsets of κ in L_δ[U]. -/
theorem numb_level_own {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (hδ : Ample (typeLT A)) (X : Set (Iio c)) :
    Numb c U X ↔ os (place c) (im c X) ∈ Lev (cls (pt (place c) U)) (typeLT A) := by
  rw [numb_level hδ, ← lev_lift]; rfl
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.lev_lift
#print axioms LogicUnity.CrossRepo.MainCoitPart.numb_level_own
