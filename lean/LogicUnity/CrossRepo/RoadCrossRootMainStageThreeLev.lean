import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnShort

/-!
# The levels over a measure and over the club filter: what the page on stage 3 needs besides the main theorems

For `lanes/main/stage-3/EXPOSITION.md`. The proofs are those of the checks of audits 21, 22 and 23; only `lev_proper` has a new, short one.

* `omega_not_closed`: ω is not closed, since pairs are enumerated at limit ordinals only.
* `lev_lift`: the levels over all sets of ordinals whose part below κ is in U are the levels over the subsets of κ in U.
  `numb_level_own`: so for an ample δ the subsets of κ with a number below δ are those in L_δ[U].
* `lev_proper`: the levels over `clubs θ` are the levels over the club filter as a family of subsets of θ.
* `lev_low`: up to level θ + 1 these are the levels of L.
* `long`: from a normal measure on all subsets the hypotheses of `measure_sets` can be met with an ample E above θ.
* `omega_lt`: a measure in the sense of `IsMeasure` lives on κ > ω; `limits_unbounded`: the limits are unbounded in κ.

The names are in a namespace of their own: other modules use some of them for other statements.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Page
open Set Ordinal FirstOrder Cardinal
open Rel
open MainCoit (Stage clubs ClubIn)
open SubtleOmega (NormalMeasure)
set_option autoImplicit false
universe u

/-- ω is not closed. -/
theorem omega_not_closed : ¬ Closed (ω : Ordinal.{u}) := by
  rintro ⟨-, h⟩
  obtain ⟨p, hp, l, -⟩ := h 0 omega0_pos 0 omega0_pos
  obtain ⟨n0, d⟩ := (lim_iff p).mp l
  exact absurd (le_of_dvd n0 d) (not_le.mpr hp)

/-! ### The levels and the predicate -/

section Levels
variable {V V' X : Set ZFSet.{u}} {κ : Ordinal.{u}} {U : Set (Set Ordinal.{u})} {θ : Cardinal.{u}}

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
def lifted (κ : Ordinal.{u}) (U : Set (Set Ordinal.{u})) : Set (Set Ordinal.{u}) := {Y | Y ∩ Iio κ ∈ U}

/-- The subsets of κ in U. -/
def own (κ : Ordinal.{u}) (U : Set (Set Ordinal.{u})) : Set (Set Ordinal.{u}) := {Y | Y ⊆ Iio κ ∧ Y ∈ U}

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

theorem cls_proper {y : ZFSet.{u}} : y ∈ cls (own κ U) ↔ y ∈ cls (lifted κ U) ∧ ∀ w ∈ y, w ∈ κ.toZFSet := by
  constructor
  · rintro ⟨⟨s, c⟩, o⟩
    refine ⟨⟨?_, o⟩, fun w hw => ?_⟩
    · rw [lifted, mem_setOf_eq, inter_eq_left.mpr s]; exact c
    · obtain ⟨a, rfl⟩ := o w hw
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (s hw)
  · rintro ⟨⟨c, o⟩, s⟩
    have s' : {a : Ordinal.{u} | a.toZFSet ∈ y} ⊆ Iio κ := fun a ha => Ordinal.toZFSet_mem_toZFSet_iff.mp (s _ ha)
    refine ⟨⟨s', ?_⟩, o⟩
    rw [lifted, mem_setOf_eq, inter_eq_left.mpr s'] at c; exact c

theorem lifted_iff {y z : ZFSet.{u}} (e : ∀ w, w ∈ y ↔ w ∈ z ∧ w ∈ κ.toZFSet) :
    {a : Ordinal.{u} | a.toZFSet ∈ z} ∈ lifted κ U ↔ {a : Ordinal.{u} | a.toZFSet ∈ y} ∈ lifted κ U := by
  have : {a : Ordinal.{u} | a.toZFSet ∈ z} ∩ Iio κ = {a : Ordinal.{u} | a.toZFSet ∈ y} ∩ Iio κ := by
    ext a
    have k : a.toZFSet ∈ κ.toZFSet ↔ a < κ := Ordinal.toZFSet_mem_toZFSet_iff
    simp only [mem_inter_iff, mem_setOf_eq, mem_Iio, e, k]; tauto
  rw [lifted, mem_setOf_eq, mem_setOf_eq, this]

/-- **The levels over the lifted class are the levels over U itself**, as a class of subsets of κ. -/
theorem lev_lift (a : Ordinal.{u}) : Lev (cls (lifted κ U)) a = Lev (cls (own κ U)) a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have step : ∀ b < a, Def (cls (lifted κ U)) (Lev (cls (lifted κ U)) b) = Def (cls (own κ U)) (Lev (cls (own κ U)) b) := by
      intro b hb
      rw [← ih b hb]
      rcases le_or_gt b κ with l | l
      · refine def_congr fun y hy => ⟨fun m => cls_proper.mpr ⟨m, fun w hw => ?_⟩, fun m => (cls_proper.mp m).1⟩
        obtain ⟨o, rfl⟩ := m.2 w hw
        have := (ZFSet.rank_lt_of_mem hw).trans (rank_lt hy)
        rw [Ordinal.rank_toZFSet] at this
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (this.trans_le l)
      · set X := Lev (cls (lifted κ U)) b with hX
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
          · obtain ⟨y, hy, ey⟩ := lev_cut (V := cls (lifted κ U)) (a := c)
              (and' (sub.{u+1} φ (Fin.snoc (fun i => i.succ.castSucc) (Fin.last (n+1)))) (mem' (Fin.last (n+1)) 0) : F (n+1+1))
              (Fin.cons (⟨κ.toZFSet, (ord_mem c κ).mpr l'⟩ : Lev (cls (lifted κ U)) c) p : Fin (n+1) → Lev (cls (lifted κ U)) c)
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
          have ho (w : X) := tr_ordF (V := cls (own κ U)) t (Fin.last 2) (Fin.snoc (Fin.snoc (fun _ => T) z : Fin 2 → X) w : Fin 3 → X)
          have v0 : (Fin.snoc (fun _ => T) z : Fin 2 → X) 0 = T := rfl
          have v1 : (Fin.snoc (fun _ => T) z : Fin 2 → X) 1 = z := rfl
          simp only [In', Fin.snoc_last] at ho
          simp only [In', ψ, tr_and, tr_all, tr_imp, tr_ex, tr_iff, tr_mem, tr_big, Fin.snoc_last, Fin.snoc_castSucc, ho, v0, v1]
          constructor
          · intro h
            obtain ⟨y, hy, ey⟩ := part z.1 z.2 h.2
            refine ⟨fun w hw => ?_, ⟨y, hy⟩, cls_proper.mpr ⟨⟨(lifted_iff ey).mp h.1, fun w hw => h.2 w ((ey w).mp hw).1⟩, fun w hw => ((ey w).mp hw).2⟩, fun w => ey w⟩
            obtain ⟨o, e⟩ := h.2 w hw
            rw [← e]; exact ZFSet.isOrdinal_toZFSet o
          · rintro ⟨o, y, hy, ey⟩
            have ey' : ∀ w, w ∈ y.1 ↔ w ∈ z.1 ∧ w ∈ T.1 := fun w =>
              ⟨fun h => (ey ⟨w, t _ y.2 w h⟩).mp h, fun h => (ey ⟨w, t _ z.2 w h.1⟩).mpr h⟩
            refine ⟨(lifted_iff ey').mpr (cls_proper.mp hy).1.1, fun w hw => ?_⟩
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
    Numb c U X ↔ os (place c) (im c X) ∈ Lev (cls (own (place c) U)) (typeLT A) := by
  rw [numb_level hδ, ← lev_lift]; rfl

/-! ### The club filter -/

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

/-- **The levels over `clubs θ` are the levels over the club filter on θ in the usual sense**, a family of subsets of θ. -/
theorem lev_proper (a : Ordinal.{u}) : Lev (cls (clubs θ)) a = Lev (cls {X | X ⊆ Iio θ.ord ∧ X ∈ clubs θ}) a := by
  have e : lifted θ.ord (clubs θ) = clubs θ := by
    ext Y
    exact ⟨fun ⟨C, hC, s⟩ => ⟨C, hC, s.trans inter_subset_left⟩, fun ⟨C, hC, s⟩ => ⟨C, hC, subset_inter s hC.1⟩⟩
  have := lev_lift (κ := θ.ord) (U := clubs θ) a
  rwa [e] at this

end Levels

/-! ### Long iterates -/

/-- The iterate, along any well-order I, of the structure on Ω + E that obeys `pairRule` is at least as long as the ordinal E. -/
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

/-! ### Limits below κ -/

section Limits
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}

/-- The predecessor, for successors, and the identity on limits, has a number below δ. -/
theorem numF_pred (hδ : LimC (typeLT A)) : ∃ f : (Fin 1 → Iio c) → Iio c, NumF c U (fun s => (f s).1) ∧
    ∀ s, place (s 0).1 ≤ place (f s).1 + 1 ∧ ∀ y, place (s 0).1 ≤ y + 1 → place (f s).1 ≤ y := by
  obtain ⟨d, d', hd, hd', h, -, hdd, l⟩ := two_closed (c := c) (k := 0) hδ Fin.elim0 (fun i => i.elim0)
  obtain ⟨F, hF, k⟩ := exists_least (N := lift c U) (n := 1) hd (G := fun v y => ¬ y + 1 < (v 0).1)
    (Dt.not (Dt.lt (Fnc.succ hd (.proj (Fin.last 1) fun _ => rfl)) (.proj (0 : Fin 1).castSucc fun _ => rfl)))
  have key (s : Fin 1 → Iio c) : place (s 0).1 ≤ F (em h s) + 1 ∧ ∀ y, place (s 0).1 ≤ y + 1 → F (em h s) ≤ y := by
    have self : ¬ place (s 0).1 + 1 < ((em h s) 0).1 := not_lt.mpr (Order.le_succ _)
    have lt := (place_lt.mpr (s 0).2).trans h
    obtain ⟨h1, h2⟩ := (k (em h s)).1 ⟨_, lt, self⟩
    refine ⟨not_lt.mp h1, fun y hy => ?_⟩
    rcases lt_or_ge y d with l' | l'
    · exact h2 y l' (not_lt.mpr hy)
    · exact (hF.1 _).le.trans l'
  have b (s : Fin 1 → Iio c) : F (em h s) < place c :=
    ((key s).2 _ (Order.le_succ _)).trans_lt (place_lt.mpr (s 0).2)
  choose f hf using fun s => below (c := c) (b s)
  obtain ⟨b', h1, h2⟩ := fn_num (U := U) (f := fun s => (f s).1) hd h hd' hdd hF fun s => (hf s).symm
  exact ⟨f, ⟨b', h1.trans l, h2⟩, fun s => by rw [hf]; exact key s⟩

/-- **The limits are unbounded in κ.** -/
theorem limits_unbounded (hδ : LimC (typeLT A)) (m : IsMeasure c U) (a : Iio c) :
    ∃ x : Iio c, a < x ∧ Order.IsSuccLimit (place x.1) := by
  let M := inner hδ m
  have : M.D.NeBot := M.neBot
  obtain ⟨f, hf, k⟩ := numF_pred (c := c) (U := U) hδ
  have hf : f ∈ M.fn 1 := hf
  rcases M.decide (M.lt hf (M.coord 0)) Fin.elim0 with e | e
  · obtain ⟨g, -, hg⟩ := M.press hf
    have e1 := hg Fin.elim0 e
    obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem (Filter.inter_mem e1 (M.tail (g Fin.elim0)))
    obtain ⟨z, hz, hz'⟩ := Filter.nonempty_of_mem (Filter.inter_mem e1 (M.tail x))
    have hz : f (sn Fin.elim0 z) = g Fin.elim0 := hz
    have h1 := (k (sn Fin.elim0 z)).1
    rw [hz] at h1
    have h2 : place (g Fin.elim0).1 + 1 ≤ place x.1 := Order.add_one_le_of_lt (place_lt.mpr hx')
    have h3 : place z.1 ≤ place x.1 := h1.trans h2
    exact absurd (place_lt.mpr hz' : place x.1 < place z.1) (not_lt.mpr h3)
  · obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem (Filter.inter_mem e (M.tail a))
    have hx : ¬ f (sn Fin.elim0 x) < x := hx
    refine ⟨x, hx', ?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit (place x.1) with z | ⟨y, z⟩ | z
    · exact absurd (place_lt.mpr hx' : place a.1 < place x.1) (by rw [z]; exact not_lt_zero)
    · have := (k (sn Fin.elim0 x)).2 y z.symm.le
      exact absurd (place_lt.mp (this.trans_lt ((Order.lt_succ y).trans_eq z))) hx
    · exact z

/-- **κ > ω**, for a measure in the sense of `IsMeasure` and δ a closed limit of closed ordinals. -/
theorem omega_lt (hδ : LimC (typeLT A)) (m : IsMeasure c U) : ω < place c := by
  have : (inner hδ m).D.NeBot := (inner hδ m).neBot
  obtain ⟨a⟩ : Nonempty (Iio c) := (inner hδ m).D.nonempty_of_neBot
  obtain ⟨x, -, h⟩ := limits_unbounded hδ m a
  exact (omega0_le_of_isSuccLimit h).trans_lt (place_lt.mpr x.2)

end Limits

end LogicUnity.CrossRepo.MainCoitPart.Page
