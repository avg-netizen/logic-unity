import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirTruth

/-!
# The function from names to sets, and choice in L_δ[V], without numbers

`nam_set`: D < B < δ, D and δ closed, B a limit: the function that sends each name below D to its set is an element of L_δ[N]. In `CoitLitGraph`
this needs an ample δ. `exists_names`: for δ a closed limit of closed ordinals each level below δ has such names.
`sfun_choice`: **choice**. R is a relation that is definable over the levels, the F_i are functions of L_δ[V] and b < δ. There is a function G in
L_δ[V] such that for every s: if some y in L_b[V] satisfies R(F(s), y), then G(s) does.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Graph
variable {N : Set (Set Ordinal.{u})} {D eo : Ordinal.{u}}

theorem nam_into (hc : Closed D) (he : eo < D) (hEo : Eo N D eo) {a : Ordinal.{u}} (ha : a < D) : nam N D eo a ∈ Lev (cls N) D := by
  have h : pi1 a + 1 < D := by simpa using hc.nat (pi1_bd ha) 1
  exact lev_mono h.le ((all_levels hc he hEo _ h).into ⟨a, ha, lt_add_of_pos_right _ one_pos⟩)

theorem nam_onto (hc : Closed D) (he : eo < D) (hEo : Eo N D eo) {b : Ordinal.{u}} (hb : b ≤ D) {y : ZFSet.{u}} :
    y ∈ Lev (cls N) b ↔ ∃ a < D, pi1 a < b ∧ nam N D eo a = y := by
  have L := all_levels hc he hEo
  constructor
  · intro hy
    obtain ⟨m, hm, h⟩ := mem_lev.mp hy
    obtain ⟨a, h1, h2, h3⟩ := ((L m (hm.trans_le hb)).def_iff hc _).mp h
    exact ⟨a, h1, h2 ▸ hm, h3⟩
  · rintro ⟨a, ha, h, rfl⟩
    exact mem_lev.mpr ⟨_, h, ((L _ (h.trans_le hb)).def_iff hc _).mpr ⟨a, ha, rfl, rfl⟩⟩

/-- The relation of the recursion, with the set of truth as a parameter. -/
theorem dl_jn' (hc : Closed D) (hS : ∀ a ∈ {a : Ordinal.{u} | D + 2 ≤ a}, D + 2 ≤ a) {A : ZFSet.{u}}
    (kA : ∀ x, x ∈ A ↔ ∃ z < D, ∃ w ∈ Val D (step N D eo) z, x = (pr z w).toZFSet) {b : Ordinal.{u}} (hb : D + 2 ≤ b) (hA : A ∈ Lev (cls N) b) :
    Dl (cls N) (Lev (cls N) b) 2 fun v => JN N D eo (v 0).1 (v 1).1 := by
  have h : Os N D {a | D + 2 ≤ a} 2 fun v A => pi1 (v 1).1 < pi1 (v 0).1 ∧
      (pr (pr (pi1 (v 0).1) (pi1 (pi2 (v 0).1))) (pr (pi2 (pi2 (v 0).1)) (v 1).1)).toZFSet ∈ A := by ofn hc hS
  refine ((h b hb).fix ⟨A, hA⟩).congr fun v => ?_
  have key (a c : Ordinal.{u}) (ha : a < D) (_ : c < D) : (pr (pr (pi1 a) (pi1 (pi2 a))) (pr (pi2 (pi2 a)) c)).toZFSet ∈ A ↔ In1 (Tru N D eo) a c := by
    rw [kA]
    constructor
    · rintro ⟨z, _, w, hw, e⟩
      obtain ⟨rfl, rfl⟩ := pr_inj (Ordinal.toZFSet_injective e); exact hw
    · intro h; exact ⟨_, hc.pr (pi1_bd ha) (pi1_bd (pi2_bd ha)), _, h, rfl⟩
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨a, c, e1, e2, ha, hc', l, k⟩
    exact ⟨![⟨a, ha⟩, ⟨c, hc'⟩], Fin.forall_fin_two.mpr ⟨e1, e2⟩, l, (key a c ha hc').mpr k⟩
  · rintro ⟨w, hw, l, k⟩
    exact ⟨_, _, hw 0, hw 1, (w 0).2, (w 1).2, l, (key _ _ (w 0).2 (w 1).2).mp k⟩

/-- **The function from names to sets is an element of L_δ[N]**, for each closed δ with a limit between D and δ. -/
theorem nam_set (hc : Closed D) (he : eo < D) (hEo : Eo N D eo) {B δ : Ordinal.{u}} (hB : B ∈ LS D) (hBδ : B < δ) (hδ : Closed δ) :
    ∃ g ∈ Lev (cls N) δ, ∀ z, z ∈ g ↔ ∃ a < D, z = ZFSet.pair a.toZFSet (nam N D eo a) := by
  have hS : ∀ a ∈ {a : Ordinal.{u} | D + 2 ≤ a}, D + 2 ≤ a := fun _ h => h
  have LE := hδ.limit
  have Dδ := hB.2.trans hBδ
  obtain ⟨A, hA, kA⟩ := truth_set (N := N) hc he hB
  let B' := lv B (D * D + 1)
  have B1 : lv B (D*D) < B' := lv_lt (lt_add_of_pos_right _ one_pos)
  have B2 : B' < δ := lv_hi hδ hBδ (by exact_mod_cast hδ.nat (hδ.mul Dδ Dδ) 1)
  have B3 : B' ∈ LS D := ⟨lv_limit hB.1 _, hB.2.trans_le (lv_le _ _)⟩
  have hA' : A ∈ Lev (cls N) B' := lev_mono (Order.succ_le_of_lt B1) hA
  have main : ∀ b, b ≤ D → ∃ g ∈ Lev (cls N) (Order.succ (lv B' b)), ∀ z, z ∈ g ↔
      ∃ a < D, pi1 a < b ∧ z = ZFSet.pair a.toZFSet (nam N D eo a) := by
    intro b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro hb
      have lim : Order.IsSuccLimit (lv B' b) := lv_limit B3.1 b
      have lS : lv B' b ∈ LS D := ⟨lim, B3.2.trans_le (lv_le _ _)⟩
      have Ds := lS.2
      have t := lev_transitive (V := cls N) (lv B' b)
      have hJ := dl_jn' (eo := eo) hc hS kA (LS.two lS) (lev_mono (lv_le _ _) hA')
      have into (a) (ha : a < D) : nam N D eo a ∈ Lev (cls N) (lv B' b) := lev_mono Ds.le (nam_into hc he hEo ha)
      have o {c : Ordinal.{u}} (hc : c < D) : c.toZFSet ∈ Lev (cls N) (lv B' b) := (ord_mem _ _).mpr (hc.trans Ds)
      have hB : Dl (cls N) (Lev (cls N) (lv B' b)) 1 fun v => ∃ a, (v 0).1 = a.toZFSet ∧ a < D ∧ pi1 a < b := by
        have : Dt N D 1 fun v => pi1 (v 0).1 < b := by
          rcases hb.lt_or_eq with l | rfl
          · dfn hc
          · exact (Dt.const True).congr fun v => iff_true_intro (pi1_bd (v 0).2)
        refine (dt_dl hc (LS.two lS) this).congr fun v => ?_
        constructor
        · rintro ⟨a, e, h1, h2⟩
          exact ⟨fun _ => ⟨a, h1⟩, fun i => by rw [Subsingleton.elim i 0]; exact e, h2⟩
        · rintro ⟨a, e, h2⟩
          exact ⟨_, e 0, (a 0).2, h2⟩
      have Q : Dl (cls N) (Lev (cls N) (lv B' b)) 1 fun v => ∃ a x f : Lev (cls N) (lv B' b), (v 0).1 = ZFSet.pair a.1 x.1 ∧
          (∃ a', a.1 = a'.toZFSet ∧ a' < D ∧ pi1 a' < b) ∧ Att (JN N D eo) (Lev (cls N) (lv B' b)) f.1 ∧
            Loc (JN N D eo) (Lev (cls N) (lv B' b)) f.1 a.1 x.1 := by
        have := Df.exN (n := 1) (k := 3) (R := fun v : Fin 4 → Lev (cls N) (lv B' b) => (v 0).1 = ZFSet.pair (v 1).1 (v 2).1 ∧
          (∃ a', (v 1).1 = a'.toZFSet ∧ a' < D ∧ pi1 a' < b) ∧ Att (JN N D eo) (Lev (cls N) (lv B' b)) (v 3).1 ∧
            Loc (JN N D eo) (Lev (cls N) (lv B' b)) (v 3).1 (v 1).1 (v 2).1)
          ((Dl.pair t 0 1 2).and ((hB.rename fun _ => 1).and ((dl_att t hJ 3).and (dl_loc t hJ 3 1 2))))
        refine this.congr fun v => ⟨fun ⟨a, x, f, k⟩ => ⟨![a, x, f], k⟩, fun ⟨y, k⟩ => ⟨y 0, y 1, y 2, k⟩⟩
      obtain ⟨g, hg, k⟩ := Dl.cut (Q := fun z => ∃ a x f : Lev (cls N) (lv B' b), z = ZFSet.pair a.1 x.1 ∧
          (∃ a', a.1 = a'.toZFSet ∧ a' < D ∧ pi1 a' < b) ∧ Att (JN N D eo) (Lev (cls N) (lv B' b)) f.1 ∧
            Loc (JN N D eo) (Lev (cls N) (lv B' b)) f.1 a.1 x.1) Q
      refine ⟨g, hg, fun z => (k z).trans ?_⟩
      constructor
      · rintro ⟨-, ⟨_, _⟩, ⟨x, hx⟩, ⟨f, hf⟩, rfl, ⟨a, rfl, h1, h2⟩, h3, h4⟩
        exact ⟨a, h1, h2, congrArg (ZFSet.pair a.toZFSet) (att_unique Ds.le h3 a x h1 hx h4)⟩
      · rintro ⟨a, h1, h2, rfl⟩
        obtain ⟨f, hf, kf⟩ := ih _ h2 (h2.le.trans hb)
        have hf := lev_mono (Order.succ_le_of_lt (lv_lt h2)) hf
        refine ⟨pair_lim lim (o h1) (into a h1), ⟨_, o h1⟩, ⟨_, into a h1⟩, ⟨f, hf⟩, rfl, ⟨a, rfl, h1, h2⟩, ?_,
          att_graph Ds.le into kf a h1 le_rfl⟩
        rintro ⟨a1, _⟩ ⟨x1, _⟩ p
        obtain ⟨a2, h5, h6, e⟩ := (kf _).mp p
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e
        exact att_graph Ds.le into kf a2 h5 h6.le
  obtain ⟨g, hg, k⟩ := main D le_rfl
  refine ⟨g, lev_mono (LE.succ_lt (lv_hi hδ B2 Dδ)).le hg, fun z => (k z).trans ?_⟩
  exact ⟨fun ⟨a, h1, _, e⟩ => ⟨a, h1, e⟩, fun ⟨a, h1, e⟩ => ⟨a, h1, pi1_bd h1, e⟩⟩

end Graph

/-! ### Names for the levels over V -/

/-- n enumerates L_D[V]: the names with first entry below b give L_b[V], and the graph G of n is an element of L_δ[V]. -/
structure Nms (V : Set ZFSet.{u}) (δ D : Ordinal.{u}) (nn : Ordinal.{u} → ZFSet.{u}) (G : ZFSet.{u}) : Prop where
  closed : Closed D
  lt : D < δ
  mem : G ∈ Lev V δ
  graph : ∀ z, z ∈ G ↔ ∃ a < D, z = ZFSet.pair a.toZFSet (nn a)
  onto : ∀ b ≤ D, ∀ y, y ∈ Lev V b ↔ ∃ a < D, pi1 a < b ∧ nn a = y

theorem names_at {V : Set ZFSet.{u}} {κ δ D B eo : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hδ : Closed δ) (hc : Closed D) (hB : B ∈ LS D) (hBδ : B < δ)
    (he : eo < D) (hEo : Eo (low κ V) D eo) : ∃ G, Nms V δ D (nam (low κ V) D eo) G := by
  obtain ⟨G, h1, h2⟩ := nam_set hc he hEo hB hBδ hδ
  refine ⟨G, hc, hB.2.trans hBδ, by rwa [lev_low hV] at h1, h2, fun b hb y => ?_⟩
  rw [← lev_low hV]; exact nam_onto hc he hEo hb

/-- **Names for each level below δ**, δ a closed limit of closed ordinals. -/
theorem exists_names {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hδ : LimC δ) {a : Ordinal.{u}} (ha : a < δ) :
    ∃ D eo G, a < D ∧ eo < D ∧ Eo (low κ V) D eo ∧ Nms V δ D (nam (low κ V) D eo) G := by
  obtain ⟨D, h1, h2, hc⟩ := hδ.2 a ha
  obtain ⟨B, h3, h4, hB⟩ := hδ.2 D h2
  obtain ⟨eo, he, hEo⟩ := exists_eo (N := low κ V) hc
  obtain ⟨G, hG⟩ := names_at hV hδ.1 hc ⟨hB.limit, h3⟩ h4 he hEo
  exact ⟨D, eo, G, h1, he, hEo, hG⟩

section Choice
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n k : ℕ}

theorem Nms.pair_iff {δ D : Ordinal.{u}} {nn : Ordinal.{u} → ZFSet.{u}} {G : ZFSet.{u}} (g : Nms V δ D nn G) {a y : ZFSet.{u}} :
    ZFSet.pair a y ∈ G ↔ ∃ o < D, a = o.toZFSet ∧ y = nn o := by
  rw [g.graph]; exact exists_congr fun o => and_congr_right fun _ => ZFSet.pair_inj

/-- **Choice from an enumeration.** The least name is taken. -/
theorem sfun_least (hL : Lims (typeLT A)) {D : Ordinal.{u}} {nn : Ordinal.{u} → ZFSet.{u}} {G : ZFSet.{u}} (g : Nms V (typeLT A) D nn G)
    {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {R : (Fin (k+1) → ZFSet.{u}) → Prop}
    (hR : ∀ b, Dl V (Lev V b) (k+1) fun v => R fun i => (v i).1) :
    ∃ e : (Fin n → Iio c) → Ordinal.{u}, SFun V (fun s => (e s).toZFSet) ∧ ∀ s, (∃ o < D, R (Fin.snoc (fun i => F i s) (nn o))) →
      e s < D ∧ R (Fin.snoc (fun i => F i s) (nn (e s))) := by
  classical
  let P (s : Fin n → Iio c) (o : Ordinal.{u}) : Prop := o < D ∧ R (Fin.snoc (fun i => F i s) (nn o))
  let e (s : Fin n → Iio c) : Ordinal.{u} := if h : ∃ o, P s o then WellFounded.min wellFounded_lt {o | P s o} h else 0
  have e1 {s} (h : ∃ o, P s o) : P s (e s) := by
    change P s (if h : ∃ o, P s o then _ else _)
    rw [dif_pos h]; exact WellFounded.min_mem wellFounded_lt {o | P s o} h
  have e2 {s o} (h : P s o) : e s ≤ o := by
    change (if h : ∃ o, P s o then _ else _) ≤ o
    rw [dif_pos ⟨o, h⟩]; exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt {o | P s o} h)
  have e3 {s} (h : ¬ ∃ o, P s o) : e s = 0 := dif_neg h
  have eD (s) : e s < D := by
    by_cases h : ∃ o, P s o
    · exact (e1 h).1
    · rw [e3 h]; exact g.closed.zero
  refine ⟨e, ?_, fun s h => e1 h⟩
  obtain ⟨a, ha, hG⟩ := lev_lt (hL.limit (pos_type c)) g.mem
  -- "e is the first name y with R(F, nn(e))"
  let Q (b : Ordinal.{u}) (v : Fin (k+1+1) → ZFSet.{u}) : Prop :=
    (∃ y : Lev V b, ZFSet.pair (v (Fin.last _)) y.1 ∈ v (Fin.last k).castSucc ∧ R (Fin.snoc (fun i => v i.castSucc.castSucc) y.1) ∧
      ∀ o y' : Lev V b, o.1 ∈ v (Fin.last _) → ZFSet.pair o.1 y'.1 ∈ v (Fin.last k).castSucc → ¬ R (Fin.snoc (fun i => v i.castSucc.castSucc) y'.1)) ∨
    (∀ o y' : Lev V b, ZFSet.pair o.1 y'.1 ∈ v (Fin.last k).castSucc → ¬ R (Fin.snoc (fun i => v i.castSucc.castSucc) y'.1)) ∧ v (Fin.last _) = (0 : Ordinal.{u}).toZFSet
  have hF' : ∀ i : Fin (k+1), SFun V ((Fin.snoc F fun _ => G : Fin (k+1) → (Fin n → Iio c) → ZFSet.{u}) i) := by
    refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last]; exact sfun_cst hL g.mem
    · rw [Fin.snoc_castSucc]; exact hF i
  refine sfun_of hL hF' (a := max a D) (max_lt ha g.lt) (fun s => lev_mono (le_max_right _ _) ((ord_mem _ _).mpr (eD s))) (Q := Q) (fun b hb lim => ?_) fun b hb lim s y hy => ?_
  · have t := lev_transitive (V := V) b
    have R1 {m : ℕ} (ρ : Fin k → Fin m) (j : Fin m) : Dl V (Lev V b) m fun v => R (Fin.snoc (fun i => (v (ρ i)).1) (v j).1) := by
      refine ((hR b).rename (Fin.snoc ρ j : Fin (k+1) → Fin m)).congr fun v => iff_of_eq (congrArg R (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last, Function.comp_apply]
      · simp only [Fin.snoc_castSucc, Function.comp_apply]
    refine Df.or ?_ (Df.and ?_ (Dl.eqc ((ord_mem _ _).mpr lim.bot_lt) _))
    · refine Df.ex (Q := fun (v : Fin (k+1+1) → Lev V b) (y : Lev V b) => ZFSet.pair (v (Fin.last _)).1 y.1 ∈ (v (Fin.last k).castSucc).1 ∧
        R (Fin.snoc (fun i => (v i.castSucc.castSucc).1) y.1) ∧ ∀ o y' : Lev V b, o.1 ∈ (v (Fin.last _)).1 → ZFSet.pair o.1 y'.1 ∈ (v (Fin.last k).castSucc).1 →
          ¬ R (Fin.snoc (fun i => (v i.castSucc.castSucc).1) y'.1)) ((Dl.at t _ _ _).and ((R1 _ _).and ?_))
      refine Df.all (Q := fun (v : Fin (k+1+1+1) → Lev V b) (o : Lev V b) => ∀ y' : Lev V b, o.1 ∈ (v (Fin.last (k+1)).castSucc).1 →
        ZFSet.pair o.1 y'.1 ∈ (v (Fin.last k).castSucc.castSucc).1 → ¬ R (Fin.snoc (fun i => (v i.castSucc.castSucc.castSucc).1) y'.1)) ?_
      refine Df.all (Q := fun (v : Fin (k+1+1+1+1) → Lev V b) (y' : Lev V b) => (v (Fin.last _)).1 ∈ (v (Fin.last (k+1)).castSucc.castSucc).1 →
        ZFSet.pair (v (Fin.last _)).1 y'.1 ∈ (v (Fin.last k).castSucc.castSucc.castSucc).1 → ¬ R (Fin.snoc (fun i => (v i.castSucc.castSucc.castSucc.castSucc).1) y'.1)) ?_
      exact (Dl.mem (Fin.last _).castSucc (Fin.last (k+1)).castSucc.castSucc.castSucc).imp
        ((Dl.at t (Fin.last k).castSucc.castSucc.castSucc.castSucc (Fin.last _).castSucc (Fin.last _)).imp (Df.not (R1 (fun i => i.castSucc.castSucc.castSucc.castSucc.castSucc) (Fin.last _))))
    · refine Df.all (Q := fun (v : Fin (k+1+1) → Lev V b) (o : Lev V b) => ∀ y' : Lev V b,
        ZFSet.pair o.1 y'.1 ∈ (v (Fin.last k).castSucc).1 → ¬ R (Fin.snoc (fun i => (v i.castSucc.castSucc).1) y'.1)) ?_
      refine Df.all (Q := fun (v : Fin (k+1+1+1) → Lev V b) (y' : Lev V b) =>
        ZFSet.pair (v (Fin.last _)).1 y'.1 ∈ (v (Fin.last k).castSucc.castSucc).1 → ¬ R (Fin.snoc (fun i => (v i.castSucc.castSucc.castSucc).1) y'.1)) ?_
      exact (Dl.at t (Fin.last k).castSucc.castSucc.castSucc (Fin.last _).castSucc (Fin.last _)).imp (Df.not (R1 (fun i => i.castSucc.castSucc.castSucc.castSucc) (Fin.last _)))
  · have mG : G ∈ Lev V b := lev_mono ((le_max_left _ _).trans hb.le) hG
    have Db : D < b := (le_max_right _ _).trans_lt hb
    have t := lev_transitive (V := V) b
    have oD {o} (ho : o < D) : o.toZFSet ∈ Lev V b := (ord_mem _ _).mpr (ho.trans Db)
    have nD {o} (ho : o < D) : nn o ∈ Lev V b := right_mem t (t _ mG _ (g.pair_iff.mpr ⟨o, ho, rfl, rfl⟩))
    simp only [Q, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · rintro (⟨y1, h1, h2, h3⟩ | ⟨h1, h2⟩)
      · obtain ⟨o, ho, rfl, e⟩ := g.pair_iff.mp h1
        rw [e] at h2
        have p : P s o := ⟨ho, h2⟩
        have q := e1 ⟨o, p⟩
        refine congrArg _ (le_antisymm (not_lt.mp fun l => ?_) (e2 p))
        exact h3 ⟨_, oD q.1⟩ ⟨_, nD q.1⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) (g.pair_iff.mpr ⟨_, q.1, rfl, rfl⟩) q.2
      · rw [h2, e3]
        rintro ⟨o, ho, h⟩
        exact h1 ⟨_, oD ho⟩ ⟨_, nD ho⟩ (g.pair_iff.mpr ⟨o, ho, rfl, rfl⟩) h
    · rintro rfl
      by_cases h : ∃ o, P s o
      · have q := e1 h
        refine .inl ⟨⟨_, nD q.1⟩, g.pair_iff.mpr ⟨_, q.1, rfl, rfl⟩, q.2, fun o y' ho p r => ?_⟩
        obtain ⟨o', ho', eo, ey⟩ := g.pair_iff.mp p
        rw [eo] at ho; rw [ey] at r
        exact absurd (e2 (show P s o' from ⟨ho', r⟩)) (not_le.mpr (Ordinal.toZFSet_mem_toZFSet_iff.mp ho))
      · refine .inr ⟨fun o y' p r => ?_, by rw [e3 h]⟩
        obtain ⟨o', ho', eo, ey⟩ := g.pair_iff.mp p
        rw [ey] at r; exact h ⟨o', ho', r⟩

/-- The set with the name e(s). -/
theorem sfun_nn (hL : Lims (typeLT A)) {D : Ordinal.{u}} {nn : Ordinal.{u} → ZFSet.{u}} {G : ZFSet.{u}} (g : Nms V (typeLT A) D nn G)
    {e : (Fin n → Iio c) → Ordinal.{u}} (he : SFun V fun s => (e s).toZFSet) (hD : ∀ s, e s < D) : SFun V fun s => nn (e s) := by
  obtain ⟨a, ha, hG⟩ := lev_lt (hL.limit (pos_type c)) g.mem
  have ia {o} (ho : o < D) : nn o ∈ Lev V a := right_mem (lev_transitive a) (lev_transitive a _ hG _ (g.pair_iff.mpr ⟨o, ho, rfl, rfl⟩))
  refine sfun_of hL (F := ![fun s => (e s).toZFSet, fun _ => G]) (Fin.forall_fin_two.mpr ⟨he, sfun_cst hL g.mem⟩) ha (fun s => ia (hD s))
    (Q := fun _ v => ZFSet.pair (v 0) (v 2) ∈ v 1) (fun b _ _ => Dl.at (lev_transitive b) 1 0 2) fun b _ _ s y _ => ?_
  change ZFSet.pair (e s).toZFSet y ∈ G ↔ _
  rw [g.pair_iff]
  exact ⟨fun ⟨o, _, h1, h2⟩ => by rw [Ordinal.toZFSet_injective h1]; exact h2, fun h => ⟨_, hD s, rfl, h⟩⟩

/-- **Choice in L_δ[V]**, for a closed limit δ of closed ordinals. -/
theorem sfun_choice (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (hE : LimC (typeLT A)) {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i))
    {R : (Fin (k+1) → ZFSet.{u}) → Prop} (hR : ∀ b, Dl V (Lev V b) (k+1) fun v => R fun i => (v i).1) {b : Ordinal.{u}} (hb : b < typeLT A) :
    ∃ G : (Fin n → Iio c) → ZFSet.{u}, SFun V G ∧ ∀ s, (∃ y ∈ Lev V b, R (Fin.snoc (fun i => F i s) y)) → R (Fin.snoc (fun i => F i s) (G s)) := by
  classical
  obtain ⟨D, eo, N, h1, -, -, g⟩ := exists_names hV hE hb
  obtain ⟨e, he, ke⟩ := sfun_least hE.lims g hF hR
  -- outside of D the value 0 is taken
  let P (s : Fin n → Iio c) : Prop := ∃ o < D, R (Fin.snoc (fun i => F i s) (nam (low (place c) V) D eo o))
  have eD : ∃ e₁ : (Fin n → Iio c) → Ordinal.{u}, SFun V (fun s => (e₁ s).toZFSet) ∧ (∀ s, e₁ s < D) ∧ ∀ s, P s → e₁ s = e s := by
    refine ⟨fun s => if e s < D then e s else 0, ?_, fun s => ?_, fun s h => if_pos (ke s h).1⟩
    · have h0 (s) : (if e s < D then e s else 0) < D := by split_ifs with h; exacts [h, g.closed.zero]
      refine sfun_of hE.lims (F := fun (_ : Fin 1) s => (e s).toZFSet) (fun _ => he) (a := D + 1) (by simpa using hE.1.nat g.lt 1)
        (fun s => (ord_mem _ _).mpr ((h0 s).trans (lt_add_of_pos_right _ one_pos)))
        (Q := fun _ v => v 0 ∈ D.toZFSet ∧ v 1 = v 0 ∨ ¬ v 0 ∈ D.toZFSet ∧ v 1 = (0 : Ordinal.{u}).toZFSet) (fun b hb lim => ?_) fun b hb lim s y _ => ?_
      · have m : D.toZFSet ∈ Lev V b := (ord_mem _ _).mpr ((lt_add_of_pos_right _ one_pos).trans hb)
        exact ((Dl.memc m 0).and (Dl.eq 1 0)).or ((Dl.memc m 0).not.and (Dl.eqc ((ord_mem _ _).mpr lim.bot_lt) 1))
      · change (e s).toZFSet ∈ D.toZFSet ∧ y = (e s).toZFSet ∨ ¬ (e s).toZFSet ∈ D.toZFSet ∧ y = _ ↔ _
        rw [Ordinal.toZFSet_mem_toZFSet_iff]
        by_cases h : e s < D <;> simp [h]
    · dsimp only; split_ifs with h; exacts [h, g.closed.zero]
  obtain ⟨e₁, h2, h3, h4⟩ := eD
  refine ⟨_, sfun_nn hE.lims g h2 h3, fun s ⟨y, hy, r⟩ => ?_⟩
  have p : P s := by
    obtain ⟨o, ho, -, rfl⟩ := (g.onto D le_rfl y).mp (lev_mono h1.le hy)
    exact ⟨o, ho, r⟩
  change R (Fin.snoc _ (nam _ D eo (e₁ s)))
  rw [h4 s p]; exact (ke s p).2

end Choice
end LogicUnity.CrossRepo.MainCoitPart
