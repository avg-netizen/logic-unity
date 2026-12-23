import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitLev

/-!
# Relations between ordinals as sets of tuples

`ztup w`: the tuple of sets w as a set; one entry is the entry itself, two entries are the ordered pair. `dt_dl`: a relation that is
definable over the level of T at a closed d is definable over the constructible levels above d.

`tuples`: P is a set of n-tuples of ordinals below e, and E is ample, e < E. The set of the numbers of the tuples is T b for some b < E
iff the set of the tuples is an element of level E.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder
open Rel (Lev cls os Dl)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Tuples -/

/-- The tuple as a set. -/
noncomputable def ztup : ∀ {n : ℕ}, (Fin n → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => ∅
  | 1, w => w 0
  | n+2, w => ZFSet.pair (ztup (n := n+1) (Fin.init w)) (w (Fin.last _))

theorem ztup_two (x y : ZFSet.{u}) : ztup ![x, y] = ZFSet.pair x y := rfl

theorem ztup_inj : ∀ {n : ℕ} {w w' : Fin n → ZFSet.{u}}, ztup w = ztup w' → w = w'
  | 0, w, w', _ => funext fun i => i.elim0
  | 1, w, w', h => funext fun i => by rw [Subsingleton.elim i 0]; exact h
  | n+2, w, w', h => by
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective h
    rw [← Fin.snoc_init_self w, ← Fin.snoc_init_self w', ztup_inj h1, h2]

/-- A tuple of ordinals as a set. -/
noncomputable def otup {n : ℕ} (s : Fin n → Ordinal.{u}) : ZFSet.{u} := ztup fun i => (s i).toZFSet

theorem otup_inj {n : ℕ} {s s' : Fin n → Ordinal.{u}} (h : otup s = otup s') : s = s' :=
  funext fun i => Ordinal.toZFSet_injective (congrFun (ztup_inj h) i)

section Level
variable {V : Set ZFSet.{u}} {a : Ordinal.{u}} (lim : Order.IsSuccLimit a)
include lim

theorem ztup_mem : ∀ {n : ℕ} {w : Fin n → ZFSet.{u}}, (∀ i, w i ∈ Lev V a) → ztup w ∈ Lev V a
  | 0, _, _ => by
    have := (Rel.ord_mem (V := V) a 0).mpr lim.bot_lt
    rwa [Ordinal.toZFSet_zero] at this
  | 1, _, h => h 0
  | n+2, w, h => by
    have h1 := ztup_mem (n := n+1) (w := Fin.init w) fun i => h i.castSucc
    have h2 := h (Fin.last _)
    rw [Rel.lev_limit lim] at h1 h2
    simp only [mem_iUnion, mem_Iio, exists_prop] at h1 h2
    obtain ⟨b, hb, h1⟩ := h1
    obtain ⟨c, hc, h2⟩ := h2
    exact Rel.lev_mono (lim.succ_lt (lim.succ_lt (max_lt hb hc))).le
      (Rel.lev_pair (Rel.lev_mono (le_max_left b c) h1) (Rel.lev_mono (le_max_right b c) h2))

theorem Dl.tup : ∀ {n k : ℕ} (j : Fin k) (ρ : Fin n → Fin k), Dl V (Lev V a) k fun v => (v j).1 = ztup fun i => (v (ρ i)).1
  | 0, k, j, ρ => by
    have := (Rel.ord_mem (V := V) a 0).mpr lim.bot_lt
    rw [Ordinal.toZFSet_zero] at this
    exact Dl.eqc this j
  | 1, k, j, ρ => Dl.eq j (ρ 0)
  | n+2, k, j, ρ => by
    have ih := Dl.tup (n := n+1) (k := k+1) (Fin.last k) fun i => (ρ i.castSucc).castSucc
    refine (Df.ex (Q := fun (v : Fin k → Lev V a) (u : Lev V a) => u.1 = ztup (fun i : Fin (n+1) => (v (ρ i.castSucc)).1) ∧
      (v j).1 = ZFSet.pair u.1 (v (ρ (Fin.last _))).1)
      (ih.and (Dl.pair (Rel.lev_transitive a) j.castSucc (Fin.last k) (ρ (Fin.last _)).castSucc))).congr fun v => ?_
    constructor
    · intro e
      exact ⟨⟨_, ztup_mem lim (n := n+1) (w := fun i => (v (ρ i.castSucc)).1) fun i => (v _).2⟩, rfl, e⟩
    · rintro ⟨u, e, k⟩
      rw [k, e]; rfl

end Level

/-! ### From the hierarchy T to the levels -/

variable {N : Set (Set Ordinal.{u})} {d a : Ordinal.{u}} {n : ℕ}

/-- **A relation that is definable over (d, <, T, N) is definable over the levels above**, for closed d. -/
theorem dt_dl (hd : Closed d) (ha : d + 2 ≤ a) {Q : (Fin n → Iio d) → Prop} (h : Dt N d n Q) :
    Dl (cls N) (Lev (cls N) a) n fun w => ∃ v : Fin n → Iio d, (∀ i, (w i).1 = (v i).1.toZFSet) ∧ Q v := by
  obtain ⟨m, χ, p, e⟩ := h
  have t := Rel.lev_transitive (V := cls N) a
  have da : d < a := (lt_add_of_pos_right _ two_pos).trans_le ha
  have G : Rel.graph pairRule N d ∈ Lev (cls N) a := by
    have := Rel.graph_mem pairRule N d
    rw [hd.omega_mul] at this
    exact Rel.lev_mono ha this
  have D : d.toZFSet ∈ Lev (cls N) a := (Rel.ord_mem _ _).mpr da
  let c : Fin (m+2) → Lev (cls N) a := Fin.append (fun i => ⟨(p i).1.toZFSet, (Rel.ord_mem _ _).mpr ((p i).2.trans da)⟩)
    ![⟨_, G⟩, ⟨_, D⟩]
  let ρ : Fin (m+n) → Fin (n+(m+2)) := Fin.addCases (fun i => Fin.natAdd n (Fin.castAdd 2 i)) fun j => Fin.castAdd (m+2) j
  obtain ⟨ψ, hψ⟩ := Rel.exists_translation.{u} pairRule (m+n) χ (n+(m+2)) ρ (Fin.natAdd n (Fin.natAdd m 0))
    (Fin.natAdd n (Fin.natAdd m 1))
  have key (w : Fin n → Lev (cls N) a) (v : Fin n → Iio d) (hv : ∀ i, (w i).1 = (v i).1.toZFSet) :
      Rel.In' (cls N) (Lev (cls N) a) ψ (Fin.append w c) ↔ Q v := by
    refine (hψ N t (Fin.append w c) d ?_ ?_ (Fin.append p v) ?_).trans (e v).symm
    · simp only [Fin.append_right, c]; rfl
    · simp only [Fin.append_right, c]; exact Rel.graph_right pairRule N d
    · intro i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [ρ, Fin.addCases_left, Fin.append_right, Fin.append_left, c]
      · simp only [ρ, Fin.addCases_right, Fin.append_right, Fin.append_left, hv]
  refine ((Df.allFin fun i => Dl.memc D i).and (Df.fixN (Dl.form ψ) c)).congr fun w => ?_
  constructor
  · rintro ⟨v, hv, q⟩
    exact ⟨fun i => by rw [hv]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (v i).2, (key w v hv).mpr q⟩
  · rintro ⟨h, q⟩
    choose v hv using fun i => Ordinal.mem_toZFSet_iff.mp (h i)
    exact ⟨fun i => ⟨v i, (hv i).1⟩, fun i => (hv i).2.symm, (key w _ fun i => (hv i).2.symm).mp q⟩

theorem Closed.limit (hd : Closed d) : Order.IsSuccLimit d :=
  ⟨fun m => absurd (m zero_le) (not_le.mpr hd.zero), isSuccPrelimit_iff_omega0_dvd.mpr ((lim_iff d).mp hd.1).2⟩

variable {E : Ordinal.{u}}

/-- **Sets of tuples.** P is a set of n-tuples of ordinals below e, and e < E, E ample. -/
theorem tuples (hE : Ample E) {e : Ordinal.{u}} (he : e < E) (P : Set (Fin n → Ordinal.{u})) (bd : ∀ s ∈ P, ∀ i, s i < e) :
    (∃ b < E, T N b = {o | ∃ s ∈ P, o = cod s}) ↔ ∃ y ∈ Lev (cls N) E, ∀ z, z ∈ y ↔ ∃ s ∈ P, z = otup s := by
  constructor
  · rintro ⟨b, hb, eb⟩
    obtain ⟨d, d1, d2, hd⟩ := hE.lt_closed (max_lt hb he)
    obtain ⟨a, a1, a2, ha⟩ := hE.lt_closed d2
    have two : d + 2 ≤ a := by exact_mod_cast (ha.nat a1 2).le
    have hbd : b < d := (le_max_left _ _).trans_lt d1
    have hQ := dt_dl hd two (Dt.mem (N := N) (Fnc.cod hd fun i : Fin n => .proj i fun _ => rfl) (.const hbd))
    have t := Rel.lev_transitive (V := cls N) a
    have h1 : Dl (cls N) (Lev (cls N) a) 1 fun z => ∃ w : Fin n → Lev (cls N) a, (z 0).1 = ztup (fun i => (w i).1) ∧
        ∃ v : Fin n → Iio d, (∀ i, (w i).1 = (v i).1.toZFSet) ∧ cod (fun i => (v i).1) ∈ T N b := by
      refine (Df.exN (n := 1) (k := n) ((Dl.tup ha.limit (Fin.castAdd n 0) (Fin.natAdd 1)).and
        (hQ.rename (Fin.natAdd 1)))).congr fun v => ?_
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
    obtain ⟨y, hy, k⟩ := Dl.cut (Q := fun z => ∃ w : Fin n → Lev (cls N) a, z = ztup (fun i => (w i).1) ∧
        ∃ v : Fin n → Iio d, (∀ i, (w i).1 = (v i).1.toZFSet) ∧ cod (fun i => (v i).1) ∈ T N b) h1
    refine ⟨y, Rel.lev_mono ((hE.closed (pos_of_gt hb)).limit.succ_lt a2).le hy, fun z => (k z).trans ?_⟩
    rw [eb]
    constructor
    · rintro ⟨-, w, rfl, v, hv, s, hs, e⟩
      refine ⟨s, hs, ?_⟩
      rw [← cod_inj e, otup]
      exact congrArg ztup (funext hv)
    · rintro ⟨s, hs, rfl⟩
      have l (i) : s i < d := ((bd s hs i).trans_le (le_max_right _ _)).trans d1
      have m (i) : (s i).toZFSet ∈ Lev (cls N) a := (Rel.ord_mem _ _).mpr ((l i).trans a1)
      exact ⟨ztup_mem ha.limit m, fun i => ⟨_, m i⟩, rfl, fun i => ⟨_, l i⟩, fun i => rfl, s, hs, rfl⟩
  · rintro ⟨y, hy, ey⟩
    have LE := (hE.closed (pos_of_gt he)).limit
    rw [Rel.lev_limit LE] at hy
    simp only [mem_iUnion, mem_Iio, exists_prop] at hy
    obtain ⟨c, hc, hy⟩ := hy
    obtain ⟨d, d1, d2, hd⟩ := hE.lt_closed (max_lt hc he)
    obtain ⟨a, a1, a2, ha⟩ := hE.lt_closed d2
    have two : d + 2 ≤ a := by exact_mod_cast (ha.nat a1 2).le
    have hy : y ∈ Lev (cls N) a := Rel.lev_mono (((le_max_left _ _).trans_lt d1).trans a1).le hy
    -- p is the number of the tuple
    have hQ := dt_dl hd two (Dt.eq (N := N) (.proj (0 : Fin (1+n)) fun _ => rfl)
      (Fnc.cod hd fun i : Fin n => .proj (Fin.natAdd 1 i) fun _ => rfl))
    have h1 : Dl (cls N) (Lev (cls N) a) 1 fun z => ∃ w : Fin n → Lev (cls N) a,
        (∃ v : Fin (1+n) → Iio d, (∀ i, (Fin.append z w i).1 = (v i).1.toZFSet) ∧
          (v 0).1 = cod fun i => (v (Fin.natAdd 1 i)).1) ∧
        ∃ u : Lev (cls N) a, u.1 = ztup (fun i => (w i).1) ∧ u.1 ∈ y := by
      refine (Df.exN (n := 1) (k := n) (hQ.and
        (Df.ex (Q := fun (v : Fin (1+n) → Lev (cls N) a) (u : Lev (cls N) a) =>
          u.1 = ztup (fun i => (v (Fin.natAdd 1 i)).1) ∧ u.1 ∈ y)
          ((Dl.tup ha.limit (Fin.last _) fun i => (Fin.natAdd 1 i).castSucc).and (Dl.memc hy _))))).congr fun v => ?_
      simp only [Fin.append_right]
    obtain ⟨x, hx, k⟩ := Dl.cut (Q := fun z => ∃ s ∈ P, z = (cod s).toZFSet) (h1.congr fun z => by
      constructor
      · rintro ⟨s, hs, e⟩
        have l (i) : s i < d := ((bd s hs i).trans_le (le_max_right _ _)).trans d1
        have m (i) : (s i).toZFSet ∈ Lev (cls N) a := (Rel.ord_mem _ _).mpr ((l i).trans a1)
        refine ⟨fun i => ⟨_, m i⟩, ⟨Fin.append (fun _ => ⟨cod s, cod_lt hd _ l⟩) fun i => ⟨s i, l i⟩, fun i => ?_, ?_⟩,
          ⟨_, ztup_mem ha.limit m⟩, rfl, (ey _).mpr ⟨s, hs, rfl⟩⟩
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · rw [Fin.append_left, Fin.append_left, Subsingleton.elim i 0]; exact e
          · rw [Fin.append_right, Fin.append_right]
        · have : (0 : Fin (1+n)) = Fin.castAdd n 0 := rfl
          rw [this, Fin.append_left]
          simp only [Fin.append_right]
      · rintro ⟨w, ⟨v, hv, e⟩, u, hu, m⟩
        obtain ⟨s, hs, e'⟩ := (ey _).mp m
        have hw (i) : (w i).1 = (v (Fin.natAdd 1 i)).1.toZFSet := by rw [← hv, Fin.append_right]
        have : (fun i => (v (Fin.natAdd 1 i)).1) = s := by
          refine otup_inj ?_
          rw [← e', hu, otup]
          exact congrArg ztup (funext fun i => (hw i).symm)
        refine ⟨s, hs, ?_⟩
        rw [← this, ← e, ← hv]
        have : (0 : Fin (1+n)) = Fin.castAdd n 0 := rfl
        rw [this, Fin.append_left])
    obtain ⟨b, hb, e⟩ := number hE (LE.succ_lt a2) hx
    refine ⟨b, hb, e.trans ?_⟩
    ext o
    rw [mem_setOf_eq, k]
    constructor
    · rintro ⟨-, s, hs, e⟩
      exact ⟨s, hs, Ordinal.toZFSet_injective e⟩
    · rintro ⟨s, hs, rfl⟩
      have l (i) : s i < d := ((bd s hs i).trans_le (le_max_right _ _)).trans d1
      exact ⟨(Rel.ord_mem _ _).mpr ((cod_lt hd _ l).trans a1), s, hs, rfl⟩

end LogicUnity.CrossRepo.MainCoitPart
