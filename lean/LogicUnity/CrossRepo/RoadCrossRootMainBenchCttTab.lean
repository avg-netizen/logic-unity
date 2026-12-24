import LogicUnity.CrossRepo.RoadCrossRootMainBenchCttDef

/-!
# The two conditions on the levels of movers

* `mmp_not_own`, `mmp_not_news`: **the maps of `mmp` carry nothing of their own over `mrp`**, in no world.
* `mrp_named`: along α the points of least copies of `mrp` are exactly the points below ω^ω. `mmp_named`: the same for `mmp`. So a level on these worlds that lies over `mrp` has new names iff it names a point from ω^ω on
  (`news_mrp`).
* `mrp_news`: over order alone `mrp` has new names along every α > ω. `mmp_news_ord`: so has `mmp`. So the answer depends on what is taken as the part without maps.
* `oneMover_own`, `allMovers_own`, `closedMovers_own`; `…_news`; `not_news_om`: over order alone condition 1 holds for the levels of movers along every infinite α, condition 2 along every α > ω and not along ω.
* `tups_news`, `trail_news`: constants and the trail meet condition 2 on long orders. The conditions do not replace `Types`, `Few` or a closure.
-/

namespace LogicUnity.CrossRepo.MainBenchCtt
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos)
open LogicUnity.CrossRepo.MainMeasBoth (Closed closedMovers Gaps pl plc pl_dl plc_succ cast_strict sm_app sm_val)
open LogicUnity.CrossRepo.MainBench (Level Inf movers oneMover allMovers single)
open LogicUnity.CrossRepo.MainBenchMrp

set_option autoImplicit false

universe u a b

/-! ### `mrp` and `mmp` -/

/-- `mmp` without its maps is `mrp`. -/
noncomputable def mmpPart : Part mrp.{u} mmp.{u} := ⟨id, fun _ => OrderIso.refl _⟩

theorem mmp_forced (α : mmp.{u}.World) (P : mmp.{u}.Pat) (c : Fin (mmp.size P) → mmp.Pt α) (hc : mmp.Copy P α c) : ForcedAll mmpPart α P c :=
  ⟨bare P, c, id, (mmp_expand P α c).mp hc, rfl, fun β e he => (mmp_expand P β e).mpr he⟩

/-- **The maps of `mmp` carry no information of their own**, along any α. -/
theorem mmp_not_own (α : mmp.{u}.World) : ¬ Own mmpPart α := fun ⟨P, c, hc, n⟩ => n (mmp_forced α P c hc).forced

theorem mmp_not_news (α : mmp.{u}.World) : ¬ News mmpPart α := fun h => mmp_not_own α (h.own (mrp_passes.2.1 _))

/-- Each point below ω^ω is a point of the least copy of a pattern: 0, 1, ω, …, ω^k and then the sum itself. -/
theorem mrp_named (α : Ordinal.{u}) (x : Iio α) : x ∈ Named mrp.{u} α ↔ (x : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := by
  constructor
  · rintro ⟨D, c, hc, i, rfl⟩
    rw [least_val hc]; exact pl_dl _ _
  · intro h
    obtain ⟨l, hl⟩ := MainMeasCalc.exists_val (x : Ordinal.{u}) h
    rw [← sm_val] at hl
    let e := MainMeasBoth.blk l
    have he : sm Nat.cast e = (x : Ordinal.{u}) := (MainMeasBoth.sm_blk cast_strict l).trans hl
    have st : MainMeasBoth.Stair e := MainMeasBoth.stair_flat _ (fun a => MainMeasBoth.stair_range (a+1)) l
    have top : pl.{u} e e.length = x := by rw [pl, plc, List.take_length, he]
    have b (i : Fin (e.length + 1)) : pl.{u} e i < α :=
      lt_of_le_of_lt ((MainMeasBoth.plc_mono Nat.cast e (Nat.lt_succ_iff.mp i.2)).trans_eq top) x.2
    let y : Fin (e.length + 1) → Iio α := fun i => ⟨pl e i, b i⟩
    have H : Steps y fun s => (e.getD s 0 : Ordinal.{u}) := fun i hi => plc_succ _ e (by omega)
    have cy : Cl (Set.range y) := (cl_tuple H.mono).mpr fun i hi => tight_iff.mpr ⟨_, H i hi⟩
    obtain ⟨G, C⟩ := diag_copy H.mono cy
    have R : Rank (diag y) e := by
      refine ⟨by change e.length = e.length + 1 - 1; omega, fun s hs t ht => ?_, fun t ht => ?_⟩
      · have hs : s < e.length := by change s < e.length + 1 - 1 at hs; omega
        have ht : t < e.length := by change t < e.length + 1 - 1 at ht; omega
        exact (((mem_diag y (by omega) (by omega) (by omega) (by omega)).1.trans (step_iff H.ext0 (by omega) (by omega))).trans Nat.cast_le).symm
      · have ht : t < e.length := by change t < e.length + 1 - 1 at ht; omega
        rcases st t ht with h | ⟨p, h⟩
        · exact .inl h
        · exact .inr ⟨t-1, by change t - 1 < e.length + 1 - 1; omega, h⟩
    refine ⟨⟨diag y, G⟩, y, ⟨C, fun d hd i => ?_⟩, ⟨e.length, Nat.lt_succ_self _⟩, Subtype.ext top⟩
    obtain ⟨_, _, h3⟩ := copy_least G R hd
    exact h3 i

theorem mmp_named (α : Ordinal.{u}) (x : Iio α) : x ∈ Named mmp.{u} α ↔ (x : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (mrp_named α x).mp (named_of_not_own (u := mmpPart) (mrp_passes.2.1 _) (mmp_not_own α) x h)
  · obtain ⟨D, c, hc, i, e⟩ := (mrp_named α x).mpr h
    exact ⟨plain D, c, mmp_least (plain D) α c hc, i, e⟩

/-- **A level over `mrp` has new names iff it names a point from ω^ω on.** -/
theorem news_mrp {L : Level.{u+1, u+1}} (p : Part mrp.{u} L) (v : L.World) :
    News p v ↔ ∃ x ∈ Named L v, ω ^ (ω : Ordinal.{u}) ≤ (show Iio (show Ordinal.{u} from p.world v) from p.pt v x : Ordinal.{u}) :=
  exists_congr fun x => and_congr_right fun _ => (not_congr (mrp_named (p.world v) (p.pt v x))).trans not_lt

/-! ### Order alone along ordinals -/

/-- The n-th point. -/
def fin {α : Ordinal.{u}} (h : ω ≤ α) (n : ℕ) : Iio α := ⟨n, (natCast_lt_omega0 n).trans_le h⟩

theorem fin_strict {α : Ordinal.{u}} (h : ω ≤ α) : StrictMono (fin h) := fun _ _ l => Subtype.coe_lt_coe.mp (Nat.cast_lt.mpr l)

/-- The point ω. -/
def omg {α : Ordinal.{u}} (h : ω < α) : Iio α := ⟨ω, h⟩

/-- The names of order alone are finite. -/
theorem ord_small {L : Level.{u+1, u+1}} {v : L.World} {α : Ordinal.{u}} (iso : L.Pt v ≃o Iio α) (h : ω ≤ α) {y : L.Pt v} (hy : y ∈ Named (ordOf L) v) :
    (iso y : Ordinal.{u}) < ω := by
  obtain ⟨n, l⟩ := named_ord (x := fun n => iso.symm (fin h n)) (iso.symm.strictMono.comp (fin_strict h)) hy
  have : iso y ≤ fin h n := by simpa using iso.monotone l
  exact lt_of_le_of_lt (Subtype.coe_le_coe.mpr this) (natCast_lt_omega0 n)

/-- **`mrp` over order alone**: with the relations defined from the movers, ω gets a name. -/
theorem mrp_news {α : Ordinal.{u}} (h : ω < α) : News (ordPart mrp.{u}) α := by
  refine ⟨omg h, (mrp_named α _).mpr ?_, fun k => ?_⟩
  · change ω < ω ^ (ω : Ordinal.{u})
    calc ω = ω ^ (1 : Ordinal.{u}) := (opow_one _).symm
      _ < _ := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
  · exact lt_irrefl _ (ord_small (L := mrp.{u}) (v := α) (OrderIso.refl (Iio α)) h.le k)

/-- The same for `mmp`: over order alone it has new names, over `mrp` none. -/
theorem mmp_news_ord {α : Ordinal.{u}} (h : ω < α) : News (ordPart mmp.{u}) α := by
  refine ⟨omg h, (mmp_named α _).mpr ?_, fun k => ?_⟩
  · change ω < ω ^ (ω : Ordinal.{u})
    calc ω = ω ^ (1 : Ordinal.{u}) := (opow_one _).symm
      _ < _ := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
  · exact lt_irrefl _ (ord_small (L := mmp.{u}) (v := α) (OrderIso.refl (Iio α)) h.le k)

/-- So condition 1 holds over order alone too. -/
theorem mrp_own_ord {α : Ordinal.{u}} (h : ω < α) : Own (ordPart mrp.{u}) α := (mrp_news h).own (@ord_least mrp.{u} α (inferInstanceAs (WellFoundedLT (Iio α))))

theorem mmp_own_ord {α : Ordinal.{u}} (h : ω < α) : Own (ordPart mmp.{u}) α := (mmp_news_ord h).own (@ord_least mmp.{u} α (inferInstanceAs (WellFoundedLT (Iio α))))

/-! ### Levels of movers -/

/-- 0 goes to 1, and 2 stays. -/
def fixD : Data := (3, [[(0, 1), (2, 2)]])

theorem fix_closed : Closed fixD := by
  have g : Gaps fixD [0, 1] := by
    refine ⟨rfl, fun i hi => ?_, ?_⟩
    · have hi : i < 2 := hi
      interval_cases i
      · exact .inl rfl
      · exact .inr ⟨_, List.mem_singleton.mpr rfl, by decide, 0, by decide, rfl, 0, by decide, le_rfl, by decide⟩
    · intro l hl p hp q hq
      obtain rfl := List.mem_singleton.mp hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
  exact g.closed

section
variable {α : Ordinal.{u}}

/-- z ↦ z + 1 below ω, z ↦ z above. -/
theorem low_shift (h : ω ≤ α) : ∃ σ : Iio α → Iio α, StrictMono σ ∧ (∀ n, σ (fin h n) = fin h (n+1)) ∧ ∀ z : Iio α, ω ≤ (z : Ordinal.{u}) → σ z = z := by
  classical
  have s {z : Ordinal.{u}} (l : z < ω) : z + 1 < ω := by
    obtain ⟨n, rfl⟩ := lt_omega0.mp l
    exact_mod_cast natCast_lt_omega0 (n+1)
  refine ⟨fun z => if l : (z : Ordinal.{u}) < ω then ⟨z + 1, (s l).trans_le h⟩ else z, fun x y l => ?_, fun n => ?_, fun z l => dif_neg (not_lt.mpr l)⟩
  · have l' : (x : Ordinal.{u}) < y := l
    dsimp only
    split_ifs with h1 h2 h2
    · refine Subtype.coe_lt_coe.mp ?_
      change (x : Ordinal.{u}) + 1 < y + 1
      rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]; exact Order.succ_lt_succ l'
    · exact Subtype.coe_lt_coe.mp ((s h1).trans_le (not_lt.mp h2))
    · exact absurd (l'.trans h2) h1
    · exact l
  · have : ((fin h n : Iio α) : Ordinal.{u}) < ω := natCast_lt_omega0 n
    dsimp only
    rw [dif_pos this]
    exact Subtype.ext (by simp [fin])

theorem step_low (h : ω ≤ α) : Ext (rel MainBench.stepD) (fun i : Fin 3 => fin h i.val) := by
  obtain ⟨σ, h1, h2, -⟩ := low_shift h
  rintro ⟨l, hl⟩
  obtain rfl := List.mem_singleton.mp hl
  have k : ∀ i j : Fin 3, (i.val, j.val) ∈ [(0, 1), (1, 2)] → i.val + 1 = j.val := by decide
  exact ⟨σ, h1, fun i j g => (h2 _).trans (congrArg (fin h) (k i j g))⟩

theorem step_high (h : ω ≤ α) : ¬ Ext (rel MainBench.stepD) (fun i : Fin 3 => fin h (if i.val = 0 then 0 else i.val + 1)) := by
  intro E
  have m : StrictMono fun i : Fin 3 => fin h (if i.val = 0 then 0 else i.val + 1) := (fin_strict h).comp (by decide)
  have := ((ext_iff m).mp E ⟨[(0, 1), (1, 2)], List.mem_singleton.mpr rfl⟩ (0 : Fin 3) (1 : Fin 3) (show (0, 1) ∈ [(0, 1), (1, 2)] by decide)).2.2 (1 : Fin 3) (2 : Fin 3)
    (show (1, 2) ∈ [(0, 1), (1, 2)] by decide) (by decide)
  have : ((2 : ℕ) : Ordinal.{u}) + (((2 : ℕ) : Ordinal.{u}) - ((0 : ℕ) : Ordinal.{u})) ≤ ((3 : ℕ) : Ordinal.{u}) := this
  rw [← Ordinal.natCast_sub, ← Nat.cast_add, Nat.cast_le] at this
  omega

/-- The points 0, 1, ω. -/
def tri (h : ω < α) (i : Fin 3) : Iio α := if i.val = 2 then omg h else fin h.le i.val

theorem tri_strict (h : ω < α) : StrictMono (tri h) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  fin_cases i
  · exact fin_strict h.le Nat.zero_lt_one
  · exact Subtype.coe_lt_coe.mp (natCast_lt_omega0 1)

theorem fix_tri (h : ω < α) : Ext (rel fixD) (tri h) := by
  obtain ⟨σ, h1, h2, h3⟩ := low_shift h.le
  rintro ⟨l, hl⟩
  obtain rfl := List.mem_singleton.mp hl
  have k : ∀ i j : Fin 3, (i.val, j.val) ∈ [(0, 1), (2, 2)] → (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) := by decide
  refine ⟨σ, h1, fun (i : Fin 3) (j : Fin 3) g => ?_⟩
  rcases k i j g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2 0
  · exact h3 _ le_rfl

/-- In each copy of `fixD` the last point is at least ω. -/
theorem fix_ge {ρ : Fin 3 → Iio α} (hρ : StrictMono ρ) (E : Ext (rel fixD) ρ) : ω ≤ (ρ 2 : Ordinal.{u}) := by
  by_contra k
  have key := ((ext_iff hρ).mp E ⟨[(0, 1), (2, 2)], List.mem_singleton.mpr rfl⟩ (0 : Fin 3) (1 : Fin 3) (show (0, 1) ∈ [(0, 1), (2, 2)] by decide)).2.2 (2 : Fin 3) (2 : Fin 3)
    (show (2, 2) ∈ [(0, 1), (2, 2)] by decide) (by decide)
  have l1 : (ρ 0 : Ordinal.{u}) < ρ 1 := hρ (show (0 : Fin 3) < 1 by decide)
  have l2 : (ρ 1 : Ordinal.{u}) < ρ 2 := hρ (show (1 : Fin 3) < 2 by decide)
  obtain ⟨c, hc⟩ := lt_omega0.mp (not_le.mp k)
  obtain ⟨b, hb⟩ := lt_omega0.mp (l2.trans (not_le.mp k))
  obtain ⟨a, ha⟩ := lt_omega0.mp ((l1.trans l2).trans (not_le.mp k))
  rw [ha, hb, hc, ← Ordinal.natCast_sub, ← Nat.cast_add, Nat.cast_le] at key
  rw [ha, hb, Nat.cast_lt] at l1
  rw [hb, hc, Nat.cast_lt] at l2
  omega

end

theorem three {f : Fin 3 → ℕ} (hf : StrictMono f) (h : ∀ i, f i ≤ i.val) (i : Fin 3) : f i = i.val := by
  have a := hf (show (0 : Fin 3) < 1 by decide)
  have b := hf (show (1 : Fin 3) < 2 by decide)
  have c : f 2 ≤ 2 := h 2
  have : f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 := by omega
  fin_cases i
  exacts [this.1, this.2.1, this.2.2]

theorem fin_le {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) : ∀ i (h : i < n), i ≤ f ⟨i, h⟩ := by
  intro i
  induction i with
  | zero => exact fun _ => Nat.zero_le _
  | succ i ih => exact fun h => (ih (by omega)).trans_lt (hf (show (⟨i, by omega⟩ : Fin n) < ⟨i+1, h⟩ from Nat.lt_succ_self i))

/-- **Condition 1 for levels of movers over order alone**, along every infinite α: 0, 1, 2 is a copy of 0 ↦ 1 ↦ 2. In each longer tuple the points from 1 on can go up by one, and then it is none. -/
theorem own_of (L : Level.{u+1, u+1}) (w : L.World) {α : Ordinal.{u}} (h : ω ≤ α) (iso : Iio α ≃o L.Pt w) (q : L.Pat) (sq : L.size q = 3)
    (cp : ∀ ρ : Fin 3 → Iio α, L.Copy q w (iso ∘ ρ ∘ Fin.cast sq) ↔ StrictMono ρ ∧ Ext (rel MainBench.stepD) ρ) : Own (ordPart L) w := by
  refine ⟨q, _, (cp fun i => fin h i.val).mpr ⟨(fin_strict h).comp Fin.val_strictMono, step_low h⟩, ?_⟩
  rintro ⟨(n : ℕ), (e : Fin n → L.Pt w), s, (he : StrictMono e), ec, H⟩
  have ec (i : Fin 3) : e (s (Fin.cast sq.symm i)) = iso (fin h i.val) := (congrFun ec (Fin.cast sq.symm i)).symm
  -- the places are 0, 1, 2
  have ge : ∀ j (hj : j < n), fin h j ≤ iso.symm (e ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero => exact fun _ => Subtype.coe_le_coe.mp (by simp [fin])
    | succ j ih =>
      intro hj
      have a := (ih (by omega)).trans_lt (iso.symm.strictMono (he (show (⟨j, by omega⟩ : Fin n) < ⟨j+1, hj⟩ from Nat.lt_succ_self j)))
      refine Subtype.coe_le_coe.mp ?_
      have := Order.succ_le_of_lt (Subtype.coe_lt_coe.mpr a)
      simpa [fin, Order.succ_eq_add_one] using this
  have le (i : Fin 3) : (s (Fin.cast sq.symm i)).val ≤ i.val := by
    have := ge _ (s (Fin.cast sq.symm i)).2
    rw [Fin.eta, ec, OrderIso.symm_apply_apply] at this
    exact (fin_strict h).le_iff_le.mp this
  have lt {i j : Fin 3} (l : i < j) : (s (Fin.cast sq.symm i)).val < (s (Fin.cast sq.symm j)).val :=
    he.lt_iff_lt.mp (by rw [ec, ec]; exact iso.strictMono (fin_strict h l))
  have v (i : Fin 3) : (s (Fin.cast sq.symm i)).val = i.val :=
    three (f := fun i => (s (Fin.cast sq.symm i)).val) (fun _ _ l => lt l) le i
  -- move the points from 1 on
  let f (n : ℕ) : ℕ := if n = 0 then 0 else n + 1
  have hf : StrictMono f := fun a b l => by simp only [f]; split_ifs <;> omega
  have K := H (fun i => iso (fin h (f i.val))) (iso.strictMono.comp ((fin_strict h).comp (hf.comp Fin.val_strictMono)))
  refine step_high h ((cp _).mp ((iff_of_eq (congrArg (L.Copy q w) (funext fun i => ?_))).mp K)).2
  change iso (fin h (f (s i).val)) = iso (fin h (f i.val))
  exact congrArg (fun n => iso (fin h (f n))) (v (Fin.cast sq i))

/-- **Condition 2 for levels of movers over order alone**, along every α > ω: with 0 ↦ 1, ω ↦ ω the point ω gets a name. -/
theorem news_of (L : Level.{u+1, u+1}) (w : L.World) {α : Ordinal.{u}} (h : ω < α) (iso : Iio α ≃o L.Pt w) (q : L.Pat) (sq : L.size q = 3)
    (cp : ∀ ρ : Fin 3 → Iio α, L.Copy q w (iso ∘ ρ ∘ Fin.cast sq) ↔ StrictMono ρ ∧ Ext (rel fixD) ρ) : News (ordPart L) w := by
  refine ⟨iso (omg h), ⟨q, _, ⟨(cp (tri h)).mpr ⟨tri_strict h, fix_tri h⟩, fun d hd => ?_⟩, Fin.cast sq.symm 2, rfl⟩, fun k => ?_⟩
  · obtain ⟨ρ, rfl⟩ : ∃ ρ : Fin 3 → Iio α, d = iso ∘ ρ ∘ Fin.cast sq := ⟨iso.symm ∘ d ∘ Fin.cast sq.symm, by funext i; simp⟩
    obtain ⟨m, E⟩ := (cp ρ).mp hd
    have key : ∀ i : Fin 3, tri h i ≤ ρ i := by
      intro i
      fin_cases i
      · exact Subtype.coe_le_coe.mp (by simp [tri, fin])
      · refine Subtype.coe_le_coe.mp ?_
        have : (ρ 0 : Ordinal.{u}) < ρ 1 := m (show (0 : Fin 3) < 1 by decide)
        have := Order.one_le_iff_pos.mpr (lt_of_le_of_lt zero_le this)
        simpa [tri, fin] using this
      · exact Subtype.coe_le_coe.mp (fix_ge m E)
    exact fun i => iso.monotone (key _)
  · have := ord_small iso.symm h.le k
    change ((iso.symm (iso (omg h)) : Iio α) : Ordinal.{u}) < ω at this
    rw [iso.symm_apply_apply] at this
    exact lt_irrefl _ this

theorem allMovers_own (w : Inf.{u}) : Own (ordPart allMovers.{u}) w := own_of allMovers.{u} w w.2 (OrderIso.refl (Iio w.1)) MainBench.stepD rfl fun _ => Iff.rfl
theorem oneMover_own (w : Inf.{u}) : Own (ordPart oneMover.{u}) w := own_of oneMover.{u} w w.2 (OrderIso.refl (Iio w.1)) (3, [(0, 1), (1, 2)]) rfl fun _ => Iff.rfl
theorem closedMovers_own (w : Inf.{u}) : Own (ordPart closedMovers.{u}) w :=
  own_of closedMovers.{u} w w.2 (OrderIso.refl (Iio w.1)) ⟨MainBench.stepD, ((MainBenchCont.closed_om MainBench.stepD).mpr MainBench.step_012).1⟩ rfl fun _ => Iff.rfl

theorem allMovers_news (w : Inf.{u}) (h : ω < w.1) : News (ordPart allMovers.{u}) w := news_of allMovers.{u} w h (OrderIso.refl (Iio w.1)) fixD rfl fun _ => Iff.rfl
theorem oneMover_news (w : Inf.{u}) (h : ω < w.1) : News (ordPart oneMover.{u}) w := news_of oneMover.{u} w h (OrderIso.refl (Iio w.1)) (3, [(0, 1), (2, 2)]) rfl fun _ => Iff.rfl
theorem closedMovers_news (w : Inf.{u}) (h : ω < w.1) : News (ordPart closedMovers.{u}) w := news_of closedMovers.{u} w h (OrderIso.refl (Iio w.1)) ⟨fixD, fix_closed⟩ rfl fun _ => Iff.rfl

/-- **Along ω there are no new names**, for no level whose points there are the numbers: order alone names all of them. -/
theorem not_news_om (L : Level.{a, b}) (w : L.World) (iso : ℕ ≃o L.Pt w) : ¬ News (ordPart L) w := by
  rintro ⟨x, -, n⟩
  refine n ⟨(iso.symm x + 1 : ℕ), fun i => iso i.val, ⟨iso.strictMono.comp Fin.val_strictMono, fun d hd i => ?_⟩, ⟨iso.symm x, Nat.lt_succ_self _⟩, iso.apply_symm_apply x⟩
  have : iso i.val ≤ iso (iso.symm (d i)) := iso.monotone (fin_le (f := iso.symm ∘ d) (iso.symm.strictMono.comp hd) i.val i.2)
  exact this.trans_eq (iso.apply_symm_apply _)

/-- `closedMovers` along ω: information of its own, and no new names. -/
theorem closedMovers_om : Own (ordPart closedMovers.{u}) MainBench.om ∧ ¬ News (ordPart closedMovers.{u}) MainBench.om :=
  ⟨closedMovers_own _, not_news_om _ _ MainBench.natIso⟩

/-! ### Constants, the trail, colours -/

section
variable {X : Type b} [LinearOrder X] {x : ℕ → X}

/-- **Lists of constants give new names over order alone** as soon as some x m has infinitely many points z 0 < z 1 < … below it. They have no maps. So condition 2 does not exclude constants; `Few` does. -/
theorem tups_news {z : ℕ → X} (hz : StrictMono z) {m : ℕ} (hm : ∀ n, z n < x m) : News (ordPart (MainBench.tups x)) () := by
  refine ⟨x m, ⟨[m], fun _ => x m, ⟨funext fun i => ?_, fun d hd => ?_⟩, (0 : Fin 1), rfl⟩, fun k => ?_⟩
  · have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst this; rfl
  · rw [show d = _ from hd]
    intro i
    have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst this; exact le_rfl
  · obtain ⟨n, h⟩ := named_ord (L := MainBench.tups x) (v := ()) hz k
    exact absurd (hm n) (not_lt.mpr h)

/-- The same for the trail; it is excluded by `Types`. -/
theorem trail_news (inj : Function.Injective x) {z : ℕ → X} (hz : StrictMono z) {m : ℕ} (hm : ∀ n, z n < x m) : News (ordPart (MainBench.trail x)) () := by
  refine ⟨x m, ⟨m, fun i => x i.val, ⟨(MainBench.trail_copy inj m _).mpr rfl, fun d hd => ((MainBench.trail_copy inj m d).mp hd).ge⟩, ⟨m, Nat.lt_succ_self m⟩, rfl⟩, fun k => ?_⟩
  obtain ⟨n, h⟩ := named_ord (L := MainBench.trail x) (v := ()) hz k
  exact absurd (hm n) (not_lt.mpr h)

end

end LogicUnity.CrossRepo.MainBenchCtt
