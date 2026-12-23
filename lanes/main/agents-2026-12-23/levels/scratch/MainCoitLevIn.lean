import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevDef
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoLevel

/-!
# Hierarchies of sets of ordinals inside the constructible levels

φ is a rule and N a class of sets of ordinals, `T b = hier φ N b` the hierarchy of the rule. `cls N`: N as a predicate for sets.
`graph φ N d`: the function b ↦ T b on d, as a set of pairs.

`graph_mem`: the function on d is an element of level ω·d + 2. `hier_mem`: T d is an element of level ω·d + 3.
`definable_mem`: each set of ordinals that is definable over (d, <, T, N) with parameters is an element of level ω·d + 3.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace Rel

local postfix:max "↟" => Fin.castSucc

/-! ### Pairs -/

section Pairs
variable {n : ℕ}

/-- s = {a}. -/
def singF (s a : Fin n) : F n := all' fun w => iff' (mem' w s↟) (eq' w a↟)
/-- s = {a, b}. -/
def dblF (s a b : Fin n) : F n := all' fun w => iff' (mem' w s↟) (or' (eq' w a↟) (eq' w b↟))
/-- p = (a, b). -/
def pairF (p a b : Fin n) : F n :=
  and' (and' (ex' fun s => and' (mem' s p↟) (singF s a↟)) (ex' fun s => and' (mem' s p↟) (dblF s a↟ b↟)))
    (all' fun s => imp' (mem' s p↟) (or' (singF s a↟) (dblF s a↟ b↟)))
/-- (a, b) ∈ g. -/
def atF (g a b : Fin n) : F n := ex' fun p => and' (mem' p g↟) (pairF p a↟ b↟)

variable {V X : Set ZFSet.{u}}

theorem tr_singF (t : Trans' X) (s a : Fin n) (v : Fin n → X) :
    In' V X (singF s a) v ↔ (v s).1 = {(v a).1} := by
  simp only [In', singF, tr_all, tr_iff, tr_mem, tr_eq, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_singleton]
    exact ⟨fun hw => congrArg Subtype.val ((h ⟨w, t _ (v s).2 w hw⟩).mp hw),
      fun e => e ▸ (h (v a)).mpr rfl⟩
  · intro h w
    rw [h, ZFSet.mem_singleton]
    exact Subtype.ext_iff.symm

theorem tr_dblF (t : Trans' X) (s a b : Fin n) (v : Fin n → X) :
    In' V X (dblF s a b) v ↔ (v s).1 = {(v a).1, (v b).1} := by
  simp only [In', dblF, tr_all, tr_iff, tr_or, tr_mem, tr_eq, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_pair]
    refine ⟨fun hw => ((h ⟨w, t _ (v s).2 w hw⟩).mp hw).imp (congrArg Subtype.val) (congrArg Subtype.val), ?_⟩
    rintro (rfl | rfl)
    · exact (h (v a)).mpr (.inl rfl)
    · exact (h (v b)).mpr (.inr rfl)
  · intro h w
    rw [h, ZFSet.mem_pair]
    exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm

theorem tr_pairF (t : Trans' X) (p a b : Fin n) (v : Fin n → X) :
    In' V X (pairF p a b) v ↔ (v p).1 = ZFSet.pair (v a) (v b) := by
  have h1 (s : X) := tr_singF (V := V) t (Fin.last n) a↟ (Fin.snoc v s : Fin (n+1) → X)
  have h2 (s : X) := tr_dblF (V := V) t (Fin.last n) a↟ b↟ (Fin.snoc v s : Fin (n+1) → X)
  simp only [In', Fin.snoc_last, Fin.snoc_castSucc] at h1 h2
  simp only [In', pairF, tr_and, tr_ex, tr_all, tr_imp, tr_or, tr_mem, h1, h2, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨⟨s, hs, e⟩, s', hs', e'⟩, h⟩
    ext w
    rw [ZFSet.pair, ZFSet.mem_pair]
    refine ⟨fun hw => h ⟨w, t _ (v p).2 w hw⟩ hw, ?_⟩
    rintro (rfl | rfl)
    · exact e ▸ hs
    · exact e' ▸ hs'
  · intro h
    have m1 : ({(v a).1} : ZFSet) ∈ (v p).1 := by rw [h, ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl
    have m2 : ({(v a).1, (v b).1} : ZFSet) ∈ (v p).1 := by rw [h, ZFSet.pair, ZFSet.mem_pair]; exact .inr rfl
    refine ⟨⟨⟨⟨_, t _ (v p).2 _ m1⟩, m1, rfl⟩, ⟨_, t _ (v p).2 _ m2⟩, m2, rfl⟩, fun s hs => ?_⟩
    rw [h, ZFSet.pair, ZFSet.mem_pair] at hs
    exact hs

theorem tr_atF (t : Trans' X) (g a b : Fin n) (v : Fin n → X) :
    In' V X (atF g a b) v ↔ ZFSet.pair (v a) (v b) ∈ (v g).1 := by
  have h1 (s : X) := tr_pairF (V := V) t (Fin.last n) a↟ b↟ (Fin.snoc v s : Fin (n+1) → X)
  simp only [In', Fin.snoc_last, Fin.snoc_castSucc] at h1
  simp only [In', atF, tr_and, tr_ex, tr_mem, h1, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨p, hp, e⟩ => e ▸ hp, fun h => ⟨⟨_, t _ (v g).2 _ h⟩, h, rfl⟩⟩

theorem right_mem (t : Trans' X) {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ X) : b ∈ X := by
  refine t {a, b} (t _ h _ ?_) b ?_
  · rw [ZFSet.pair, ZFSet.mem_pair]; exact .inr rfl
  · rw [ZFSet.mem_pair]; exact .inr rfl

/-- Pairs come two levels later. -/
theorem lev_pair {a : Ordinal.{u}} {x y : ZFSet.{u}} (hx : x ∈ Lev V a) (hy : y ∈ Lev V a) :
    ZFSet.pair x y ∈ Lev V (Order.succ (Order.succ a)) := by
  have dbl {a : Ordinal.{u}} {x y : ZFSet.{u}} (hx : x ∈ Lev V a) (hy : y ∈ Lev V a) :
      ({x, y} : ZFSet) ∈ Lev V (Order.succ a) := by
    obtain ⟨s, hs, e⟩ := lev_cut (V := V) (a := a) (or' (eq' 2 0) (eq' 2 1) : F 3) ![⟨x, hx⟩, ⟨y, hy⟩]
    have : s = {x, y} := by
      ext z
      rw [e, ZFSet.mem_pair]
      constructor
      · rintro ⟨h, k⟩
        rw [In', tr_or] at k
        exact k.imp (congrArg Subtype.val) (congrArg Subtype.val)
      · rintro (rfl | rfl)
        · refine ⟨hx, ?_⟩; rw [In', tr_or]; exact .inl rfl
        · refine ⟨hy, ?_⟩; rw [In', tr_or]; exact .inr rfl
    exact this ▸ hs
  have s1 : ({x} : ZFSet) ∈ Lev V (Order.succ a) := by
    have := dbl hx hx
    rwa [ZFSet.pair_eq_singleton] at this
  exact dbl s1 (dbl hx hy)

end Pairs

/-! ### Sets of ordinals as sets -/

/-- The ordinals of Y below b, as a set. -/
noncomputable def os (b : Ordinal.{u}) (Y : Set Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a ∈ Y, a.toZFSet = z) b.toZFSet

theorem mem_os {b : Ordinal.{u}} {Y : Set Ordinal.{u}} {z : ZFSet.{u}} :
    z ∈ os b Y ↔ ∃ a, a < b ∧ a ∈ Y ∧ a.toZFSet = z := by
  rw [os, ZFSet.mem_sep, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨⟨a, h, rfl⟩, a', h', e⟩
    exact ⟨a, h, Ordinal.toZFSet_injective e ▸ h', rfl⟩
  · rintro ⟨a, h, h', rfl⟩
    exact ⟨⟨a, h, rfl⟩, a, h', rfl⟩

theorem ord_os {b a : Ordinal.{u}} {Y : Set Ordinal.{u}} : a.toZFSet ∈ os b Y ↔ a < b ∧ a ∈ Y := by
  rw [mem_os]
  exact ⟨fun ⟨c, h, h', e⟩ => Ordinal.toZFSet_injective e ▸ ⟨h, h'⟩, fun h => ⟨a, h.1, h.2, rfl⟩⟩

/-- A class of sets of ordinals as a predicate for sets: y is a set of ordinals, and it is in N. -/
def cls (N : Set (Set Ordinal.{u})) : Set ZFSet.{u} :=
  {y | {a : Ordinal.{u} | a.toZFSet ∈ y} ∈ N ∧ ∀ z ∈ y, ∃ a : Ordinal.{u}, a.toZFSet = z}

theorem os_cls {N : Set (Set Ordinal.{u})} {b : Ordinal.{u}} {Y : Set Ordinal.{u}} (h : Y ⊆ Iio b) :
    os b Y ∈ cls N ↔ Y ∈ N := by
  have : {a : Ordinal.{u} | a.toZFSet ∈ os b Y} = Y := by
    ext a; exact ord_os.trans ⟨fun k => k.2, fun k => ⟨h k, k⟩⟩
  rw [cls, mem_setOf_eq, this]
  exact and_iff_left fun z hz => let ⟨a, _, _, e⟩ := mem_os.mp hz; ⟨a, e⟩

section Hier
variable (φ : Lset.BoundedFormula Empty 1) (N : Set (Set Ordinal.{u}))

theorem hier_sub (b : Ordinal.{u}) : hier φ N b ⊆ Iio b := fun _ h => ((hier_eq φ N _ _).mp h).1

/-- T b as a set. -/
noncomputable def val (b : Ordinal.{u}) : ZFSet.{u} := os b (hier φ N b)

theorem val_cls (b : Ordinal.{u}) : val φ N b ∈ cls N ↔ hier φ N b ∈ N := os_cls (hier_sub φ N b)

theorem ord_val {a b : Ordinal.{u}} : a.toZFSet ∈ val φ N b ↔ a ∈ hier φ N b :=
  ord_os.trans ⟨fun h => h.2, fun h => ⟨hier_sub φ N b h, h⟩⟩

/-- The function b ↦ T b on d. -/
noncomputable def graph (d : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun b : Iio d => ZFSet.pair b.1.toZFSet (val φ N b.1)

theorem mem_graph {d : Ordinal.{u}} {z : ZFSet.{u}} :
    z ∈ graph φ N d ↔ ∃ b < d, z = ZFSet.pair b.toZFSet (val φ N b) := by
  rw [graph, ZFSet.mem_range]
  exact ⟨fun ⟨b, e⟩ => ⟨b.1, b.2, e.symm⟩, fun ⟨b, h, e⟩ => ⟨⟨b, h⟩, e.symm⟩⟩

/-- G is the function b ↦ T b at the points below c. -/
def Right (G : ZFSet.{u}) (c : Ordinal.{u}) : Prop :=
  ∀ x < c, ∀ s, ZFSet.pair x.toZFSet s ∈ G ↔ s = val φ N x

theorem graph_right (d : Ordinal.{u}) : Right φ N (graph φ N d) d := by
  intro x hx s
  rw [mem_graph]
  constructor
  · rintro ⟨b, -, e⟩
    obtain ⟨e1, rfl⟩ := ZFSet.pair_injective e
    rw [Ordinal.toZFSet_injective e1]
  · rintro rfl
    exact ⟨x, hx, rfl⟩

/-- **Translation of formulas.** For each formula χ over (β, <, T, N) there is a formula over a transitive class X with a
variable for the function b ↦ T b and one for β. -/
theorem exists_translation : ∀ (n : ℕ) (χ : Lset.BoundedFormula Empty n) (m : ℕ) (ρ : Fin n → Fin m) (g b : Fin m),
    ∃ ψ : F m, ∀ (N : Set (Set Ordinal.{u})) {X : Set ZFSet.{u}}, Trans' X → ∀ (w : Fin m → X) (c : Ordinal.{u}),
      (w b).1 = c.toZFSet → Right φ N (w g) c → ∀ v : Fin n → Iio c, (∀ i, (w (ρ i)).1 = (v i).1.toZFSet) →
      (In' (cls N) X ψ w ↔ SatBelow (fun x y => x ∈ hier φ N y) (fun x => hier φ N x ∈ N) c χ v) := by
  refine MainCoitPart.formula_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun n m ρ g b => ⟨bot', fun N X t w c _ _ v _ => Iff.rfl⟩
  · refine fun n i j m ρ g b => ⟨eq' (ρ i) (ρ j), fun N X t w c _ _ v hv => ?_⟩
    change w (ρ i) = w (ρ j) ↔ v i = v j
    rw [Subtype.ext_iff, Subtype.ext_iff, hv, hv]
    exact Ordinal.toZFSet_injective.eq_iff
  · refine fun n i j m ρ g b => ⟨mem' (ρ i) (ρ j), fun N X t w c _ _ v hv => ?_⟩
    change (w (ρ i)).1 ∈ (w (ρ j)).1 ↔ v i < v j
    rw [hv, hv, Ordinal.toZFSet_mem_toZFSet_iff]
    exact Iff.rfl
  · refine fun n i j m ρ g b => ⟨ex' fun s => and' (atF g↟ (ρ j)↟ s) (mem' (ρ i)↟ s), fun N X t w c _ hg v hv => ?_⟩
    change _ ↔ (v i).1 ∈ hier φ N (v j).1
    have h1 (s : X) := tr_atF (V := cls N) t g↟ (ρ j)↟ (Fin.last m) (Fin.snoc w s : Fin (m+1) → X)
    simp only [In', Fin.snoc_last, Fin.snoc_castSucc] at h1
    simp only [In', tr_ex, tr_and, tr_mem, h1, Fin.snoc_last, Fin.snoc_castSucc, hv, hg _ (v j).2]
    rw [← ord_val]
    refine ⟨fun ⟨s, e, h⟩ => e ▸ h, fun h => ⟨⟨_, right_mem t (t _ (w g).2 _ ((hg _ (v j).2 _).mpr rfl))⟩, rfl, h⟩⟩
  · refine fun n i m ρ g b => ⟨ex' fun s => and' (atF g↟ (ρ i)↟ s) (big' s), fun N X t w c _ hg v hv => ?_⟩
    change _ ↔ hier φ N (v i).1 ∈ N
    have h1 (s : X) := tr_atF (V := cls N) t g↟ (ρ i)↟ (Fin.last m) (Fin.snoc w s : Fin (m+1) → X)
    simp only [In', Fin.snoc_last, Fin.snoc_castSucc] at h1
    simp only [In', tr_ex, tr_and, tr_big, h1, Fin.snoc_last, hv, hg _ (v i).2]
    rw [← val_cls]
    refine ⟨fun ⟨s, e, h⟩ => e ▸ h, fun h => ⟨⟨_, right_mem t (t _ (w g).2 _ ((hg _ (v i).2 _).mpr rfl))⟩, rfl, h⟩⟩
  · intro n χ ξ h h' m ρ g b
    obtain ⟨a, ha⟩ := h m ρ g b
    obtain ⟨a', ha'⟩ := h' m ρ g b
    exact ⟨imp' a a', fun N X t w c hb hg v hv => imp_congr (ha N t w c hb hg v hv) (ha' N t w c hb hg v hv)⟩
  · intro n χ h m ρ g b
    obtain ⟨a, ha⟩ := h (m+1) (Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m) : Fin (n+1) → Fin (m+1)) g↟ b↟
    refine ⟨all' fun x => imp' (mem' x b↟) a, fun N X t w c hb hg v hv => ?_⟩
    change _ ↔ ∀ x : Iio c, SatBelow (fun x y => x ∈ hier φ N y) (fun x => hier φ N x ∈ N) c χ (Fin.snoc v x)
    simp only [In', tr_all, tr_imp, tr_mem, Fin.snoc_last, Fin.snoc_castSucc, hb]
    have key (x : Iio c) (hx : x.1.toZFSet ∈ X) := ha N t (Fin.snoc w ⟨_, hx⟩ : Fin (m+1) → X) c
      (by simpa only [Fin.snoc_castSucc] using hb) (by simpa only [Fin.snoc_castSucc] using hg) (Fin.snoc v x)
      (by
        intro i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, hv])
    constructor
    · intro k x
      have hx : x.1.toZFSet ∈ X := t _ (w b).2 _ (hb ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr x.2)
      exact (key x hx).mp (k ⟨_, hx⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr x.2))
    · rintro k ⟨x, hx⟩ hxc
      obtain ⟨y, hy, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hxc
      exact (key ⟨y, hy⟩ hx).mpr (k ⟨y, hy⟩)

/-! ### The function b ↦ T b is constructed -/

/-- The rule at a point: a is in T b. -/
noncomputable def ruleF {m : ℕ} (g b a : Fin m) : F m := (exists_translation.{u} φ 1 φ m (fun _ => a) g b).choose

/-- y is T b, for the function g below b. -/
noncomputable def goodF {m : ℕ} (g b y : Fin m) : F m :=
  all' fun a => iff' (mem' a y↟) (and' (mem' a b↟) (ruleF.{u} φ g↟ b↟ a))

/-- g is the function on c. -/
noncomputable def appF {m : ℕ} (g c : Fin m) : F m :=
  and' (all' fun p => imp' (mem' p g↟) (ex' fun b => and' (mem' b c↟↟) (ex' fun y =>
      and' (pairF p↟↟ b↟ y) (goodF.{u} φ g↟↟↟ b↟ y))))
    (all' fun b => imp' (mem' b c↟) (ex' fun y => atF g↟↟ b↟ y))

variable {φ N} {X : Set ZFSet.{u}} {m : ℕ}

theorem tr_goodF (t : Trans' X) (g b y : Fin m) (w : Fin m → X) {c : Ordinal.{u}} (hb : (w b).1 = c.toZFSet)
    (hg : Right φ N (w g) c) : In' (cls N) X (goodF.{u} φ g b y) w ↔ (w y).1 = val φ N c := by
  have key (x : Iio c) (hx : x.1.toZFSet ∈ X) :=
    (exists_translation.{u} φ 1 φ (m+1) (fun _ => Fin.last m) g↟ b↟).choose_spec N t
      (Fin.snoc w ⟨_, hx⟩ : Fin (m+1) → X) c (by simpa only [Fin.snoc_castSucc] using hb)
      (by simpa only [Fin.snoc_castSucc] using hg) (fun _ => x) (fun _ => by simp only [Fin.snoc_last])
  have e (x : Iio c) (hx : x.1.toZFSet ∈ X) : Tr (fun x y : X => x.1 ∈ y.1) (fun x : X => x.1 ∈ cls N)
      (ruleF.{u} φ g↟ b↟ (Fin.last m)) (Fin.snoc w ⟨_, hx⟩ : Fin (m+1) → X) ↔ x.1 ∈ hier φ N c := by
    rw [hier_eq]
    exact (key x hx).trans ⟨fun h => ⟨x.2, h⟩, fun ⟨_, h⟩ => h⟩
  simp only [In', goodF, tr_all, tr_iff, tr_and, tr_mem, Fin.snoc_last, Fin.snoc_castSucc, hb]
  constructor
  · intro h
    ext z
    constructor
    · intro hz
      have hx := t _ (w y).2 z hz
      obtain ⟨h1, h2⟩ := (h ⟨z, hx⟩).mp hz
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
      exact (ord_val φ N).mpr ((e ⟨a, ha⟩ hx).mp h2)
    · intro hz
      obtain ⟨a, ha, ha', rfl⟩ := mem_os.mp hz
      have hx : a.toZFSet ∈ X := t _ (w b).2 _ (hb ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
      exact (h ⟨_, hx⟩).mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ha, (e ⟨a, ha⟩ hx).mpr ha'⟩
  · rintro h ⟨z, hx⟩
    rw [h]
    constructor
    · intro hz
      obtain ⟨a, ha, ha', rfl⟩ := mem_os.mp hz
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ha, (e ⟨a, ha⟩ hx).mpr ha'⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
      exact (ord_val φ N).mpr ((e ⟨a, ha⟩ hx).mp h2)

/-- **In every transitive class the formula finds the right function only.** -/
theorem tr_appF (t : Trans' X) (g c : Fin m) (w : Fin m → X) {d : Ordinal.{u}} (hc : (w c).1 = d.toZFSet) :
    In' (cls N) X (appF.{u} φ g c) w ↔ (w g).1 = graph φ N d := by
  have h1 (p b y : X) := tr_pairF (V := cls N) t (Fin.last m)↟↟ (Fin.last (m+1))↟ (Fin.last (m+2))
    (Fin.snoc (Fin.snoc (Fin.snoc w p : Fin (m+1) → X) b : Fin (m+2) → X) y : Fin (m+3) → X)
  have h2 (b y : X) := tr_atF (V := cls N) t g↟↟ (Fin.last m)↟ (Fin.last (m+1))
    (Fin.snoc (Fin.snoc w b : Fin (m+1) → X) y : Fin (m+2) → X)
  have h3 (p b y : X) {x : Ordinal.{u}} := tr_goodF (φ := φ) (N := N) t g↟↟↟ (Fin.last (m+1))↟ (Fin.last (m+2))
    (Fin.snoc (Fin.snoc (Fin.snoc w p : Fin (m+1) → X) b : Fin (m+2) → X) y : Fin (m+3) → X) (c := x)
  simp only [In', Fin.snoc_last, Fin.snoc_castSucc] at h1 h2 h3
  simp only [In', appF, tr_and, tr_all, tr_imp, tr_ex, tr_mem, h1, h2, Fin.snoc_last, Fin.snoc_castSucc, hc]
  constructor
  · rintro ⟨a1, a2⟩
    have r : Right φ N (w g) d := by
      intro x
      induction x using WellFoundedLT.induction with
      | ind x ih =>
        intro hx
        have fwd (s : ZFSet) (hs : ZFSet.pair x.toZFSet s ∈ (w g).1) : s = val φ N x := by
          obtain ⟨b, hb, y, e, k⟩ := a1 ⟨_, t _ (w g).2 _ hs⟩ hs
          obtain ⟨e1, e2⟩ := ZFSet.pair_injective e
          rw [e2]
          exact (h3 _ b y e1.symm fun z hz => ih z hz (hz.trans hx)).mp k
        refine fun s => ⟨fwd s, ?_⟩
        rintro rfl
        have hm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hx
        obtain ⟨y, hy⟩ := a2 ⟨_, t _ (w c).2 _ (hc ▸ hm)⟩ hm
        exact fwd _ hy ▸ hy
    ext z
    rw [mem_graph]
    constructor
    · intro hz
      obtain ⟨b, hb, y, e, -⟩ := a1 ⟨_, t _ (w g).2 _ hz⟩ hz
      obtain ⟨x, hx, ex⟩ := Ordinal.mem_toZFSet_iff.mp hb
      change z = _ at e
      rw [← ex] at e
      exact ⟨x, hx, by rw [← (r x hx _).mp (e ▸ hz)]; exact e⟩
    · rintro ⟨b, hb, rfl⟩
      exact (r b hb _).mpr rfl
  · intro e
    have r := graph_right φ N d
    rw [e]
    constructor
    · rintro ⟨p, hp⟩ hpg
      obtain ⟨b, hb, rfl⟩ := (mem_graph φ N).mp hpg
      have hm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
      refine ⟨⟨_, t _ (w c).2 _ (hc ▸ hm)⟩, hm, ⟨_, right_mem t hp⟩, rfl, ?_⟩
      exact (h3 _ _ _ rfl fun x hx => by rw [e]; exact r x (hx.trans hb)).mpr rfl
    · rintro ⟨b, hbX⟩ hb
      obtain ⟨x, hx, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
      have := (r x hx _).mpr rfl
      exact ⟨⟨_, right_mem t (t _ (w g).2 _ (e ▸ this))⟩, this⟩

/-- T d is constructed one level after the function on d. -/
theorem val_step {a d : Ordinal.{u}} (h : graph φ N d ∈ Lev (cls N) a) (hd : d < a) :
    val φ N d ∈ Lev (cls N) (Order.succ a) := by
  have t := lev_transitive (V := cls N) a
  obtain ⟨y, hy, e⟩ := lev_cut (V := cls N) (a := a) (and' (mem' 2 1) (ruleF.{u} φ 0 1 2) : F 3)
    ![⟨_, h⟩, ⟨_, (ord_mem a d).mpr hd⟩]
  have : y = val φ N d := by
    ext z
    rw [e, val, mem_os]
    have key (x : Iio d) (hx : x.1.toZFSet ∈ Lev (cls N) a) :=
      (exists_translation.{u} φ 1 φ 3 (fun _ => 2) 0 1).choose_spec N t
        (Fin.snoc ![⟨_, h⟩, ⟨_, (ord_mem a d).mpr hd⟩] ⟨_, hx⟩) d rfl (graph_right φ N d) (fun _ => x) (fun _ => rfl)
    constructor
    · rintro ⟨hz, k⟩
      rw [In', tr_and] at k
      obtain ⟨x, hx, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show z ∈ d.toZFSet from k.1)
      exact ⟨x, hx, (hier_eq φ N _ _).mpr ⟨hx, (key ⟨x, hx⟩ hz).mp k.2⟩, rfl⟩
    · rintro ⟨x, hx, k, rfl⟩
      have hz := (ord_mem (V := cls N) a x).mpr (hx.trans hd)
      refine ⟨hz, ?_⟩
      rw [In', tr_and]
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hx, (key ⟨x, hx⟩ hz).mpr ((hier_eq φ N _ _).mp k).2⟩
  exact this ▸ hy

theorem le_omega_mul (d : Ordinal.{u}) : d ≤ ω * d := by
  simpa only [one_mul] using mul_le_mul_left one_lt_omega0.le d

variable (φ N)

/-- **The function b ↦ T b on d is an element of level ω·d + 2.** -/
theorem graph_mem (d : Ordinal.{u}) : graph φ N d ∈ Lev (cls N) (ω * d + 2) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have t := lev_transitive (V := cls N) (ω * d + 1)
    have hd : d.toZFSet ∈ Lev (cls N) (ω * d + 1) :=
      (ord_mem _ _).mpr ((le_omega_mul d).trans_lt (lt_add_of_pos_right _ one_pos))
    have two : ω * d + 2 = Order.succ (ω * d + 1) := by
      rw [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two]
    rw [two]
    obtain ⟨y, hy, e⟩ := lev_cut (V := cls N) (a := ω * d + 1)
      (ex' fun b => and' (mem' b 0) (ex' fun y => and' (pairF 1 b↟ y) (ex' fun g =>
        and' (appF.{u} φ g b↟↟) (goodF.{u} φ g b↟↟ y↟))) : F 2) ![⟨_, hd⟩]
    have bnd (b : Ordinal.{u}) (hb : b < d) (k : ℕ) : ω * b + k ≤ ω * d + 1 := by
      calc ω * b + k ≤ ω * b + ω := by gcongr; exact (natCast_lt_omega0 k).le
        _ = ω * (b + 1) := by rw [mul_add, mul_one]
        _ ≤ ω * d := by gcongr; exact Order.add_one_le_of_lt hb
        _ ≤ _ := le_self_add
    have : y = graph φ N d := by
      ext z
      rw [e, mem_graph]
      have s1 (z b y : Lev (cls N) (ω * d + 1)) := tr_pairF (V := cls N) t (1 : Fin 4) 2 3
        (Fin.snoc (Fin.snoc (Fin.snoc ![⟨_, hd⟩] z : Fin 2 → _) b : Fin 3 → _) y)
      have s2 (z b y g : Lev (cls N) (ω * d + 1)) {c : Ordinal.{u}} (hc : b.1 = c.toZFSet) :=
        tr_appF (φ := φ) (N := N) t (4 : Fin 5) 2
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![⟨_, hd⟩] z : Fin 2 → _) b : Fin 3 → _) y : Fin 4 → _) g) (d := c) hc
      have s3 (z b y g : Lev (cls N) (ω * d + 1)) {c : Ordinal.{u}} (hc : b.1 = c.toZFSet) (r : Right φ N g c) :=
        tr_goodF (φ := φ) (N := N) t (4 : Fin 5) 2 3
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![⟨_, hd⟩] z : Fin 2 → _) b : Fin 3 → _) y : Fin 4 → _) g) (c := c) hc r
      have main (hz : z ∈ Lev (cls N) (ω * d + 1)) : In' (cls N) (Lev (cls N) (ω * d + 1))
          (ex' fun b => and' (mem' b 0) (ex' fun y => and' (pairF 1 b↟ y) (ex' fun g =>
            and' (appF.{u} φ g b↟↟) (goodF.{u} φ g b↟↟ y↟))) : F 2) (Fin.snoc ![⟨_, hd⟩] ⟨z, hz⟩) ↔
          ∃ b : Lev (cls N) (ω * d + 1), b.1 ∈ d.toZFSet ∧ ∃ y : Lev (cls N) (ω * d + 1), z = ZFSet.pair b y ∧
            ∃ g : Lev (cls N) (ω * d + 1), In' (cls N) (Lev (cls N) (ω * d + 1)) (appF.{u} φ (4 : Fin 5) 2)
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![⟨_, hd⟩] ⟨z, hz⟩ : Fin 2 → _) b : Fin 3 → _) y : Fin 4 → _) g) ∧
              In' (cls N) (Lev (cls N) (ω * d + 1)) (goodF.{u} φ (4 : Fin 5) 2 3)
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![⟨_, hd⟩] ⟨z, hz⟩ : Fin 2 → _) b : Fin 3 → _) y : Fin 4 → _) g) := by
        rw [In', tr_ex]
        refine exists_congr fun b => ?_
        rw [tr_and, tr_ex]
        refine and_congr Iff.rfl (exists_congr fun y => ?_)
        rw [tr_and, tr_ex]
        refine and_congr (s1 ⟨z, hz⟩ b y) (exists_congr fun g => ?_)
        rw [tr_and]
        exact Iff.rfl
      constructor
      · rintro ⟨hz, k⟩
        obtain ⟨b, hb, y, rfl, g, h1, h2⟩ := (main hz).mp k
        obtain ⟨c, hc, ec⟩ := Ordinal.mem_toZFSet_iff.mp hb
        have eg : g.1 = graph φ N c := (s2 _ b y g ec.symm).mp h1
        have ey : y.1 = val φ N c := (s3 _ b y g ec.symm (eg ▸ graph_right φ N c)).mp h2
        exact ⟨c, hc, by rw [ec, ← ey]⟩
      · rintro ⟨b, hb, rfl⟩
        have g2 := ih b hb
        have b2 : b < ω * b + 2 := (le_omega_mul b).trans_lt (lt_add_of_pos_right _ two_pos)
        have v3 := val_step g2 b2
        have b3 : b.toZFSet ∈ Lev (cls N) (Order.succ (ω * b + 2)) := (ord_mem _ _).mpr (b2.trans (Order.lt_succ _))
        have p5 := lev_pair b3 v3
        have five : Order.succ (Order.succ (Order.succ (ω * b + 2))) = ω * b + (5 : ℕ) := by
          simp only [Order.succ_eq_add_one, add_assoc]; norm_num
        rw [five] at p5
        have G := lev_mono (V := cls N) (bnd b hb 2) (by exact_mod_cast g2)
        have E := lev_mono (V := cls N) (bnd b hb 5) p5
        have Y := right_mem t E
        have D := lev_mono (V := cls N) (bnd b hb 2) (by exact_mod_cast (ord_mem (V := cls N) _ _).mpr b2)
        refine ⟨E, (main E).mpr ⟨⟨_, D⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, ⟨_, Y⟩, rfl, ⟨_, G⟩, ?_, ?_⟩⟩
        · exact (s2 _ _ _ _ rfl).mpr rfl
        · exact (s3 _ _ _ _ rfl (graph_right φ N b)).mpr rfl
    exact this ▸ hy

/-- **T d is an element of level ω·d + 3.** -/
theorem hier_mem (d : Ordinal.{u}) : val φ N d ∈ Lev (cls N) (ω * d + 3) := by
  have := val_step (graph_mem φ N d) ((le_omega_mul d).trans_lt (lt_add_of_pos_right _ two_pos))
  have e : Order.succ (ω * d + 2) = ω * d + 3 := by
    rw [Order.succ_eq_add_one, add_assoc]; norm_num
  rwa [e] at this

/-- **Every set of ordinals that is definable over (d, <, T, N) is an element of level ω·d + 3.** χ is any formula, v its
parameters below d. -/
theorem definable_mem (d : Ordinal.{u}) {n : ℕ} (χ : Lset.BoundedFormula Empty (n+1)) (v : Fin n → Iio d) :
    os d {x | ∃ h : x < d, SatBelow (fun x y => x ∈ hier φ N y) (fun x => hier φ N x ∈ N) d χ (Fin.snoc v ⟨x, h⟩)} ∈
      Lev (cls N) (ω * d + 3) := by
  have t := lev_transitive (V := cls N) (ω * d + 2)
  have lt : d < ω * d + 2 := (le_omega_mul d).trans_lt (lt_add_of_pos_right _ two_pos)
  have e3 : ω * d + 3 = Order.succ (ω * d + 2) := by
    rw [Order.succ_eq_add_one, add_assoc]; norm_num
  let p : Fin (n+2) → Lev (cls N) (ω * d + 2) := Fin.cons ⟨_, graph_mem φ N d⟩ (Fin.cons ⟨_, (ord_mem _ _).mpr lt⟩
    fun i => ⟨(v i).1.toZFSet, (ord_mem _ _).mpr ((v i).2.trans lt)⟩)
  let ρ : Fin (n+1) → Fin (n+3) := Fin.snoc (fun i : Fin n => (i.succ.succ).castSucc) (Fin.last (n+2))
  let ψ := (exists_translation.{u} φ (n+1) χ (n+3) ρ (0 : Fin (n+2)).castSucc (1 : Fin (n+2)).castSucc).choose
  have key (x : Iio d) (hx : x.1.toZFSet ∈ Lev (cls N) (ω * d + 2)) :=
    (exists_translation.{u} φ (n+1) χ (n+3) ρ (0 : Fin (n+2)).castSucc (1 : Fin (n+2)).castSucc).choose_spec N t
      (Fin.snoc p ⟨_, hx⟩ : Fin (n+3) → _) d (by rw [Fin.snoc_castSucc]; rfl)
      (by rw [Fin.snoc_castSucc]; exact graph_right φ N d) (Fin.snoc v x)
      (by
        intro i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp only [ρ, Fin.snoc_last]
        · simp only [ρ, Fin.snoc_castSucc]; rfl)
  rw [e3]
  obtain ⟨y, hy, e⟩ := lev_cut (V := cls N) (a := ω * d + 2)
    (and' (mem' (Fin.last (n+2)) (1 : Fin (n+2)).castSucc) ψ : F (n+3)) p
  have : y = os d {x | ∃ h : x < d, SatBelow (fun x y => x ∈ hier φ N y) (fun x => hier φ N x ∈ N) d χ
      (Fin.snoc v ⟨x, h⟩)} := by
    ext z
    rw [e, mem_os]
    constructor
    · rintro ⟨hz, k⟩
      rw [In', tr_and, tr_mem, Fin.snoc_last, Fin.snoc_castSucc] at k
      obtain ⟨x, hx, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show z ∈ d.toZFSet from k.1)
      exact ⟨x, hx, ⟨hx, (key ⟨x, hx⟩ hz).mp k.2⟩, rfl⟩
    · rintro ⟨x, hx, ⟨_, k⟩, rfl⟩
      have hz := (ord_mem (V := cls N) (ω * d + 2) x).mpr (hx.trans lt)
      refine ⟨hz, ?_⟩
      rw [In', tr_and, tr_mem, Fin.snoc_last, Fin.snoc_castSucc]
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hx, (key ⟨x, hx⟩ hz).mpr k⟩
  exact this ▸ hy

end Hier
end Rel
end LogicUnity.CrossRepo.MainCoitPart
