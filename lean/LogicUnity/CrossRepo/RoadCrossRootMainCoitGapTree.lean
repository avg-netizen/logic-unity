import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapHul

/-!
# Good points

A node at ξ < κ is a p ∈ L_m[V] such that the hull `Hl U m ξ p` has no ordinal in [ξ, κ). For a set R and nodes p, p' at ξ, `Dn` says: p is in the hull of p', and some R' in the hull of p' has the same pairs of ordinals < ξ as R.
ρ is the set of ranks that `exists_rnk` gives for `Dn`; a node without a rank is good.
* `good_step`: **a good node p at ξ and a set R ∈ L_m[V] have a good p' with `Dn`.** So for countably many R there is a sequence of good nodes.
* `good_ae`: **each p ∈ L_m[V] is good at almost all ξ.** Otherwise p has a rank o(ξ) at almost all ξ, by a set R_ξ; the R_ξ can be chosen in L[V], so they are the parts of one R, and the pair of p and R has a smaller rank at almost all ξ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal Filter
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff Full)
open Sam (Sp fam SmL sp_elm sp_card)
open Dis Mix Bnd
open Mny (kap_lim om_kap exists_enum fn mem_fn)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Gap

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) (m : Ordinal.{u})

/-- The hull at x = ξ has no ordinal in [ξ, κ). -/
def Cls (x p : ZFSet.{u}) : Prop := ∀ a ∈ (typeLT Ω).toZFSet, HR U m x p a → a ∈ x

/-- The step from (x, p) to (x, p') for R. -/
def Dn (n R n' : ZFSet.{u}) : Prop := ∃ x ∈ (typeLT Ω).toZFSet, ∃ p ∈ lz (fam U) m, ∃ p' ∈ lz (fam U) m, n = ZFSet.pair x p ∧ n' = ZFSet.pair x p' ∧ HR U m x p' p ∧ Cls U m x p' ∧
  ∃ R' ∈ lz (fam U) m, HR U m x p' R' ∧ ∀ a ∈ x, ∀ b ∈ x, ZFSet.pair a b ∈ R ↔ ZFSet.pair a b ∈ R'

/-- p is a good node at ξ, for the ranks ρ. -/
structure Gd (ρ : ZFSet.{u}) (ξ : Ordinal.{u}) (p : ZFSet.{u}) : Prop where
  pt : Pt Ω ξ
  mem : p ∈ Lev (fam U) m
  cl : ∀ a < typeLT Ω, a.toZFSet ∈ Hl U m ξ p → a < ξ
  no : ∀ o, ZFSet.pair (ZFSet.pair ξ.toZFSet p) o ∉ ρ

variable {m} (lm : LongC (typeLT Ω) m) (κm : typeLT Ω < m)
include lm κm

theorem ev_cls : Ev (fam U) 2 fun v => Cls U m (v 0) (v 1) := by
  have h := ev_hr U lm κm
  unfold Cls
  evt

theorem ev_dn : Ev (fam U) 3 fun v => Dn U m (v 0) (v 1) (v 2) := by
  have h := ev_hr U lm κm
  have h' := ev_cls U lm κm
  unfold Dn
  evt
  · refine h.sub3 ?_ ?_ ?_ <;> evt
  · refine h'.sub2 ?_ ?_ <;> evt
  · refine h.sub3 ?_ ?_ ?_ <;> evt

omit lm κm in
theorem cls_iff {ξ : Ordinal.{u}} (h : Pt Ω ξ) {p : ZFSet.{u}} (hp : p ∈ Lev (fam U) m) : Cls U m ξ.toZFSet p ↔ ∀ a < typeLT Ω, a.toZFSet ∈ Hl U m ξ p → a < ξ := by
  constructor
  · exact fun k a ha hz => Ordinal.toZFSet_mem_toZFSet_iff.mp (k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha) ((hr_iff U m).mpr ⟨h, hp, hz⟩))
  · intro k a ha hz
    obtain ⟨a, ha', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (k a ha' ((hr_iff U m).mp hz).2.2)

omit lm κm in
theorem dn_iff {ξ : Ordinal.{u}} (h : Pt Ω ξ) {p R n' : ZFSet.{u}} (hp : p ∈ Lev (fam U) m) : Dn U m (ZFSet.pair ξ.toZFSet p) R n' ↔
    ∃ p' ∈ Lev (fam U) m, n' = ZFSet.pair ξ.toZFSet p' ∧ p ∈ Hl U m ξ p' ∧ (∀ a < typeLT Ω, a.toZFSet ∈ Hl U m ξ p' → a < ξ) ∧
      ∃ R' ∈ Hl U m ξ p', ∀ a < ξ, ∀ b < ξ, ZFSet.pair a.toZFSet b.toZFSet ∈ R ↔ ZFSet.pair a.toZFSet b.toZFSet ∈ R' := by
  constructor
  · rintro ⟨x, hx, p0, hp0, p', hp', e, e', h1, h2, R', -, h3, h4⟩
    obtain ⟨rfl, rfl⟩ := pair_iff.mp e
    have hp' := (mem_lz _ _).mp hp'
    exact ⟨p', hp', e', ((hr_iff U m).mp h1).2.2, (cls_iff U h hp').mp h2, R', ((hr_iff U m).mp h3).2.2, fun a ha b hb =>
      h4 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha) _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)⟩
  · rintro ⟨p', hp', e', h1, h2, R', h3, h4⟩
    refine ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr h.2.2, p, (mem_lz _ _).mpr hp, p', (mem_lz _ _).mpr hp', rfl, e', (hr_iff U m).mpr ⟨h, hp', h1⟩, (cls_iff U h hp').mpr h2, R', (mem_lz _ _).mpr ?_, (hr_iff U m).mpr ⟨h, hp', h3⟩, fun a ha b hb => ?_⟩
    · obtain ⟨_, _, _, k⟩ := h3; exact k.1
    · obtain ⟨a, ha', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      obtain ⟨b, hb', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
      exact h4 a ha' b hb'

/-- What is needed of the set of ranks. -/
structure Rnk (X ρ : ZFSet.{u}) (β : Ordinal.{u}) : Prop where
  inX : InL (fam U) X
  mX : ∀ x p, ZFSet.pair x p ∈ X ↔ x ∈ (typeLT Ω).toZFSet ∧ p ∈ lz (fam U) m
  inl : InL (fam U) ρ
  rk : Rkg (Dn U m) X (lz (fam U) m) β.toZFSet ρ
  max : ∀ x ∈ X, (∀ o, ZFSet.pair x o ∉ ρ) → ∀ r ∈ lz (fam U) m, ∃ x' ∈ X, Dn U m x r x' ∧ ∀ o, ZFSet.pair x' o ∉ ρ

theorem exists_ranks : ∃ X ρ β, Rnk U (m := m) X ρ β := by
  obtain ⟨X, h1, h2, -⟩ := Ev.graph (V := fam U) (P := fun _ _ => (∅ : ZFSet.{u}) = ∅) (by
    have : InL (fam U) (∅ : ZFSet.{u}) := by simpa using inl_ord (V := fam U) (0 : Ordinal.{u})
    evt) (inl_ord (typeLT Ω)) (inl_lz m)
  obtain ⟨ρ, β, h3, h4, h5⟩ := exists_rnk (ev_dn U lm κm) h1 (inl_lz (V := fam U) m)
  exact ⟨X, ρ, β, h1, fun x p => (h2 x p).trans (by simp), h3, h4, h5⟩

variable {X ρ : ZFSet.{u}} {β : Ordinal.{u}} (K : Rnk U (m := m) X ρ β)
include K

omit lm κm in
/-- **The next good node.** -/
theorem good_step {ξ : Ordinal.{u}} {p R : ZFSet.{u}} (g : Gd U m ρ ξ p) (hR : R ∈ Lev (fam U) m) : ∃ p', Gd U m ρ ξ p' ∧ p ∈ Hl U m ξ p' ∧
    ∃ R' ∈ Hl U m ξ p', ∀ a < ξ, ∀ b < ξ, ZFSet.pair a.toZFSet b.toZFSet ∈ R ↔ ZFSet.pair a.toZFSet b.toZFSet ∈ R' := by
  obtain ⟨n', -, d, no⟩ := K.max _ ((K.mX _ _).mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr g.pt.2.2, (mem_lz _ _).mpr g.mem⟩) g.no R ((mem_lz _ _).mpr hR)
  obtain ⟨p', hp', rfl, h1, h2, h3⟩ := (dn_iff U g.pt g.mem).mp d
  exact ⟨p', ⟨g.pt, hp', h2, no⟩, h1, h3⟩

omit K lm κm in
theorem mem_fam {y : ZFSet.{u}} : y ∈ fam U ↔ y ⊆ (typeLT Ω).toZFSet ∧ ∀ᶠ x in (U.U : Filter Ω), (place x).toZFSet ∈ y := Iff.rfl

omit K lm κm in
theorem place_lt' (x : Ω) : place x < typeLT Ω := typein_lt_type _ x

omit K lm κm in
theorem pt_ae : ∀ᶠ x in (U.U : Filter Ω), Pt Ω (place x) := by
  filter_upwards [closure_ae U (fam U) 0 ∅] with x h; exact ⟨h.1, h.2.1, place_lt' x⟩

omit K lm κm in
theorem cl_ae (p : ZFSet.{u}) : ∀ᶠ x in (U.U : Filter Ω), ∀ a < typeLT Ω, a.toZFSet ∈ Hl U m (place x) p → a < place x := by
  filter_upwards [closure_ae U (fam U) m p] with x h a ha hz
  have := h.2.2 _ hz (by rwa [Ordinal.rank_toZFSet])
  rwa [Ordinal.rank_toZFSet] at this

variable (μm : plus (fam U) (typeLT Ω) ≤ m)
include μm

omit lm κm K in
/-- Sets of pairs of ordinals < κ. -/
theorem small_m {R : ZFSet.{u}} (h : InL (fam U) R) (sub : ∀ w ∈ R, ∃ a ∈ (typeLT Ω).toZFSet, ∃ b ∈ (typeLT Ω).toZFSet, w = ZFSet.pair a b) : R ∈ Lev (fam U) m := by
  have hc := fam_closed U
  obtain ⟨E, h⟩ := h
  obtain ⟨d, h1, h2⟩ := small_plus (fam_topd U) hc h fun z hz => by
    obtain ⟨a, ha, b, hb, rfl⟩ := sub z hz
    obtain ⟨a, ha', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨b, hb', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    exact pair_lim hc.limit ((ord_mem _ _).mpr ha') ((ord_mem _ _).mpr hb')
  exact lev_mono (h1.le.trans μm) h2

omit lm κm K in
theorem small_m' {y : ZFSet.{u}} (h : InL (fam U) y) (sub : y ⊆ (typeLT Ω).toZFSet) : y ∈ Lev (fam U) m := by
  obtain ⟨E, h⟩ := h; exact lev_mono μm (small_sub (fam_topd U) (fam_closed U) h sub)

/-- **A smaller rank**, almost everywhere. -/
theorem good_desc {p : ZFSet.{u}} (hp : p ∈ Lev (fam U) m) {o : Ω → Ordinal.{u}} (h : ∀ᶠ x in (U.U : Filter Ω), ZFSet.pair (ZFSet.pair (place x).toZFSet p) (o x).toZFSet ∈ ρ) :
    ∃ p' ∈ Lev (fam U) m, ∃ o' : Ω → Ordinal.{u}, (∀ᶠ x in (U.U : Filter Ω), ZFSet.pair (ZFSet.pair (place x).toZFSet p') (o' x).toZFSet ∈ ρ) ∧ ∀ᶠ x in (U.U : Filter Ω), o' x < o x := by
  have hc := fam_closed U
  have Lκ := kap_lim U
  have Lm := lim_m lm κm
  have iρ := K.inl
  have iX := K.inX
  have dD := ev_dn U lm κm
  obtain ⟨E, s, hs, s1, s2⟩ := exists_enum U (pos_of_gt κm)
  have is := inl_lev hs
  have os {a : Ordinal.{u}} (h : a < typeLT Ω) : a.toZFSet ∈ (typeLT Ω).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr h
  have fs {a : Ordinal.{u}} {r : ZFSet.{u}} (h : ZFSet.pair a.toZFSet r ∈ fn s (typeLT Ω)) : r = s a := by
    obtain ⟨j, -, e⟩ := mem_fn.mp h
    obtain ⟨e1, e2⟩ := pair_iff.mp e
    rw [e2, Ordinal.toZFSet_injective e1]
  have ip := inl_lev hp
  -- R works at x, for the least rank of (x, p)
  let Wk (x R : ZFSet.{u}) : Prop := ∃ o ∈ β.toZFSet, ZFSet.pair (ZFSet.pair x p) o ∈ ρ ∧ (∀ o' ∈ o, ZFSet.pair (ZFSet.pair x p) o' ∉ ρ) ∧ ∀ n' ∈ X, Dn U m (ZFSet.pair x p) R n' → ∃ o' ∈ o, ZFSet.pair n' o' ∈ ρ
  have dW : Ev (fam U) 2 fun v => Wk (v 0) (v 1) := by
    refine Ev.bex (Q := fun _ _ => _) ?_ ?_ <;> evw dD
  let W0 (x a : ZFSet.{u}) : Prop := ∃ R ∈ lz (fam U) m, ZFSet.pair a R ∈ fn s (typeLT Ω) ∧ Wk x R
  have dW0 : Ev (fam U) 2 fun v => W0 (v 0) (v 1) := by
    refine Ev.bex (Q := fun _ _ => _) ?_ ?_ <;> evw dW
  let Z (x a : ZFSet.{u}) : Prop := W0 x a ∧ ∀ a' ∈ a, ¬ W0 x a'
  have dZ : Ev (fam U) 2 fun v => Z (v 0) (v 1) := by
    refine Ev.and dW0 ?_
    evw dW0
  let Pr (b c x : ZFSet.{u}) : Prop := ∃ a ∈ (typeLT Ω).toZFSet, Z x a ∧ ∃ r ∈ lz (fam U) m, ZFSet.pair a r ∈ fn s (typeLT Ω) ∧ ZFSet.pair b c ∈ r
  have dP : Ev (fam U) 3 fun v => Pr (v 0) (v 1) (v 2) := by
    refine Ev.bex (Q := fun _ _ => _) ?_ ?_ <;> evw dZ
  obtain ⟨R, iR, eR, fR⟩ := Ev.graph (V := fam U) (P := fun b c => ∃ y ∈ lz (fam U) m, y ∈ fam U ∧ ∀ x ∈ (typeLT Ω).toZFSet, x ∈ y ↔ Pr b c x) (by
    evw dP) (inl_ord (typeLT Ω)) (inl_ord (typeLT Ω))
  have hR : R ∈ Lev (fam U) m := small_m U μm iR fR
  -- some set works, almost everywhere
  have ex : ∀ᶠ x in (U.U : Filter Ω), ∃ a : Ordinal.{u}, a < typeLT Ω ∧ Z (place x).toZFSet a.toZFSet := by
    filter_upwards [h, pt_ae U] with x h1 pt
    obtain ⟨o0, h2, h3⟩ := wellFounded_lt.has_min {o : Ordinal.{u} | ZFSet.pair (ZFSet.pair (place x).toZFSet p) o.toZFSet ∈ ρ} ⟨_, h1⟩
    obtain ⟨n, -, o', ho', e, r, hr, k⟩ := K.rk _ h2
    obtain ⟨e1, e2⟩ := pair_iff.mp e
    subst e1 e2
    obtain ⟨r0, ir, er⟩ := Ev.sep (V := fam U) (P := fun w => ∃ a ∈ (place x).toZFSet, ∃ b ∈ (place x).toZFSet, w = ZFSet.pair a b) (by evt) ((inl_lz m).up hr)
    have up {a} (h : a ∈ (place x).toZFSet) : a ∈ (typeLT Ω).toZFSet := ord_sub pt.2.2.le h
    have hr0 : r0 ∈ Lev (fam U) m := small_m U μm ir fun w hw => by
      obtain ⟨-, a, ha, b, hb, e⟩ := (er w).mp hw; exact ⟨a, up ha, b, up hb, e⟩
    have rr0 : r0.rank < typeLT Ω := by
      refine lt_of_le_of_lt (ZFSet.rank_le_iff.mpr fun {w} hw => ?_) pt.2.2
      obtain ⟨-, a, ha, b, hb, rfl⟩ := (er w).mp hw
      exact pair_rank pt.2.1 (rank_mem_ord ha) (rank_mem_ord hb)
    obtain ⟨a, ha, rfl⟩ := s2 r0 hr0 rr0
    have w0 : W0 (place x).toZFSet a.toZFSet := by
      refine ⟨s a, (mem_lz _ _).mpr hr0, mem_fn.mpr ⟨a, ha, rfl⟩, _, ho', h2, fun o1 ho1 h4 => ?_, fun n' hn' d => k n' hn' ?_⟩
      · obtain ⟨o1, ho1', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ho1
        exact h3 o1 h4 ho1'
      · obtain ⟨p', q1, q2, q3, q4, R', q5, q6⟩ := (dn_iff U pt hp).mp d
        refine (dn_iff U pt hp).mpr ⟨p', q1, q2, q3, q4, R', q5, fun a ha b hb => ?_⟩
        rw [← q6 a ha b hb, er]
        exact (and_iff_left ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr ha, _, Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, rfl⟩).symm
    obtain ⟨a0, ⟨l0, h5⟩, h6⟩ := wellFounded_lt.has_min {a : Ordinal.{u} | a < typeLT Ω ∧ W0 (place x).toZFSet a.toZFSet} ⟨a, ha, w0⟩
    refine ⟨a0, l0, h5, fun a' ha' h7 => ?_⟩
    obtain ⟨a', ha'', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha'
    exact h6 a' ⟨ha''.trans l0, h7⟩ ha''
  haveI : Nonempty Ordinal.{u} := ⟨0⟩
  obtain ⟨α, hα⟩ := ex.choice
  have uni {x : ZFSet.{u}} {a a' : Ordinal.{u}} (h1 : Z x a.toZFSet) (h2 : Z x a'.toZFSet) : a = a' := by
    rcases lt_trichotomy a a' with l | l | l
    · exact absurd h1.1 (h2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l))
    · exact l
    · exact absurd h2.1 (h1.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l))
  have prI {b c : ZFSet.{u}} {x : Ω} (h : α x < typeLT Ω ∧ Z (place x).toZFSet (α x).toZFSet) : Pr b c (place x).toZFSet ↔ ZFSet.pair b c ∈ s (α x) := by
    constructor
    · rintro ⟨a, ha, h1, r, hr, h2, h3⟩
      obtain ⟨a, ha', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      rw [fs h2, uni h1 h.2] at h3; exact h3
    · exact fun k => ⟨_, os h.1, h.2, s (α x), (mem_lz _ _).mpr (s1 _).1, mem_fn.mpr ⟨_, h.1, rfl⟩, k⟩
  -- the sets are the parts of R
  have part (b c : Ω) : ∀ᶠ x in (U.U : Filter Ω), ZFSet.pair (place b).toZFSet (place c).toZFSet ∈ R ↔ ZFSet.pair (place b).toZFSet (place c).toZFSet ∈ s (α x) := by
    by_cases k : ZFSet.pair (place b).toZFSet (place c).toZFSet ∈ R
    · obtain ⟨-, -, y, -, hy, ey⟩ := (eR _ _).mp k
      filter_upwards [hy.2, hα] with x h1 h2
      exact iff_of_true k ((prI h2).mp ((ey _ (os (place_lt' x))).mp h1))
    · obtain ⟨y, iy, ey⟩ := Ev.sep (V := fam U) (P := fun x => Pr (place b).toZFSet (place c).toZFSet x) (by refine dP.sub3 ?_ ?_ ?_ <;> evt) (inl_ord (typeLT Ω))
      have yκ : y ⊆ (typeLT Ω).toZFSet := fun x hx => ((ey x).mp hx).1
      have ny : ¬ ∀ᶠ x in (U.U : Filter Ω), (place x).toZFSet ∈ y := fun h1 => k ((eR _ _).mpr ⟨os (place_lt' b), os (place_lt' c), y, (mem_lz _ _).mpr (small_m' U μm iy yκ), ⟨yκ, h1⟩, fun x hx => (ey x).trans (and_iff_right hx)⟩)
      filter_upwards [Ultrafilter.eventually_not.mpr ny, hα] with x h1 h2
      exact iff_of_false k fun h3 => h1 ((ey _).mpr ⟨os (place_lt' x), (prI h2).mpr h3⟩)
  have part' := diag' U fun b => diag' U fun c => part b c
  have hp' : ZFSet.pair p R ∈ Lev (fam U) m := pair_lim Lm hp hR
  have last : ∀ᶠ x in (U.U : Filter Ω), ∃ o' : Ordinal.{u}, ZFSet.pair (ZFSet.pair (place x).toZFSet (ZFSet.pair p R)) o'.toZFSet ∈ ρ ∧ o' < o x := by
    filter_upwards [part', hα, pt_ae U, cl_ae U (m := m) (ZFSet.pair p R), h] with x h1 h2 pt h3 h4
    obtain ⟨⟨R1, -, k1, o1, ho1, k2, k3, k4⟩, -⟩ := h2.2
    rw [fs k1] at k4
    obtain ⟨o1, ho1', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ho1
    obtain ⟨q1, q2⟩ := elm_pair Lm (hl_elm U lm κm (place x) (ZFSet.pair p R)) hp hR (hl_par U hp')
    obtain ⟨o2, ho2, k5⟩ := k4 (ZFSet.pair (place x).toZFSet (ZFSet.pair p R)) ((K.mX _ _).mpr ⟨os (place_lt' x), (mem_lz _ _).mpr hp'⟩) ((dn_iff U pt hp).mpr ⟨_, hp', rfl, q1, h3, R, q2, fun a ha b hb => by
      obtain ⟨a, rfl⟩ := place_onto (A := Ω) (ha.trans (place_lt' x))
      obtain ⟨b, rfl⟩ := place_onto (A := Ω) (hb.trans (place_lt' x))
      exact (h1 a (place_lt.mp ha) b (place_lt.mp hb)).symm⟩)
    obtain ⟨o2, ho2', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ho2
    refine ⟨o2, k5, ho2'.trans_le (not_lt.mp fun l => ?_)⟩
    exact k3 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) h4
  obtain ⟨o', ho'⟩ := last.choice
  exact ⟨_, hp', o', ho'.mono fun x h => h.1, ho'.mono fun x h => h.2⟩

/-- **Each p is good at almost all ξ.** -/
theorem good_ae {p : ZFSet.{u}} (hp : p ∈ Lev (fam U) m) : ∀ᶠ x in (U.U : Filter Ω), Gd U m ρ (place x) p := by
  have key : ∀ᶠ x in (U.U : Filter Ω), ¬ ∃ o : Ordinal.{u}, ZFSet.pair (ZFSet.pair (place x).toZFSet p) o.toZFSet ∈ ρ := by
    refine Ultrafilter.eventually_not.mpr fun h => ?_
    let T := {q : ZFSet.{u} × (Ω → Ordinal.{u}) // q.1 ∈ Lev (fam U) m ∧ ∀ᶠ x in (U.U : Filter Ω), ZFSet.pair (ZFSet.pair (place x).toZFSet q.1) (q.2 x).toZFSet ∈ ρ}
    have st (q : T) : ∃ q' : T, ∀ᶠ x in (U.U : Filter Ω), q'.1.2 x < q.1.2 x := by
      obtain ⟨p', h1, o', h2, h3⟩ := good_desc U lm κm K μm q.2.1 q.2.2
      exact ⟨⟨(p', o'), h1, h2⟩, h3⟩
    choose f hf using st
    haveI : Nonempty Ordinal.{u} := ⟨0⟩
    obtain ⟨o, ho⟩ := h.choice
    let s : ℕ → T := fun n => f^[n] ⟨(p, o), hp, ho⟩
    have hs (n) : ∀ᶠ x in (U.U : Filter Ω), (s (n+1)).1.2 x < (s n).1.2 x := by
      have : s (n+1) = f (s n) := Function.iterate_succ_apply' _ _ _
      rw [this]; exact hf _
    obtain ⟨x, hx⟩ := (evn U hs).exists
    exact (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt (α := Ordinal.{u}))).false ⟨fun n => (s n).1.2 x, hx⟩
  filter_upwards [key, pt_ae U, cl_ae U p] with x h1 h2 h3
  refine ⟨h2, hp, h3, fun o k => ?_⟩
  obtain ⟨_, -, o', ho', e, -⟩ := K.rk _ k
  obtain ⟨-, rfl⟩ := pair_iff.mp e
  obtain ⟨a, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ho'
  exact h1 ⟨a, k⟩

end Main
end Gap
end LogicUnity.CrossRepo.MainCoitPart
