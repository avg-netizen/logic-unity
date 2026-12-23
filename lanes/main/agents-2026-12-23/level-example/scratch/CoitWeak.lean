import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeakDef
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeakSize
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitWf
import LogicUnity.CrossRepo.RoadCrossRootMainStageThreeIter

/-!
# A normal measure of L_δ[V] from a filter game

The first player gives at step a the subsets of κ and the functions κ → κ in L_a[V_a], where V_a is what the earlier answers have
decided. An answer decides them, so L_a[V] = L_a[V_a] for the union V of all answers (`lev_stage`): V grows, and what is decided stays.

* `exists_play`: if δ is a limit, each a < δ has at most |κ| elements, and `Answers κ δ`, then there is V with `NormalAt V κ δ`, the
  union of an increasing sequence of answers.
* `exists_level`: if also δ is ample and has uncountable cofinality, then the iterates of (L_δ[V], ∈, V) along all well-orders are
  well-founded. The cofinality is used for this only: countably many sets in V are in one answer.
* `level_iterate`: so the conclusion of `set_iterate` holds for this V.
* `exists_ample_cof`: above each ordinal below κ⁺ there is an ample δ < κ⁺ of cofinality ω₁, for κ ≥ ω₁.
* `exists_level_card`: the statement for a cardinal κ, with the game for all lengths below κ⁺.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal
open MainCoit (Stage clubs)
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A}

/-- The subset of Ω for a subset of κ. -/
def tr (c : A) (y : ZFSet.{u}) : Set (Iio c) := {x | (place x.1).toZFSet ∈ y}

/-- The subsets of κ in one of the filters. -/
def fam (c : A) (S : Set (Filter (Iio c))) : Set ZFSet.{u} := {y | y ⊆ (place c).toZFSet ∧ ∃ G ∈ S, tr c y ∈ G}

theorem tr_oim (X : Set (Iio c)) : tr c (os (place c) (im c X)) = X := oim_inj (of_sub (os_sub X))

theorem mem_fam {S : Set (Filter (Iio c))} (X : Set (Iio c)) : os (place c) (im c X) ∈ fam c S ↔ ∃ G ∈ S, X ∈ G := by
  rw [fam, mem_setOf_eq, tr_oim]; exact and_iff_right (os_sub X)

/-- The strategy: the sets and functions of the level over what is decided. -/
def levStrat (c : A) : Strat (Iio c) := fun a h => (setsIn c (fam c (range h)) a, funsIn c (fam c (range h)) a)

variable {δ : Ordinal.{u}} {G : Ordinal.{u} → Filter (Iio c)}

theorem Decides.neBot {X : Set (Set (Iio c))} {Y : Set (Iio c → Iio c)} {K : Filter (Iio c)} (h : Decides K X Y) : K.NeBot := by
  refine Filter.neBot_iff.mpr fun e => ?_
  obtain ⟨x, hx⟩ := h.common (fun _ => ∅) fun _ => e ▸ Filter.mem_bot
  exact mem_iInter.mp hx 0

/-- **What is decided stays**: the level of the union is the level over the earlier answers. -/
theorem lev_stage (mono : ∀ a b, a ≤ b → b < δ → G b ≤ G a)
    (dec : ∀ a < δ, Decides (G a) (levStrat c a fun b => G b).1 (levStrat c a fun b => G b).2) (a : Ordinal.{u}) (ha : a ≤ δ) :
    Lev (fam c (G '' Iio δ)) a = Lev (fam c (range fun b : Iio a => G b)) a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    refine Page.lev_congr a fun b hb y hy => ⟨fun ⟨s, K, ⟨d, hd, e⟩, m⟩ => ⟨s, G b, ⟨⟨b, hb⟩, rfl⟩, ?_⟩,
      fun ⟨s, K, ⟨⟨d, hd⟩, e⟩, m⟩ => ⟨s, K, ⟨d, hd.trans_le ha, e⟩, m⟩⟩
    have hbδ : b < δ := hb.trans_le ha
    rw [ih b hb hbδ.le] at hy
    refine ((dec b hbδ).ultra (tr c y) ?_).resolve_right fun no => ?_
    · have : os (place c) (im c (tr c y)) ∈ Lev (fam c (range fun d : Iio b => G d)) b := by
        rw [tr, of_sub s]; exact hy
      exact this
    · subst e
      have hm : max b d < δ := max_lt hbδ hd
      have := (dec _ hm).neBot
      have h1 := mono _ _ (le_max_left b d) hm no
      have h2 := mono _ _ (le_max_right b d) hm m
      obtain ⟨x, p, q⟩ := (G (max b d)).nonempty_of_mem (Filter.inter_mem h1 h2)
      exact p q

theorem infinite_of (h : Decides (G 0) (levStrat c 0 fun b => G b).1 (levStrat c 0 fun b => G b).2) : Infinite (Iio c) := by
  have := h.neBot
  have ne : Nonempty (Iio c) := (G 0).nonempty_of_neBot
  have : NoMaxOrder (Iio c) := ⟨fun a => (G 0).nonempty_of_mem (h.tail a)⟩
  exact NoMaxOrder.infinite

/-- **A play in which the answers are as required gives a normal measure of L_δ[V].** -/
theorem normalAt_play (hδ : Order.IsSuccLimit δ) (mono : ∀ a b, a ≤ b → b < δ → G b ≤ G a)
    (dec : ∀ a < δ, Decides (G a) (levStrat c a fun b => G b).1 (levStrat c a fun b => G b).2) :
    NormalAt (fam c (G '' Iio δ)) (place c) δ := by
  have pos : 0 < δ := hδ.bot_lt
  have at' {y : ZFSet.{u}} (hy : y ∈ Lev (fam c (G '' Iio δ)) δ) : ∃ a < δ, ∀ b, a ≤ b → b < δ →
      y ∈ Lev (fam c (range fun d : Iio b => G d)) b := by
    obtain ⟨b, hb, m⟩ := mem_lev.mp hy
    refine ⟨Order.succ b, hδ.succ_lt hb, fun d hd h => ?_⟩
    rw [← lev_stage mono dec d h.le]
    exact mem_lev.mpr ⟨b, (Order.lt_succ b).trans_le hd, m⟩
  refine ⟨fun x h => h.1, fun ⟨_, K, ⟨a, ha, e⟩, m⟩ => ?_, fun x _ y _ hx hy => ?_, fun x hx s => ?_, fun a ha => ?_, fun F hF hf k => ?_⟩
  · have := (dec a ha).neBot
    subst e
    obtain ⟨x, hx⟩ := (G a).nonempty_of_mem m
    exact ZFSet.notMem_empty _ (show (place x.1).toZFSet ∈ (∅ : ZFSet.{u}) from hx)
  · obtain ⟨s, _, ⟨a, ha, rfl⟩, m⟩ := hx
    obtain ⟨s', _, ⟨b, hb, rfl⟩, m'⟩ := hy
    have hm : max a b < δ := max_lt ha hb
    refine ⟨fun z hz => s (ZFSet.mem_inter.mp hz).1, _, ⟨_, hm, rfl⟩, ?_⟩
    refine Filter.mem_of_superset (Filter.inter_mem (mono _ _ (le_max_left a b) hm m) (mono _ _ (le_max_right a b) hm m')) ?_
    exact fun z hz => show (place z.1).toZFSet ∈ x ∩ y from ZFSet.mem_inter.mpr hz
  · obtain ⟨a, ha, h⟩ := at' hx
    rw [← of_sub s, ← oim_compl, mem_fam, mem_fam]
    refine ((dec a ha).ultra (tr c x) ?_).imp (fun m => ⟨_, ⟨a, ha, rfl⟩, m⟩) fun m => ⟨_, ⟨a, ha, rfl⟩, m⟩
    have : os (place c) (im c (tr c x)) ∈ Lev (fam c (range fun d : Iio a => G d)) a := by
      rw [tr, of_sub s]; exact h a le_rfl ha
    exact this
  · obtain ⟨a, rfl⟩ := below ha
    rw [← oim_tail, mem_fam]
    exact ⟨_, ⟨0, pos, rfl⟩, (dec 0 pos).tail a⟩
  · obtain ⟨f, g⟩ := exists_gr hf
    rw [g.regr, mem_fam] at k
    obtain ⟨_, ⟨a, ha, rfl⟩, m⟩ := k
    obtain ⟨b, hb, h⟩ := at' hF
    have hm : max a b < δ := max_lt ha hb
    have gr : Gr F fun s => (fun x => f fun _ => x) (s 0) := g
    obtain ⟨y, hy⟩ := (dec _ hm).normal (fun x => f fun _ => x) ⟨F, h _ (le_max_right a b) hm, gr⟩ (mono _ _ (le_max_left a b) hm m)
    exact ⟨_, place_lt.mpr y.2, by rw [g.fiber, mem_fam]; exact ⟨_, ⟨_, hm, rfl⟩, hy⟩⟩

/-- **V from the game**, for each limit δ whose elements have at most |κ| elements. -/
theorem exists_play (hδ : Order.IsSuccLimit δ) (small : ∀ a < δ, a.card ≤ #(Iio c)) [Infinite (Iio c)] (hyp : Answers (Iio c) δ) :
    ∃ G : Ordinal.{u} → Filter (Iio c), (∀ a b, a ≤ b → b < δ → G b ≤ G a) ∧
      (∀ a < δ, Decides (G a) (levStrat c a fun b => G b).1 (levStrat c a fun b => G b).2) ∧
      NormalAt (fam c (G '' Iio δ)) (place c) δ := by
  obtain ⟨G, mono, dec⟩ := hyp (levStrat c) fun a ha h => ⟨sets_small _ a (small a ha), funs_small _ a (small a ha)⟩
  exact ⟨G, mono, dec, normalAt_play hδ mono dec⟩

/-- **The level.** Ω is the part of A below c, with type κ; δ is the type of A. -/
theorem exists_level (hE : Ample (typeLT A)) (small : ∀ a < typeLT A, a.card ≤ #(Iio c)) (inf : ℵ₀ ≤ #(Iio c))
    (cof : ℵ₀ < (typeLT A).cof) (hyp : Answers (Iio c) (typeLT A)) :
    ∃ V : Set ZFSet.{u}, ∃ H : NormalAt V (place c) (typeLT A),
      ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], WellFounded (SIter.mem hE H I) := by
  have := infinite_iff.mpr inf
  obtain ⟨G, mono, dec, H⟩ := exists_play (hE.closed (pos_type c)).limit small hyp
  refine ⟨_, H, fun I _ _ => siter_wf_of_common hE H I fun S hS => ?_⟩
  choose Y h1 _ h3 using hS
  have h4 (n : ℕ) : ∃ a < typeLT A, Y n ∈ G a := by
    obtain ⟨_, ⟨a, ha, rfl⟩, m⟩ := (mem_fam (Y n)).mp (h3 n)
    exact ⟨a, ha, m⟩
  choose a ha hY using h4
  have hs : (⨆ n : ULift.{u} ℕ, a n.down) < typeLT A := iSup_lt_of_lt_cof (by simpa using cof) fun n => ha n.down
  have := (dec _ hs).common Y fun n => mono _ _ (Ordinal.le_iSup (fun n : ULift.{u} ℕ => a n.down) ⟨n⟩) hs (hY n)
  exact this.mono (iInter_mono h1)

/-- **The iterate**: the conclusion of `set_iterate`, for θ regular, uncountable and above the size of δ. -/
theorem level_iterate (hE : Ample (typeLT A)) (small : ∀ a < typeLT A, a.card ≤ #(Iio c)) (inf : ℵ₀ ≤ #(Iio c))
    (cof : ℵ₀ < (typeLT A).cof) (hyp : Answers (Iio c) (typeLT A)) :
    ∃ V : Set ZFSet.{u}, ∃ H : NormalAt V (place c) (typeLT A), ∀ θ : Cardinal.{u}, θ.IsRegular → ℵ₀ < θ → #A < θ →
      ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ θ.ord < E ∧
        ∃ e : SIter hE H (Stage θ) ≃ Lev (clubZ θ) E, IsoLev (Stage θ) θ E e := by
  obtain ⟨V, H, wf⟩ := exists_level hE small inf cof hyp
  exact ⟨V, H, fun θ r h hA => Page.iterate_delta hE H r h hA (wf _)⟩

end

/-! ### Ample ordinals of uncountable cofinality -/

/-- The least ample ordinals above a, one after the other. -/
noncomputable def amp (a x : Ordinal.{u}) : Ordinal.{u} := sInf {E | Ample E ∧ a < E ∧ ∀ y : Iio x, amp a y.1 < E}
termination_by x
decreasing_by exact y.2

/-- **There is an ample ordinal of cofinality ω₁** between any a < κ and κ, for regular κ > ω₁. -/
theorem exists_ample_cof {κ : Cardinal.{u}} (r : κ.IsRegular) (h : ℵ₁ < κ) {a : Ordinal.{u}} (ha : a < κ.ord) :
    ∃ E, a < E ∧ E < κ.ord ∧ Ample E ∧ E.cof = ℵ₁ := by
  have h0 : ℵ₀ < κ := aleph0_lt_aleph_one.trans h
  have key : ∀ x < κ.ord, amp a x < κ.ord ∧ Ample (amp a x) ∧ a < amp a x ∧ ∀ y : Iio x, amp a y.1 < amp a x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      obtain ⟨s, s1, s2⟩ := bound r hx (amp a) fun y hy => (ih y hy (hy.trans hx)).1
      obtain ⟨E, e1, e2, e3⟩ := exists_ample r h0 (max_lt ha s1)
      have m : E ∈ {E | Ample E ∧ a < E ∧ ∀ y : Iio x, amp a y.1 < E} :=
        ⟨e3, (le_max_left _ _).trans_lt e1, fun y => (s2 y.1 y.2).trans_lt ((le_max_right _ _).trans_lt e1)⟩
      have := csInf_mem (s := {E | Ample E ∧ a < E ∧ ∀ y : Iio x, amp a y.1 < E}) ⟨E, m⟩
      rw [amp]
      exact ⟨(csInf_le' m).trans_lt e2, this⟩
  have le (i : (ω₁ : Ordinal.{u}).ToType) : (ToType.mk.symm i).1 < κ.ord := by
    refine (ToType.mk.symm i).2.trans ?_
    rw [← ord_aleph]; exact ord_lt_ord.mpr h
  let f (i : (ω₁ : Ordinal.{u}).ToType) : Ordinal.{u} := amp a (ToType.mk.symm i).1
  have lim : Order.IsSuccLimit (ω₁ : Ordinal.{u}) := isSuccLimit_omega 1
  have sm : StrictMono f := fun i j l => (key _ (le j)).2.2.2 ⟨_, ToType.mk.symm.lt_iff_lt.mpr l⟩
  have nm : NoMaxOrder (ω₁ : Ordinal.{u}).ToType := ⟨fun i =>
    ⟨ToType.mk ⟨_, lim.succ_lt (ToType.mk.symm i).2⟩, by
      rw [← ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]; exact Order.lt_succ (ToType.mk.symm i).1⟩⟩
  have lt (i) : f i < ⨆ i, f i := by
    obtain ⟨j, hj⟩ := exists_gt i
    exact (sm hj).trans_le (Ordinal.le_iSup f j)
  let i0 : (ω₁ : Ordinal.{u}).ToType := ToType.mk ⟨0, lim.bot_lt⟩
  refine ⟨⨆ i, f i, (key _ (le i0)).2.2.1.trans (lt i0), ?_, fun D hD => ?_, ?_⟩
  · refine iSup_lt_of_lt_cof ?_ fun i => (key _ (le i)).1
    rw [r.cof_ord, mk_toType, card_omega]; exact h
  · obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hD
    obtain ⟨s, R⟩ := (key _ (le i)).2.1 D hi
    exact ⟨s, R.lo, fun x hx => (R.hi x hx).trans (lt i), R.lim, R.mono⟩
  · rw [cof_iSup sm, ← cof_type, type_toType, cof_omega_one]

/-- **The statement for a cardinal.** κ is uncountable, and no strategy of the first player wins a game of a length below κ⁺ on κ.
Then there are an ample δ with κ < δ < κ⁺ and a V such that V is a normal measure on κ for L_δ[V], and the iterates of (L_δ[V], ∈, V)
along all well-orders are well-founded. (A is a well-order of type δ, and c its element with place κ.) -/
theorem exists_level_card {κ : Cardinal.{u}} (h : ℵ₀ < κ) (hyp : ∀ δ < (Order.succ κ).ord, Answers κ.ord.ToType δ) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (hE : Ample (typeLT A)) (V : Set ZFSet.{u})
      (H : NormalAt V (place c) (typeLT A)), place c = κ.ord ∧ typeLT A < (Order.succ κ).ord ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], WellFounded (SIter.mem hE H I)) ∧
      ∀ θ : Cardinal.{u}, θ.IsRegular → κ < θ → ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ θ.ord < E ∧
        ∃ e : SIter hE H (Stage θ) ≃ Lev (clubZ θ) E, IsoLev (Stage θ) θ E e := by
  have r : (Order.succ κ).IsRegular := isRegular_succ h.le
  have h1 : ℵ₁ < Order.succ κ := by
    rw [← succ_aleph0]; exact Order.succ_lt_succ h
  obtain ⟨δ, l, l', am, co⟩ := exists_ample_cof r h1 (ord_lt_ord.mpr (Order.lt_succ κ))
  have hδ : typeLT δ.ToType = δ := type_toType δ
  let c : δ.ToType := ToType.mk ⟨κ.ord, l⟩
  have hc : place c = κ.ord := typein_enum (α := δ.ToType) (· < ·) _
  obtain ⟨e⟩ : Nonempty (κ.ord.ToType ≃o Iio c) := by
    have : typeLT κ.ord.ToType = typeLT (Iio c) := (type_toType _).trans hc.symm
    obtain ⟨g⟩ := type_eq.mp this
    exact ⟨OrderIso.ofRelIsoLT g⟩
  have card : #(Iio c) = κ := by rw [← mk_congr e.toEquiv, mk_toType, card_ord]
  have hE : Ample (typeLT δ.ToType) := by rw [hδ]; exact am
  have small (a : Ordinal.{u}) (ha : a < (Order.succ κ).ord) : a.card ≤ κ := Order.lt_succ_iff.mp (lt_ord.mp ha)
  obtain ⟨V, H, wf⟩ := exists_level (c := c) hE (fun a ha => by rw [card]; exact small a ((ha.trans_eq hδ).trans l')) (by rw [card]; exact h.le)
    (by rw [hδ, co]; exact aleph0_lt_aleph_one) (((hyp δ l').iso e).mono hδ.le)
  refine ⟨δ.ToType, _, inferInstance, c, hE, V, H, hc, hδ.trans_lt l', wf, fun θ rθ hθ => ?_⟩
  exact Page.iterate_delta hE H rθ (h.trans hθ) (by rw [mk_toType]; exact (small δ l').trans_lt hθ) (wf _)

/-- **The hypothesis is met** by a cardinal with a normal measure on all subsets. -/
theorem answers_card {κ : Cardinal.{u}} (W : SubtleOmega.NormalMeasure κ.ord.ToType) : ∀ δ < (Order.succ κ).ord, Answers κ.ord.ToType δ :=
  fun δ _ => answers_of_measure W δ

end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.exists_play
#print axioms LogicUnity.CrossRepo.MainCoitPart.exists_level
#print axioms LogicUnity.CrossRepo.MainCoitPart.level_iterate
#print axioms LogicUnity.CrossRepo.MainCoitPart.exists_level_card
#print axioms LogicUnity.CrossRepo.MainCoitPart.answers_card
