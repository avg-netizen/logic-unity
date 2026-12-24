import LogicUnity.CrossRepo.RoadCrossRootMainPlainMore
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeasProof
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondUniq
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondCol
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondUnif
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbExample
import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirStep
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLimPair

/-!
# Bridges for `RoadCrossRootMainPlainMore`

* `bd_to`, `bd_of`: bounded formulas are the formulas `Fm` of the library.
* `clubSets_eq`: `clubSets θ` is `clubZ θ`.
* `NormalAll.measure`: a normal measure for all sets and functions gives a `NormalMeasure` of the library; countable intersections are derived from normality. `ofZ_measure`: with the same sets.
* `normalAll_ofZ`: the converse, so the two notions agree.
* `iterOf_of`, `dsit_iterate`, `iterate_dsit`: iterates of a level at a closed limit.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_onto NormalAt Ample LimC ofZ clubZ Fm ZV IterOf)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Str (Iso)
open SubtleOmega (NormalMeasure)

set_option autoImplicit false

universe u v w

/-! ### Bounded formulas -/

theorem sn (S : Str.{v}) {n : ℕ} (x : Fin n → S.M) (y : S.M) (j : Fin n) :
    S.E ((Fin.snoc x y : Fin (n+1) → S.M) (Fin.last n)) ((Fin.snoc x y : Fin (n+1) → S.M) j.castSucc) ↔ S.E y (x j) := by
  rw [Fin.snoc_last, Fin.snoc_castSucc]

theorem bd_to {n : ℕ} {φ : Fml n} (h : Bounded φ) : ∃ ψ : Fm n, ∀ (S : Str.{v}) (x : Fin n → S.M), Sat S φ x ↔ ψ.Sat (lib S) x := by
  induction h with
  | false => exact ⟨.bot, fun S x => Iff.rfl⟩
  | eq i j => exact ⟨.eq i j, fun S x => Iff.rfl⟩
  | mem i j => exact ⟨.mem i j, fun S x => Iff.rfl⟩
  | pred i => exact ⟨.big i, fun S x => Iff.rfl⟩
  | imp _ _ h h' =>
    obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'
    exact ⟨.imp a b, fun S x => imp_congr (ha S x) (hb S x)⟩
  | all j _ h =>
    obtain ⟨a, ha⟩ := h
    refine ⟨.all j a, fun S x => forall_congr' fun y => imp_congr ?_ (ha S _)⟩
    exact sn S x y j

theorem bd_of {n : ℕ} (ψ : Fm n) : ∃ φ : Fml n, Bounded φ ∧ ∀ (S : Str.{v}) (x : Fin n → S.M), Sat S φ x ↔ ψ.Sat (lib S) x := by
  induction ψ with
  | bot => exact ⟨.false, .false, fun S x => Iff.rfl⟩
  | mem i j => exact ⟨.mem i j, .mem i j, fun S x => Iff.rfl⟩
  | eq i j => exact ⟨.eq i j, .eq i j, fun S x => Iff.rfl⟩
  | big i => exact ⟨.pred i, .pred i, fun S x => Iff.rfl⟩
  | imp φ ψ h h' =>
    obtain ⟨a, ba, ha⟩ := h; obtain ⟨b, bb, hb⟩ := h'
    exact ⟨.imp a b, .imp ba bb, fun S x => imp_congr (ha S x) (hb S x)⟩
  | all j φ h =>
    obtain ⟨a, ba, ha⟩ := h
    refine ⟨_, .all j ba, fun S x => forall_congr' fun y => imp_congr ?_ (ha S _)⟩
    exact sn S x y j

/-! ### Closed unbounded sets -/

theorem clubSets_eq (θ : Cardinal.{u}) (h : ℵ₀ ≤ θ) : clubSets θ = clubZ θ := by
  have lim := isSuccLimit_ord h
  ext y
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨C, h1, h2, h3⟩
    refine ⟨C, ⟨fun ξ k => (h1 ξ k).1, ?_, fun a => ?_⟩, fun ξ k => (h1 ξ k).2⟩
    · intro d hd ne _ a ha
      by_cases k : a ∈ d
      · exact hd k
      have lt : ∀ x ∈ d, x < a := fun x hx => lt_of_le_of_ne (ha.1 hx) fun e => k (e ▸ hx)
      refine h3 a.1 a.2 ?_ fun α l => ?_
      · obtain ⟨x, hx⟩ := ne
        exact (pos_of_gt (show x.1 < a.1 from lt x hx)).ne'
      · by_contra q; push Not at q
        have : (⟨α, l.trans a.2⟩ : Iio θ.ord) ∈ upperBounds d := fun x hx => not_lt.mp fun k' => absurd (lt x hx) (not_lt.mpr (q x.1 (hd hx) k'))
        exact absurd (ha.2 this) (not_le.mpr l)
    · obtain ⟨ξ, hξ, l⟩ := h2 a.1 a.2
      exact ⟨⟨ξ, (h1 ξ hξ).1⟩, hξ, l.le⟩
  · rintro ⟨C, ⟨h1, h2, h3⟩, h4⟩
    refine ⟨C, fun ξ k => ⟨h1 k, h4 k⟩, fun α l => ?_, fun ζ l ne k => ?_⟩
    · obtain ⟨x, hx, l'⟩ := h3 ⟨Order.succ α, lim.succ_lt l⟩
      exact ⟨x.1, hx, Order.succ_le_iff.mp l'⟩
    · refine h2 (d := {x | x.1 ∈ C ∧ x.1 < ζ}) (fun x hx => hx.1) ?_ (.of_linearOrder _) (a := ⟨ζ, l⟩) ⟨fun x hx => hx.2.le, fun b hb => ?_⟩
      · obtain ⟨ξ, hξ, -, l'⟩ := k 0 (pos_iff_ne_zero.mpr ne)
        exact ⟨⟨ξ, h1 hξ⟩, hξ, l'⟩
      · refine not_lt.mp fun l' => ?_
        obtain ⟨ξ, hξ, k1, k2⟩ := k b.1 l'
        exact absurd (hb (show (⟨ξ, h1 hξ⟩ : Iio θ.ord) ∈ {x : Iio θ.ord | x.1 ∈ C ∧ x.1 < ζ} from ⟨hξ, k2⟩)) (not_le.mpr k1)

/-! ### Normal measures for all sets -/

section All
variable {κ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : NormalAll V κ)
include h

theorem NormalAll.exists {R : Ordinal.{u} → Prop} (k : cut κ R ∈ V) : ∃ ξ < κ, R ξ := by
  by_contra q; push Not at q
  refine h.empty (cast (congrArg (· ∈ V) (ZFSet.ext fun z => ?_)) k)
  exact ⟨fun hz => by obtain ⟨ξ, l, -, r⟩ := mem_cut.mp hz; exact absurd r (q ξ l), fun hz => absurd hz (ZFSet.notMem_empty z)⟩

theorem NormalAll.and {R T : Ordinal.{u} → Prop} (k : cut κ R ∈ V) (k' : cut κ T ∈ V) : cut κ (fun ξ => R ξ ∧ T ξ) ∈ V := by
  rw [cut_and]; exact h.inter _ k _ k'

theorem NormalAll.mono {R T : Ordinal.{u} → Prop} (k : cut κ R ∈ V) (s : ∀ ξ < κ, R ξ → T ξ) : cut κ T ∈ V :=
  (h.ultra T).resolve_right fun q => by
    obtain ⟨ξ, l, h1, h2⟩ := h.exists (h.and k q)
    exact h2 (s ξ l h1)

/-- κ is above ω. -/
theorem NormalAll.omega_lt : ω < κ := by
  have inf : ω ≤ κ := by
    have := kap_inf zero_lt_one (all_levels κ V h 1)
    refine not_lt.mp fun l => ?_
    obtain ⟨n, rfl⟩ := lt_omega0.mp l
    rw [card_nat] at this
    exact absurd this (not_le.mpr natCast_lt_aleph0)
  refine lt_of_le_of_ne inf ?_
  rintro rfl
  have k : cut ω (fun ξ => Ordinal.pred ξ < ξ) ∈ V := by
    refine h.mono (h.tail 0 omega0_pos) fun ξ l p => ?_
    obtain ⟨n, rfl⟩ := lt_omega0.mp l
    cases n with
    | zero => exact absurd p (by simp)
    | succ n => rw [Nat.cast_succ, Ordinal.pred_add_one]; exact Order.lt_add_one_iff.mpr le_rfl
  obtain ⟨α, l, k⟩ := h.normal _ k
  obtain ⟨m, rfl⟩ := lt_omega0.mp l
  obtain ⟨ξ, l', e, q⟩ := h.exists (h.and k (h.tail ((m + 1 : ℕ) : Ordinal.{u}) (natCast_lt_omega0 _)))
  obtain ⟨n, rfl⟩ := lt_omega0.mp l'
  cases n with
  | zero => exact absurd q (by simp)
  | succ n =>
    rw [Nat.cast_succ, Ordinal.pred_add_one] at e
    have e : n = m := by exact_mod_cast e
    subst e
    exact absurd q (lt_irrefl _)

/-- Countable intersections, from normality. -/
theorem NormalAll.countable (R : ℕ → Ordinal.{u} → Prop) (k : ∀ n, cut κ (R n) ∈ V) : cut κ (fun ξ => ∀ n, R n ξ) ∈ V := by
  classical
  refine (h.ultra _).resolve_right fun q => ?_
  let f : Ordinal.{u} → Ordinal.{u} := fun ξ => if e : ∃ n, ¬ R n ξ then (Nat.find e : Ordinal.{u}) else 0
  obtain ⟨α, l, k'⟩ := h.normal f (h.mono (h.tail ω h.omega_lt) fun ξ _ p => by
    by_cases e : ∃ n, ¬ R n ξ
    · simp only [f, dif_pos e]; exact (natCast_lt_omega0 _).trans p
    · simp only [f, dif_neg e]; exact omega0_pos.trans p)
  obtain ⟨ξ, -, h1, h2⟩ := h.exists (h.and k' q)
  have e : ∃ n, ¬ R n ξ := not_forall.mp h2
  have e1 : α = (Nat.find e : Ordinal.{u}) := by rw [← h1]; simp only [f, dif_pos e]
  obtain ⟨ζ, -, ⟨h3, h4⟩, h5⟩ := h.exists (h.and (h.and k' q) (k (Nat.find e)))
  have e' : ∃ n, ¬ R n ζ := not_forall.mp h4
  have e2 : f ζ = (Nat.find e' : Ordinal.{u}) := by simp only [f, dif_pos e']
  have : Nat.find e' = Nat.find e := by exact_mod_cast e2.symm.trans (h3.trans e1)
  exact Nat.find_spec e' (by rw [this]; exact h5)

/-- Diagonal intersections, from normality. -/
theorem NormalAll.diag (R : Ordinal.{u} → Ordinal.{u} → Prop) (k : ∀ α < κ, cut κ (R α) ∈ V) : cut κ (fun ξ => ∀ α < ξ, R α ξ) ∈ V := by
  classical
  refine (h.ultra _).resolve_right fun q => ?_
  let f : Ordinal.{u} → Ordinal.{u} := fun ξ => sInf {α | α < ξ ∧ ¬ R α ξ}
  have sp {ξ : Ordinal.{u}} (e : ¬ ∀ α < ξ, R α ξ) : f ξ < ξ ∧ ¬ R (f ξ) ξ := by
    push Not at e
    exact csInf_mem (s := {α | α < ξ ∧ ¬ R α ξ}) e
  obtain ⟨α, l, k'⟩ := h.normal f (h.mono q fun ξ _ p => (sp p).1)
  obtain ⟨ξ, -, ⟨h1, h2⟩, h3⟩ := h.exists (h.and (h.and k' q) (k α l))
  exact (sp h2).2 (by rw [show f ξ = α from h1]; exact h3)

end All

section Measure
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (h : NormalAll V (place c))

/-- The ordinals of the points of S. -/
def pts (c : A) (S : Set (Iio c)) (ξ : Ordinal.{u}) : Prop := ∃ x ∈ S, place x.1 = ξ

theorem pts_iff {S : Set (Iio c)} (x : Iio c) : pts c S (place x.1) ↔ x ∈ S :=
  ⟨fun ⟨y, hy, e⟩ => (Subtype.ext (MainCoitPart.place_inj e) : y = x) ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem below {ξ : Ordinal.{u}} (l : ξ < place c) : ∃ x : Iio c, place x.1 = ξ := by
  obtain ⟨x, rfl⟩ := place_onto (A := A) (l.trans (typein_lt_type _ c))
  exact ⟨⟨x, MainCoitPart.place_lt.mp l⟩, rfl⟩

omit h in
theorem cong' {R T : Ordinal.{u} → Prop} (e : ∀ x : Iio c, R (place x.1) ↔ T (place x.1)) : cut (place c) R ∈ V ↔ cut (place c) T ∈ V := by
  rw [cut_congr fun ξ l => by obtain ⟨x, rfl⟩ := below l; exact e x]

/-- **The measure of the library.** -/
def NormalAll.measure : NormalMeasure (Iio c) where
  U := Ultrafilter.ofComplNotMemIff
    { sets := {S | cut (place c) (pts c S) ∈ V}
      univ_sets := h.mono (h.tail 0 (omega0_pos.trans h.omega_lt)) fun ξ l _ => by obtain ⟨x, rfl⟩ := below l; exact ⟨x, trivial, rfl⟩
      sets_of_superset := fun k s => h.mono k fun ξ _ ⟨x, hx, e⟩ => ⟨x, s hx, e⟩
      inter_sets := fun k k' => (cong' fun x => by rw [pts_iff, pts_iff, pts_iff]; rfl).mp (h.and k k') }
    fun S => by
      have e : cut (place c) (pts c Sᶜ) ∈ V ↔ cut (place c) (fun ξ => ¬ pts c S ξ) ∈ V := cong' fun x => by rw [pts_iff, pts_iff]; rfl
      change ¬ (cut (place c) (pts c Sᶜ) ∈ V) ↔ cut (place c) (pts c S) ∈ V
      rw [e]
      refine ⟨fun k => (h.ultra _).resolve_right k, fun k k' => ?_⟩
      obtain ⟨ξ, -, h1, h2⟩ := h.exists (h.and k k')
      exact h2 h1
  tail a := (cong' fun x => by rw [pts_iff]; exact MainCoitPart.place_lt).mp (h.tail (place a.1) (MainCoitPart.place_lt.mpr a.2))
  countable H k := (cong' fun x => by rw [pts_iff, mem_iInter]; exact forall_congr' fun n => pts_iff x).mp (h.countable (fun n => pts c (H n)) k)
  diag H k := by
    refine (cong' fun x => ?_).mp (h.diag (fun α ξ => ∀ a : Iio c, place a.1 = α → pts c (H a) ξ) fun α l => ?_)
    · rw [pts_iff]
      refine ⟨fun q a ha => (pts_iff x).mp (q _ (MainCoitPart.place_lt.mpr ha) a rfl), fun q α l a e => (pts_iff x).mpr (q a (MainCoitPart.place_lt.mp (e.trans_lt l : place a.1 < place x.1) : a.1 < x.1))⟩
    · obtain ⟨a, rfl⟩ := below l
      exact h.mono (k a) fun ξ _ q b e => by rw [show b = a from Subtype.ext (MainCoitPart.place_inj e)]; exact q

theorem mem_measure (S : Set (Iio c)) : S ∈ h.measure.U ↔ cut (place c) (pts c S) ∈ V := Iff.rfl

/-- **It has the same sets.** -/
theorem ofZ_measure : ofZ h.measure = V := by
  have e {y : ZFSet.{u}} (s : y ⊆ (place c).toZFSet) : cut (place c) (pts c {x : Iio c | (place x.1).toZFSet ∈ y}) = y := by
    refine (cut_congr fun ξ l => ?_).trans (sub_cut s)
    obtain ⟨x, rfl⟩ := below l
    exact pts_iff x
  ext y
  exact ⟨fun ⟨s, k⟩ => by rw [mem_measure, e s] at k; exact k, fun k => ⟨h.sub y k, by rw [mem_measure, e (h.sub y k)]; exact k⟩⟩

/-- **Conversely**, the sets of a normal measure of the library are a normal measure in the plain sense. So the two notions agree. -/
theorem normalAll_ofZ (U : NormalMeasure (Iio c)) : NormalAll (ofZ U) (place c) := by
  have e (R : Ordinal.{u} → Prop) : cut (place c) R ∈ ofZ U ↔ {x : Iio c | R (place x.1)} ∈ U.U := by
    have : {x : Iio c | (place x.1).toZFSet ∈ cut (place c) R} = {x : Iio c | R (place x.1)} := by
      ext x; exact mem_cut'.trans (and_iff_right (MainCoitPart.place_lt.mpr x.2))
    exact ⟨fun h => this ▸ h.2, fun h => ⟨cut_sub _ _, this.symm ▸ h⟩⟩
  refine ⟨fun x h => h.1, fun h => ?_, fun x h y h' => ⟨fun z hz => h.1 (ZFSet.mem_inter.mp hz).1, ?_⟩, fun R => ?_, fun α l => ?_, fun f k => ?_⟩
  · obtain ⟨x, hx⟩ := U.U.nonempty_of_mem h.2
    exact ZFSet.notMem_empty _ (show (place x.1).toZFSet ∈ (∅ : ZFSet.{u}) from hx)
  · exact Filter.mem_of_superset (U.U.inter_mem h.2 h'.2) fun x' hx => (show (place x'.1).toZFSet ∈ x ∩ y from ZFSet.mem_inter.mpr ⟨hx.1, hx.2⟩)
  · rw [e, e]; exact U.U.mem_or_compl_mem _
  · obtain ⟨a, rfl⟩ := below l
    rw [e]
    exact Filter.mem_of_superset (U.tail a) fun x hx => MainCoitPart.place_lt.mpr hx
  · rw [e] at k
    by_contra q; push Not at q
    have := U.diag (fun a => {x : Iio c | ¬ f (place x.1) = place a.1}) fun a =>
      (U.U.mem_or_compl_mem {x : Iio c | f (place x.1) = place a.1}).resolve_left fun h => q _ (MainCoitPart.place_lt.mpr a.2) ((e _).mpr h)
    obtain ⟨x, h1, h2⟩ := U.U.nonempty_of_mem (U.U.inter_mem k this)
    obtain ⟨a, ha⟩ := below (c := c) ((show f (place x.1) < place x.1 from h1).trans (MainCoitPart.place_lt.mpr x.2))
    exact h2 a (MainCoitPart.place_lt.mp ((ha.trans_lt h1 : place a.1 < place x.1)) : a.1 < x.1) ha.symm

end Measure

/-! ### Iterates -/

theorem iterOf_of {S₀ : Str.{v}} {K₀ : S₀.M} {W : Type w} [LinearOrder W] {N : Str.{v}} {j : S₀.M → N.M} (h : IsIterate K₀ W N j) :
    IterOf (S₀ := lib S₀) K₀ W (lib N) := by
  obtain ⟨D, h, i, hi, -⟩ := h
  obtain ⟨k, u⟩ := iter_to h
  obtain ⟨r, -⟩ := iso_to hi
  exact ⟨_, u, ⟨r⟩⟩

section Level
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (W : Type u) [LinearOrder W]

/-- The iterate of the library along W, for a closed limit. -/
def dsit : Str.{u+1} := ⟨MainCoitPart.Dir.DIter hE.lims H W, MainCoitPart.Dir.mem hE.lims H W, MainCoitPart.Dir.big hE.lims H W⟩

theorem dsit_iterate : IsIterate (S₀ := on (Lev V (typeLT A)) V) (MainCoitPart.Dir.kp V c) W (dsit hE H W) (MainCoitPart.Dir.cst hE H W) := by
  obtain ⟨i, hi⟩ := MainCoitPart.Dir.iso_of_surj hE H (I := W) (J := Iio (⊤ : WithTop W)) (σ := fun i => ⟨(i : WithTop W), WithTop.coe_lt_top i⟩)
    (fun _ _ k => WithTop.coe_lt_coe.mpr k) fun j => by
      obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp (show j.1 < ⊤ from j.2).ne
      exact ⟨i, Subtype.ext hi⟩
  let D : System (on (Lev V (typeLT A)) V) (WithTop W) := ofD (MainCoitPart.Dir.iterD hE H (WithTop W))
  refine ⟨D, iter_of (MainCoitPart.Dir.iter_isIter hE H (WithTop W)), i.symm.e, iso_of (S := D.S ⊤) (T := dsit hE H W) i.symm, fun x => ?_⟩
  change i.e.symm _ = _
  rw [Equiv.symm_apply_eq, hi]
  rfl

theorem iterate_dsit [WellFoundedLT W] {N : Str.{u+1}} {j : Lev V (typeLT A) → N.M}
    (h : IsIterate (S₀ := on (Lev V (typeLT A)) V) (MainCoitPart.Dir.kp V c) W N j) :
    ∃ i : Iso (lib (dsit hE H W)) (lib N), ∀ x, i.e (MainCoitPart.Dir.cst hE H W x) = j x := by
  obtain ⟨i, hi, e⟩ := iterates_unique _ _ W _ _ _ _ (dsit_iterate hE H W) h
  obtain ⟨r, hr⟩ := iso_to hi
  exact ⟨r, fun x => (hr _).trans (e x)⟩

end Level
end LogicUnity.CrossRepo.PlainMeas
