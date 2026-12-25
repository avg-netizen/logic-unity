import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepFm
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLimMeasure
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemRefl

/-!
# The functions and relations on κ that are elements of L_δ[V]

No numbers are used here. `Lims δ`: δ is a limit of limit ordinals. `RL V R`: the set of the tuples in R ⊆ κⁿ is an element of L_δ[V].
`SFun V f` (from `CoitLitFun`): the graph of f : κⁿ → L_δ[V] is an element of L_δ[V].

`RB hb R`, `FB hb f`: R or f is definable with parameters over (L_b[V], ∈, V), at the tuples of ordinals below κ. For a limit b below δ this
gives an element of L_δ[V] (`RB.rl`, `FB.sfun`); an element of L_δ[V] is of this form for all large limits b (`RL.rb`, `SFun.fb`). So closure
under the operations of logic is closure of definability over one level.

`dm`: **the functions κⁿ → κ and the relations on κ in L_δ[V], with the filter of V, are a structure `Measured`**, if V is normal for the sets and
functions of L_δ[V] and δ is a limit of limit ordinals.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- δ is a limit of limit ordinals. -/
def Lims (δ : Ordinal.{u}) : Prop := ∀ x < δ, ∃ b, x < b ∧ b < δ ∧ Order.IsSuccLimit b

theorem LimC.lims {δ : Ordinal.{u}} (h : LimC δ) : Lims δ := fun x hx => by
  obtain ⟨b, h1, h2, h3⟩ := h.2 x hx; exact ⟨b, h1, h2, h3.limit⟩

theorem Lims.limit {δ : Ordinal.{u}} (h : Lims δ) (h0 : 0 < δ) : Order.IsSuccLimit δ := by
  refine ⟨not_isMin_iff.mpr ⟨0, h0⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun x hx => ?_⟩
  obtain ⟨b, h1, h2, -⟩ := h x hx
  exact (Order.succ_le_of_lt h1).trans_lt h2

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n k : ℕ}

variable (V) in
/-- **The relation R on κ is an element of L_δ[V].** -/
def RL (R : Set (Fin n → Iio c)) : Prop := ∃ y ∈ Lev V (typeLT A), ∀ z, z ∈ y ↔ ∃ s ∈ R, z = otup (pl c s)

theorem place_lev' (x : Iio c) : (place x.1).toZFSet ∈ Lev V (place c) := (ord_mem _ _).mpr (place_lt.mpr x.2)

/-! ### Definability over one level -/

section Level
variable {b : Ordinal.{u}} (hb : place c < b)

variable (V) in
/-- A tuple of ordinals below κ as a tuple of elements of the level. -/
noncomputable def pv (s : Fin n → Iio c) : Fin n → Lev V b := fun i => ⟨(place (s i).1).toZFSet, place_lev hb (s i)⟩

variable (V) in
def RB (R : Set (Fin n → Iio c)) : Prop := ∃ Q, Dl V (Lev V b) n Q ∧ ∀ s, Q (pv V hb s) ↔ s ∈ R

variable (V) in
def FB (f : (Fin n → Iio c) → ZFSet.{u}) : Prop := (∀ s, f s ∈ Lev V b) ∧
  ∃ Q, Dl V (Lev V b) (n+1) Q ∧ ∀ s x, Q (Fin.snoc (pv V hb s) x) ↔ x.1 = f s

variable {hb}

theorem pv_snoc (s : Fin n → Iio c) (x : Iio c) : pv V hb (sn s x) = Fin.snoc (pv V hb s) ⟨(place x.1).toZFSet, place_lev hb x⟩ := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]; refine Subtype.ext ?_; simp only [pv, sn, Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]; refine Subtype.ext ?_; simp only [pv, sn, Fin.snoc_castSucc]

theorem pv_tup (s : Fin n → Iio c) : ztup (fun i => (pv V hb s i).1) = otup (pl c s) := rfl

/-- **Relations between values of functions.** -/
theorem RB.of {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, FB V hb (F i)) {Q : (Fin k → Lev V b) → Prop} (hQ : Dl V (Lev V b) k Q)
    {R : Set (Fin n → Iio c)} (e : ∀ s, Q (fun i => ⟨F i s, (hF i).1 s⟩) ↔ s ∈ R) : RB V hb R := by
  have hv := fun i => (hF i).1
  choose P hP kP using fun i => (hF i).2
  refine ⟨fun v => ∃ x : Fin k → Lev V b, (∀ i, P i (Fin.snoc v (x i))) ∧ Q x, ?_, fun s => ?_⟩
  · refine (Df.exN (n := n) (k := k) (R := fun w => (∀ i, P i (Fin.snoc (fun j => w (Fin.castAdd k j)) (w (Fin.natAdd n i)))) ∧ Q fun i => w (Fin.natAdd n i))
      ((Df.allFin fun i => ?_).and (hQ.rename (Fin.natAdd n)))).congr fun v => by simp only [Fin.append_left, Fin.append_right]
    refine ((hP i).rename (Fin.snoc (Fin.castAdd k) (Fin.natAdd n i) : Fin (n+1) → Fin (n+k))).congr fun w => iff_of_eq (congrArg _ (funext fun j => ?_))
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last, Function.comp_apply]
    · simp only [Fin.snoc_castSucc, Function.comp_apply]
  · rw [← e s]
    constructor
    · rintro ⟨x, h1, h2⟩
      have : x = fun i => ⟨F i s, hv i s⟩ := funext fun i => Subtype.ext ((kP i s _).mp (h1 i))
      exact this ▸ h2
    · exact fun h => ⟨_, fun i => (kP i s _).mpr rfl, h⟩

/-- **Definable functions of values of functions.** -/
theorem FB.of {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, FB V hb (F i)) {G : (Fin n → Iio c) → ZFSet.{u}} (hG : ∀ s, G s ∈ Lev V b)
    {Q : (Fin (k+1) → Lev V b) → Prop} (hQ : Dl V (Lev V b) (k+1) Q)
    (e : ∀ s y, Q (Fin.snoc (fun i => ⟨F i s, (hF i).1 s⟩) y) ↔ y.1 = G s) : FB V hb G := by
  have hv := fun i => (hF i).1
  choose P hP kP using fun i => (hF i).2
  refine ⟨hG, fun v => ∃ x : Fin k → Lev V b, (∀ i, P i (Fin.snoc (Fin.init v) (x i))) ∧ Q (Fin.snoc x (v (Fin.last n))), ?_, fun s y => ?_⟩
  · refine (Df.exN (n := n+1) (k := k) (R := fun w => (∀ i, P i (Fin.snoc (fun j => w (Fin.castAdd k j.castSucc)) (w (Fin.natAdd (n+1) i)))) ∧
      Q (Fin.snoc (fun i => w (Fin.natAdd (n+1) i)) (w (Fin.castAdd k (Fin.last n)))))
      ((Df.allFin fun i => ?_).and ?_)).congr fun v => by simp only [Fin.append_left, Fin.append_right]; exact Iff.rfl
    · refine ((hP i).rename (Fin.snoc (fun j => Fin.castAdd k j.castSucc) (Fin.natAdd (n+1) i) : Fin (n+1) → Fin (n+1+k))).congr
        fun w => iff_of_eq (congrArg _ (funext fun j => ?_))
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last, Function.comp_apply]
      · simp only [Fin.snoc_castSucc, Function.comp_apply]
    · refine (hQ.rename (Fin.snoc (Fin.natAdd (n+1)) (Fin.castAdd k (Fin.last n)) : Fin (k+1) → Fin (n+1+k))).congr
        fun w => iff_of_eq (congrArg _ (funext fun j => ?_))
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last, Function.comp_apply]
      · simp only [Fin.snoc_castSucc, Function.comp_apply]
  · simp only [Fin.init_snoc, Fin.snoc_last]
    rw [← e s]
    constructor
    · rintro ⟨x, h1, h2⟩
      have : x = fun i => ⟨F i s, hv i s⟩ := funext fun i => Subtype.ext ((kP i s _).mp (h1 i))
      exact this ▸ h2
    · exact fun h => ⟨_, fun i => (kP i s _).mpr rfl, h⟩

theorem FB.coord (i : Fin n) : FB V hb fun s => (place (s i).1).toZFSet :=
  ⟨fun s => place_lev hb _, fun v => (v (Fin.last n)).1 = (v i.castSucc).1, Dl.eq _ _, fun s x => by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact Iff.rfl⟩

theorem FB.const {y : ZFSet.{u}} (hy : y ∈ Lev V b) : FB V hb fun _ : Fin n → Iio c => y :=
  ⟨fun _ => hy, fun v => (v (Fin.last n)).1 = y, Dl.eqc hy _, fun s x => by simp only [Fin.snoc_last]⟩

theorem FB.tup (lim : Order.IsSuccLimit b) : FB V hb fun s : Fin n → Iio c => otup (pl c s) :=
  ⟨fun s => ztup_mem lim fun i => place_lev hb _, fun v => (v (Fin.last n)).1 = ztup fun i => (v i.castSucc).1, Dl.tup lim _ _, fun s x => by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact Iff.rfl⟩

theorem FB.reindex {f : (Fin n → Iio c) → ZFSet.{u}} (h : FB V hb f) (ρ : Fin n → Fin k) : FB V hb fun s : Fin k → Iio c => f (s ∘ ρ) := by
  obtain ⟨h1, Q, h2, h3⟩ := h
  exact FB.of (F := fun i s => (place (s (ρ i)).1).toZFSet) (fun i => FB.coord _) (fun s => h1 _) h2 fun s y => h3 (s ∘ ρ) y

/-- The members of a definable relation as a set of tuples in δ. -/
theorem RB.rl (lim : Order.IsSuccLimit b) (hbd : b < typeLT A) (LE : Order.IsSuccLimit (typeLT A)) {R : Set (Fin n → Iio c)} (h : RB V hb R) :
    RL V R := by
  obtain ⟨Q, hQ, kQ⟩ := h
  have P : Dl V (Lev V b) 1 fun v => ∃ w : Fin n → Lev V b, (v 0).1 = ztup (fun i => (w i).1) ∧ (∀ i, (w i).1 ∈ (place c).toZFSet) ∧ Q w := by
    refine (Df.exN (n := 1) (k := n) (R := fun w => (w (Fin.castAdd n 0)).1 = ztup (fun i => (w (Fin.natAdd 1 i)).1) ∧
      (∀ i, (w (Fin.natAdd 1 i)).1 ∈ (place c).toZFSet) ∧ Q fun i => w (Fin.natAdd 1 i)) ?_).congr fun v => by simp only [Fin.append_left, Fin.append_right]
    exact (Dl.tup lim _ _).and ((Df.allFin fun i => Dl.memc ((ord_mem _ _).mpr hb) _).and (hQ.rename (Fin.natAdd 1)))
  obtain ⟨q, hq, kq⟩ := Dl.cut (Q := fun z => ∃ w : Fin n → Lev V b, z = ztup (fun i => (w i).1) ∧ (∀ i, (w i).1 ∈ (place c).toZFSet) ∧ Q w) P
  refine ⟨q, lev_mono (LE.succ_lt hbd).le hq, fun z => (kq z).trans ?_⟩
  constructor
  · rintro ⟨-, w, rfl, h1, h2⟩
    choose s hs using fun i => mem_kap.mp (h1 i)
    obtain rfl : w = pv V hb s := funext fun i => Subtype.ext (hs i)
    exact ⟨s, (kQ s).mp h2, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨ztup_mem lim fun i => place_lev hb _, pv V hb s, rfl, fun i => mem_kap.mpr ⟨s i, rfl⟩, (kQ s).mpr hs⟩

theorem FB.sfun (lim : Order.IsSuccLimit b) (hbd : b < typeLT A) (LE : Order.IsSuccLimit (typeLT A)) {f : (Fin n → Iio c) → ZFSet.{u}} (h : FB V hb f) :
    SFun V f := by
  obtain ⟨hf, Q, hQ, kQ⟩ := h
  have t := lev_transitive (V := V) b
  have P : Dl V (Lev V b) 1 fun v => ∃ w : Fin n → Lev V b, ∃ x : Fin 2 → Lev V b, (v 0).1 = ZFSet.pair (x 0).1 (x 1).1 ∧
      (x 0).1 = ztup (fun i => (w i).1) ∧ (∀ i, (w i).1 ∈ (place c).toZFSet) ∧ Q (Fin.snoc w (x 1)) := by
    refine (Df.exN (n := 1) (k := n) (R := fun w => ∃ x : Fin 2 → Lev V b, (w (Fin.castAdd n 0)).1 = ZFSet.pair (x 0).1 (x 1).1 ∧
      (x 0).1 = ztup (fun i => (w (Fin.natAdd 1 i)).1) ∧ (∀ i, (w (Fin.natAdd 1 i)).1 ∈ (place c).toZFSet) ∧
        Q (Fin.snoc (fun i => w (Fin.natAdd 1 i)) (x 1))) ?_).congr fun v => by simp only [Fin.append_left, Fin.append_right]
    refine (Df.exN (n := 1+n) (k := 2) (R := fun w => (w (Fin.castAdd 2 (Fin.castAdd n 0))).1 = ZFSet.pair (w (Fin.natAdd (1+n) 0)).1 (w (Fin.natAdd (1+n) 1)).1 ∧
      (w (Fin.natAdd (1+n) 0)).1 = ztup (fun i => (w (Fin.castAdd 2 (Fin.natAdd 1 i))).1) ∧ (∀ i, (w (Fin.castAdd 2 (Fin.natAdd 1 i))).1 ∈ (place c).toZFSet) ∧
        Q (Fin.snoc (fun i => w (Fin.castAdd 2 (Fin.natAdd 1 i))) (w (Fin.natAdd (1+n) 1)))) ?_).congr fun v => by simp only [Fin.append_left, Fin.append_right]
    refine (Dl.pair t _ _ _).and ((Dl.tup lim _ _).and ((Df.allFin fun i => Dl.memc ((ord_mem _ _).mpr hb) _).and ?_))
    refine (hQ.rename (Fin.snoc (fun i => Fin.castAdd 2 (Fin.natAdd 1 i)) (Fin.natAdd (1+n) 1) : Fin (n+1) → Fin (1+n+2))).congr
      fun w => iff_of_eq (congrArg _ (funext fun j => ?_))
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last, Function.comp_apply]
    · simp only [Fin.snoc_castSucc, Function.comp_apply]
  obtain ⟨q, hq, kq⟩ := Dl.cut (Q := fun z => ∃ w : Fin n → Lev V b, ∃ x : Fin 2 → Lev V b, z = ZFSet.pair (x 0).1 (x 1).1 ∧
      (x 0).1 = ztup (fun i => (w i).1) ∧ (∀ i, (w i).1 ∈ (place c).toZFSet) ∧ Q (Fin.snoc w (x 1))) P
  refine ⟨q, lev_mono (LE.succ_lt hbd).le hq, fun z => (kq z).trans ?_⟩
  constructor
  · rintro ⟨-, w, x, rfl, h0, h1, h2⟩
    choose s hs using fun i => mem_kap.mp (h1 i)
    obtain rfl : w = pv V hb s := funext fun i => Subtype.ext (hs i)
    exact ⟨s, by rw [h0, (kQ s _).mp h2]; rfl⟩
  · rintro ⟨s, rfl⟩
    have h3 : otup (pl c s) ∈ Lev V b := ztup_mem lim fun i => place_lev hb _
    exact ⟨pair_lim lim h3 (hf s), pv V hb s, ![⟨_, h3⟩, ⟨_, hf s⟩], rfl, rfl, fun i => mem_kap.mpr ⟨s i, rfl⟩, (kQ s _).mpr rfl⟩

/-- The converse, over a level that contains the set. -/
theorem rb_of_mem (lim : Order.IsSuccLimit b) {R : Set (Fin n → Iio c)} {y : ZFSet.{u}} (hy : y ∈ Lev V b) (ky : ∀ z, z ∈ y ↔ ∃ s ∈ R, z = otup (pl c s)) :
    RB V hb R := by
  refine RB.of (F := ![fun s => otup (pl c s), fun _ => y]) (Fin.forall_fin_two.mpr ⟨FB.tup lim, FB.const hy⟩) (Dl.mem 0 1) fun s => ?_
  change otup (pl c s) ∈ y ↔ _
  rw [ky]
  constructor
  · rintro ⟨s', h, e⟩
    rwa [show s = s' from funext fun i => Subtype.ext (place_inj (congrFun (otup_inj e) i))]
  · exact fun h => ⟨s, h, rfl⟩

theorem fb_of_mem (lim : Order.IsSuccLimit b) {f : (Fin n → Iio c) → ZFSet.{u}} {y : ZFSet.{u}} (hy : y ∈ Lev V b)
    (ky : ∀ z, z ∈ y ↔ ∃ s, z = ZFSet.pair (otup (pl c s)) (f s)) : FB V hb f := by
  have t := lev_transitive (V := V) b
  refine FB.of (F := ![fun s => otup (pl c s), fun _ => y]) (Fin.forall_fin_two.mpr ⟨FB.tup lim, FB.const hy⟩)
    (fun s => right_mem t (t _ hy _ ((ky _).mpr ⟨s, rfl⟩))) (Dl.at t 1 0 2) fun s x => ?_
  change ZFSet.pair (otup (pl c s)) x.1 ∈ y ↔ _
  rw [ky]
  constructor
  · rintro ⟨s', e⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
    rwa [show s = s' from funext fun i => Subtype.ext (place_inj (congrFun (otup_inj e1) i))]
  · exact fun h => ⟨s, by rw [h]⟩

/-! Operations of logic. -/

theorem RB.compl {R : Set (Fin n → Iio c)} (h : RB V hb R) : RB V hb Rᶜ := by
  obtain ⟨Q, h1, h2⟩ := h; exact ⟨_, h1.not, fun s => not_congr (h2 s)⟩
theorem RB.inter {R S : Set (Fin n → Iio c)} (h : RB V hb R) (k : RB V hb S) : RB V hb (R ∩ S) := by
  obtain ⟨Q, h1, h2⟩ := h; obtain ⟨Q', k1, k2⟩ := k; exact ⟨_, h1.and k1, fun s => and_congr (h2 s) (k2 s)⟩
theorem RB.union {R S : Set (Fin n → Iio c)} (h : RB V hb R) (k : RB V hb S) : RB V hb (R ∪ S) := by
  obtain ⟨Q, h1, h2⟩ := h; obtain ⟨Q', k1, k2⟩ := k; exact ⟨_, h1.or k1, fun s => or_congr (h2 s) (k2 s)⟩
theorem RB.reindex {R : Set (Fin n → Iio c)} (h : RB V hb R) (ρ : Fin n → Fin k) : RB V hb {s : Fin k → Iio c | s ∘ ρ ∈ R} := by
  obtain ⟨Q, h1, h2⟩ := h; exact ⟨_, h1.rename ρ, fun s => h2 (s ∘ ρ)⟩
theorem RB.ex {R : Set (Fin (n+1) → Iio c)} (h : RB V hb R) : RB V hb {s | ∃ x, sn s x ∈ R} := by
  obtain ⟨Q, h1, h2⟩ := h
  refine ⟨fun v => ∃ x : Lev V b, x.1 ∈ (place c).toZFSet ∧ Q (Fin.snoc v x),
    Df.ex (Q := fun v (x : Lev V b) => x.1 ∈ (place c).toZFSet ∧ Q (Fin.snoc v x)) ((Dl.memc ((ord_mem _ _).mpr hb) _).and
      (h1.congr fun v => by rw [Fin.snoc_init_self])), fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨x, hx'⟩, hx, k⟩
    obtain ⟨x, rfl⟩ := mem_kap.mp hx
    exact ⟨x, (h2 _).mp (by rw [pv_snoc]; exact k)⟩
  · rintro ⟨x, k⟩
    exact ⟨⟨_, place_lev hb x⟩, mem_kap.mpr ⟨x, rfl⟩, by rw [← pv_snoc]; exact (h2 _).mpr k⟩
theorem RB.lt (i j : Fin n) : RB V hb {s : Fin n → Iio c | s i < s j} := by
  refine RB.of (F := ![fun s => (place (s i).1).toZFSet, fun s => (place (s j).1).toZFSet]) (Fin.forall_fin_two.mpr ⟨FB.coord _, FB.coord _⟩) (Dl.mem 0 1)
    fun s => ?_
  exact Ordinal.toZFSet_mem_toZFSet_iff.trans place_lt

variable (c) in
/-- A set of points as a set of ordinals. -/
noncomputable def zs (X : Set (Iio c)) : ZFSet.{u} := ZFSet.sep (fun z => ∃ x ∈ X, z = (place x.1).toZFSet) (place c).toZFSet

theorem mem_zs {X : Set (Iio c)} {z : ZFSet.{u}} : z ∈ zs c X ↔ ∃ x ∈ X, z = (place x.1).toZFSet := by
  rw [zs, ZFSet.mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨mem_kap.mpr (h.imp fun _ h => h.2), h⟩⟩
theorem ord_zs {X : Set (Iio c)} {x : Iio c} : (place x.1).toZFSet ∈ zs c X ↔ x ∈ X := by
  rw [mem_zs]
  constructor
  · rintro ⟨x', h, e⟩; rwa [show x = x' from Subtype.ext (place_inj (Ordinal.toZFSet_injective e))]
  · exact fun h => ⟨x, h, rfl⟩

/-- All sections are sets of the next level. -/
theorem RB.sect {R : Set (Fin (n+1) → Iio c)} (h : RB V hb R) (s : Fin n → Iio c) : zs c {x | sn s x ∈ R} ∈ Lev V (Order.succ b) := by
  obtain ⟨Q, h1, h2⟩ := h
  have P : Dl V (Lev V b) 1 fun v => (v 0).1 ∈ (place c).toZFSet ∧ ∃ h : (v 0).1 ∈ Lev V b, Q (Fin.snoc (pv V hb s) ⟨(v 0).1, h⟩) := by
    refine (Dl.memc ((ord_mem _ _).mpr hb) _).and ?_
    refine (Df.fixN (n := 1) (k := n) (h1.rename (Fin.snoc (Fin.natAdd 1) (Fin.castAdd n 0) : Fin (n+1) → Fin (1+n))) (pv V hb s)).congr fun v => ?_
    refine Iff.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨(v 0).2, h⟩⟩ (iff_of_eq (congrArg Q (funext fun j => ?_)))
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last, Function.comp_apply, Fin.append_left]
    · simp only [Fin.snoc_castSucc, Function.comp_apply, Fin.append_right]
  obtain ⟨q, hq, kq⟩ := Dl.cut (Q := fun z => z ∈ (place c).toZFSet ∧ ∃ h : z ∈ Lev V b, Q (Fin.snoc (pv V hb s) ⟨z, h⟩)) P
  convert hq using 1
  ext z
  rw [kq, mem_zs]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨place_lev hb x, mem_kap.mpr ⟨x, rfl⟩, place_lev hb x, by rw [← pv_snoc]; exact (h2 _).mpr hx⟩
  · rintro ⟨-, h3, _, h4⟩
    obtain ⟨x, rfl⟩ := mem_kap.mp h3
    exact ⟨x, (h2 _).mp (by rw [pv_snoc]; exact h4), rfl⟩

/-- **The measure quantifier**: over a level that contains the sections. -/
theorem RB.big {R : Set (Fin (n+1) → Iio c)} (h : RB V hb R) (sec : ∀ s : Fin n → Iio c, zs c {x | sn s x ∈ R} ∈ Lev V b) :
    RB V hb {s : Fin n → Iio c | zs c {x | sn s x ∈ R} ∈ V} := by
  have t := lev_transitive (V := V) b
  obtain ⟨Q, h1, h2⟩ := h
  refine ⟨fun v => ∃ y : Lev V b, y.1 ∈ V ∧ ∀ w : Lev V b, w.1 ∈ y.1 ↔ w.1 ∈ (place c).toZFSet ∧ Q (Fin.snoc v w), ?_, fun s => ?_⟩
  · refine Df.ex (Q := fun v (y : Lev V b) => y.1 ∈ V ∧ ∀ w : Lev V b, w.1 ∈ y.1 ↔ w.1 ∈ (place c).toZFSet ∧ Q (Fin.snoc v w)) ((Dl.big _).and ?_)
    refine Df.all (Q := fun (v : Fin (n+1) → Lev V b) (w : Lev V b) => w.1 ∈ (v (Fin.last n)).1 ↔ w.1 ∈ (place c).toZFSet ∧ Q (Fin.snoc (Fin.init v) w)) ?_
    refine Df.iff (Dl.mem (Fin.last _) (Fin.last n).castSucc) ((Dl.memc ((ord_mem _ _).mpr hb) _).and ?_)
    refine (h1.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _) : Fin (n+1) → Fin (n+2))).congr fun w => iff_of_eq (congrArg Q (funext fun j => ?_))
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last, Function.comp_apply]
    · simp only [Fin.snoc_castSucc, Function.comp_apply]; rfl
  · have key (y : ZFSet.{u}) (hy : y ∈ Lev V b) : (∀ w : Lev V b, w.1 ∈ y ↔ w.1 ∈ (place c).toZFSet ∧ Q (Fin.snoc (pv V hb s) w)) ↔ y = zs c {x | sn s x ∈ R} := by
      have q (x : Iio c) : Q (Fin.snoc (pv V hb s) ⟨_, place_lev hb x⟩) ↔ sn s x ∈ R := by rw [← pv_snoc]; exact h2 _
      constructor
      · intro k
        ext z
        rw [mem_zs]
        constructor
        · intro hz
          obtain ⟨a1, a2⟩ := (k ⟨z, t _ hy _ hz⟩).mp hz
          obtain ⟨x, rfl⟩ := mem_kap.mp a1
          exact ⟨x, (q x).mp a2, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact (k ⟨_, place_lev hb x⟩).mpr ⟨mem_kap.mpr ⟨x, rfl⟩, (q x).mpr hx⟩
      · rintro rfl ⟨w, hw⟩
        rw [mem_zs]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨mem_kap.mpr ⟨x, rfl⟩, (q x).mpr hx⟩
        · rintro ⟨a1, a2⟩
          obtain ⟨x, rfl⟩ := mem_kap.mp a1
          exact ⟨x, (q x).mp a2, rfl⟩
    constructor
    · rintro ⟨y, h3, h4⟩
      have := (key y.1 y.2).mp h4
      change zs c _ ∈ V
      rwa [← this]
    · exact fun h => ⟨⟨_, sec s⟩, h, (key _ (sec s)).mpr rfl⟩

end Level

/-! ### Elements of L_δ[V] -/

section Large
variable (hL : Lims (typeLT A))
include hL

theorem RL.rb {R : Set (Fin n → Iio c)} (h : RL V R) : ∃ b₀ < typeLT A, ∀ b, b₀ < b → Order.IsSuccLimit b → ∃ hb : place c < b, RB V hb R := by
  obtain ⟨y, hy, ky⟩ := h
  obtain ⟨a, ha, hy⟩ := lev_lt (hL.limit (pos_type c)) hy
  refine ⟨max a (place c), max_lt ha (typein_lt_type _ c), fun b h lim => ⟨(le_max_right _ _).trans_lt h, ?_⟩⟩
  exact rb_of_mem lim (lev_mono ((le_max_left _ _).trans h.le) hy) ky

theorem SFun.fb {f : (Fin n → Iio c) → ZFSet.{u}} (h : SFun V f) :
    ∃ b₀ < typeLT A, ∀ b, b₀ < b → Order.IsSuccLimit b → ∃ hb : place c < b, FB V hb f := by
  obtain ⟨y, hy, ky⟩ := h
  obtain ⟨a, ha, hy⟩ := lev_lt (hL.limit (pos_type c)) hy
  refine ⟨max a (place c), max_lt ha (typein_lt_type _ c), fun b h lim => ⟨(le_max_right _ _).trans_lt h, ?_⟩⟩
  exact fb_of_mem lim (lev_mono ((le_max_left _ _).trans h.le) hy) ky

include c in
/-- One limit for finitely many statements that hold for all large limits below δ. -/
theorem large_all {P : Fin k → Ordinal.{u} → Prop} (h : ∀ i, ∃ b₀ < typeLT A, ∀ b, b₀ < b → Order.IsSuccLimit b → P i b) :
    ∀ a < typeLT A, ∃ b, a < b ∧ b < typeLT A ∧ Order.IsSuccLimit b ∧ ∀ i, P i b := by
  choose β h1 h2 using h
  have : ∃ B < typeLT A, ∀ i, β i ≤ B := by
    rcases isEmpty_or_nonempty (Fin k) with e | e
    · exact ⟨0, pos_type c, fun i => e.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_max β; exact ⟨β i, h1 i, hi⟩
  obtain ⟨B, hB, kB⟩ := this
  intro a ha
  obtain ⟨b, b1, b2, b3⟩ := hL _ (max_lt ha hB)
  exact ⟨b, (le_max_left _ _).trans_lt b1, b2, b3, fun i => h2 i b ((kB i).trans_lt ((le_max_right _ _).trans_lt b1)) b3⟩

theorem fb_all {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {a : Ordinal.{u}} (ha : a < typeLT A) :
    ∃ b, a < b ∧ b < typeLT A ∧ Order.IsSuccLimit b ∧ ∃ hb : place c < b, ∀ i, FB V hb (F i) := by
  obtain ⟨b, b1, b2, b3, b4⟩ := large_all (c := c) hL (P := fun i b => ∃ hb : place c < b, FB V hb (F i)) (fun i => (hF i).fb hL) (max a (place c))
    (max_lt ha (typein_lt_type _ c))
  exact ⟨b, (le_max_left _ _).trans_lt b1, b2, b3, (le_max_right _ _).trans_lt b1, fun i => (b4 i).2⟩

/-- **Relations between values** of functions in L_δ[V], definable over all levels. -/
theorem rl_of {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {Q : (Fin k → ZFSet.{u}) → Prop}
    (hQ : ∀ b, Dl V (Lev V b) k fun v => Q fun i => (v i).1) : RL V {s | Q fun i => F i s} := by
  obtain ⟨b, -, b2, b3, hb, h⟩ := fb_all hL hF (pos_type c)
  exact (RB.of h (hQ b) fun s => Iff.rfl).rl b3 b2 (hL.limit (pos_type c))

theorem sfun_bounded {f : (Fin n → Iio c) → ZFSet.{u}} (h : SFun V f) : ∃ a < typeLT A, ∀ s, f s ∈ Lev V a := by
  obtain ⟨b, -, b2, -, hb, h⟩ := fb_all hL (k := 1) (fun _ => h) (pos_type c)
  exact ⟨b, b2, (h 0).1⟩

/-- **Definable functions of values.** -/
theorem sfun_of {F : Fin k → (Fin n → Iio c) → ZFSet.{u}} (hF : ∀ i, SFun V (F i)) {G : (Fin n → Iio c) → ZFSet.{u}} {a : Ordinal.{u}}
    (ha : a < typeLT A) (hG : ∀ s, G s ∈ Lev V a) {Q : Ordinal.{u} → (Fin (k+1) → ZFSet.{u}) → Prop}
    (hQ : ∀ b, a < b → Order.IsSuccLimit b → Dl V (Lev V b) (k+1) fun v => Q b fun i => (v i).1)
    (e : ∀ b, a < b → Order.IsSuccLimit b → ∀ s, ∀ y ∈ Lev V b, Q b (Fin.snoc (fun i => F i s) y) ↔ y = G s) : SFun V G := by
  obtain ⟨b, b1, b2, b3, hb, h⟩ := fb_all hL hF ha
  refine (FB.of h (fun s => lev_mono b1.le (hG s)) (hQ b b1 b3) fun s y => ?_).sfun b3 b2 (hL.limit (pos_type c))
  rw [← e b b1 b3 s y.1 y.2]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

theorem SFun.re {f : (Fin n → Iio c) → ZFSet.{u}} (h : SFun V f) (ρ : Fin n → Fin k) : SFun V fun s : Fin k → Iio c => f (s ∘ ρ) := by
  obtain ⟨b, -, b2, b3, hb, h⟩ := fb_all hL (k := 1) (fun _ => h) (pos_type c)
  exact ((h 0).reindex ρ).sfun b3 b2 (hL.limit (pos_type c))
theorem sfun_co (i : Fin n) : SFun V fun s : Fin n → Iio c => (place (s i).1).toZFSet := by
  obtain ⟨b, b1, b2, b3⟩ := hL _ (typein_lt_type _ c)
  exact (FB.coord (hb := b1) i).sfun b3 b2 (hL.limit (pos_type c))
theorem sfun_cst {y : ZFSet.{u}} (hy : y ∈ Lev V (typeLT A)) : SFun V fun _ : Fin n → Iio c => y := by
  have LE := hL.limit (pos_type c)
  obtain ⟨a, ha, hy⟩ := lev_lt LE hy
  obtain ⟨b, b1, b2, b3⟩ := hL _ (max_lt ha (typein_lt_type _ c))
  exact (FB.const (hb := (le_max_right _ _).trans_lt b1) (lev_mono ((le_max_left _ _).trans b1.le) hy)).sfun b3 b2 LE

/-- **The sections of a relation in L_δ[V]** are in one level, and the set of s with a large section is again in L_δ[V]. -/
theorem rl_sect {R : Set (Fin (n+1) → Iio c)} (h : RL V R) : (∃ a < typeLT A, ∀ s : Fin n → Iio c, zs c {x | sn s x ∈ R} ∈ Lev V a) ∧
    RL V {s : Fin n → Iio c | zs c {x | sn s x ∈ R} ∈ V} := by
  have LE := hL.limit (pos_type c)
  obtain ⟨b₀, h1, h2⟩ := h.rb hL
  obtain ⟨b, b1, b2, b3⟩ := hL _ h1
  obtain ⟨hb, k⟩ := h2 b b1 b3
  obtain ⟨d, d1, d2, d3⟩ := hL _ (LE.succ_lt b2)
  obtain ⟨hd, k'⟩ := h2 d (b1.trans ((Order.lt_succ b).trans d1)) d3
  exact ⟨⟨_, LE.succ_lt b2, k.sect⟩, (k'.big fun s => lev_mono d1.le (k.sect s)).rl d3 d2 LE⟩

theorem rl_two {R S : Set (Fin n → Iio c)} (hR : RL V R) (hS : RL V S) :
    ∃ b < typeLT A, Order.IsSuccLimit b ∧ ∃ hb : place c < b, RB V hb R ∧ RB V hb S := by
  obtain ⟨b, -, b2, b3, h⟩ := large_all (c := c) hL (P := fun (i : Fin 2) b => ∃ hb : place c < b, RB V hb ((![R, S] : Fin 2 → _) i))
    (Fin.forall_fin_two.mpr ⟨hR.rb hL, hS.rb hL⟩) 0 (pos_type c)
  exact ⟨b, b2, b3, (h 0).1, (h 0).2, (h 1).2⟩

end Large

/-! ### Functions κⁿ → κ and operations of logic -/

variable (V) in
/-- **A function κⁿ → κ of L_δ[V].** -/
def KF (f : (Fin n → Iio c) → Iio c) : Prop := SFun V fun s => (place (f s).1).toZFSet

section Logic
variable (hL : Lims (typeLT A))
include hL

theorem RL.compl {R : Set (Fin n → Iio c)} (h : RL V R) : RL V Rᶜ := by
  obtain ⟨b, b2, b3, hb, h1, -⟩ := rl_two hL h h
  exact h1.compl.rl b3 b2 (hL.limit (pos_type c))
theorem RL.inter {R S : Set (Fin n → Iio c)} (h : RL V R) (k : RL V S) : RL V (R ∩ S) := by
  obtain ⟨b, b2, b3, hb, h1, h2⟩ := rl_two hL h k
  exact (h1.inter h2).rl b3 b2 (hL.limit (pos_type c))
theorem RL.union {R S : Set (Fin n → Iio c)} (h : RL V R) (k : RL V S) : RL V (R ∪ S) := by
  obtain ⟨b, b2, b3, hb, h1, h2⟩ := rl_two hL h k
  exact (h1.union h2).rl b3 b2 (hL.limit (pos_type c))
theorem RL.reindex {R : Set (Fin n → Iio c)} (h : RL V R) (ρ : Fin n → Fin k) : RL V {s : Fin k → Iio c | s ∘ ρ ∈ R} := by
  obtain ⟨b, b2, b3, hb, h1, -⟩ := rl_two hL h h
  exact (h1.reindex ρ).rl b3 b2 (hL.limit (pos_type c))
theorem RL.ex {R : Set (Fin (n+1) → Iio c)} (h : RL V R) : RL V {s | ∃ x, sn s x ∈ R} := by
  obtain ⟨b, b2, b3, hb, h1, -⟩ := rl_two hL h h
  exact h1.ex.rl b3 b2 (hL.limit (pos_type c))

theorem KF.lt {f g : (Fin n → Iio c) → Iio c} (hf : KF V f) (hg : KF V g) : RL V {s | f s < g s} := by
  have := rl_of hL (F := ![fun s => (place (f s).1).toZFSet, fun s => (place (g s).1).toZFSet]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
    (Q := fun v => v 0 ∈ v 1) fun b => Dl.mem 0 1
  convert this using 1
  ext s; exact (Ordinal.toZFSet_mem_toZFSet_iff.trans place_lt).symm
theorem KF.eq {f g : (Fin n → Iio c) → Iio c} (hf : KF V f) (hg : KF V g) : RL V {s | f s = g s} := by
  have := rl_of hL (F := ![fun s => (place (f s).1).toZFSet, fun s => (place (g s).1).toZFSet]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
    (Q := fun v => v 0 = v 1) fun b => Dl.eq 0 1
  convert this using 1
  ext s; exact ⟨fun h => congrArg (fun x : Iio c => (place x.1).toZFSet) h, fun h => Subtype.ext (place_inj (Ordinal.toZFSet_injective h))⟩

/-- A function with its graph in L_δ[V]. -/
theorem KF.of_graph {f : (Fin n → Iio c) → Iio c} (h : RL V {t : Fin (n+1) → Iio c | t (Fin.last n) = f (t ∘ Fin.castSucc)}) : KF V f := by
  obtain ⟨b, b2, b3, hb, ⟨Q, h1, h2⟩, -⟩ := rl_two hL h h
  refine FB.sfun (hb := hb) b3 b2 (hL.limit (pos_type c)) (FB.of (F := fun i s => (place (s i).1).toZFSet) (fun i => FB.coord _) (fun s => place_lev hb _)
    ((Dl.memc ((ord_mem _ _).mpr hb) (Fin.last n)).and h1) fun s y => ?_)
  have q (x : Iio c) : Q (Fin.snoc (pv V hb s) ⟨_, place_lev hb x⟩) ↔ x = f s := by
    rw [← pv_snoc, h2]
    simp only [mem_setOf_eq, sn, Fin.snoc_last]
    rw [show (Fin.snoc s x : Fin (n+1) → Iio c) ∘ Fin.castSucc = s from funext fun i => by simp only [Function.comp_apply, Fin.snoc_castSucc] ]
  simp only [Fin.snoc_last]
  constructor
  · rintro ⟨a1, a2⟩
    obtain ⟨y, hy⟩ := y
    obtain ⟨x, rfl⟩ := mem_kap.mp a1
    exact congrArg (fun x : Iio c => (place x.1).toZFSet) ((q x).mp a2)
  · intro e
    refine ⟨mem_kap.mpr ⟨_, e⟩, ?_⟩
    rw [show y = ⟨_, place_lev hb (f s)⟩ from Subtype.ext e]
    exact (q _).mpr rfl

/-- **Composition.** -/
theorem SFun.comp {f : (Fin k → Iio c) → ZFSet.{u}} (hf : SFun V f) {g : Fin k → (Fin n → Iio c) → Iio c} (hg : ∀ i, KF V (g i)) :
    SFun V fun s => f fun i => g i s := by
  obtain ⟨b₀, h1, h2⟩ := hf.fb hL
  obtain ⟨b, b1, b2, b3, hb, h⟩ := fb_all hL hg h1
  obtain ⟨_, h3, Q, h4, h5⟩ := h2 b b1 b3
  exact (FB.of h (fun s => h3 _) h4 fun s y => h5 (fun i => g i s) y).sfun b3 b2 (hL.limit (pos_type c))
theorem RL.comp {R : Set (Fin k → Iio c)} (hR : RL V R) {g : Fin k → (Fin n → Iio c) → Iio c} (hg : ∀ i, KF V (g i)) :
    RL V {s | (fun i => g i s) ∈ R} := by
  obtain ⟨b₀, h1, h2⟩ := hR.rb hL
  obtain ⟨b, b1, b2, b3, hb, h⟩ := fb_all hL hg h1
  obtain ⟨_, Q, h4, h5⟩ := h2 b b1 b3
  exact (RB.of h h4 fun s => h5 fun i => g i s).rl b3 b2 (hL.limit (pos_type c))

end Logic

/-! ### The measure -/

section Measure
variable (hL : Lims (typeLT A)) (H : NormalAt V (place c) (typeLT A))

theorem zs_inter (X Y : Set (Iio c)) : zs c (X ∩ Y) = zs c X ∩ zs c Y := by
  ext z
  rw [ZFSet.mem_inter]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_zs.mp h; exact ⟨ord_zs.mpr hx.1, ord_zs.mpr hx.2⟩
  · rintro ⟨h, h'⟩
    obtain ⟨x, hx, rfl⟩ := mem_zs.mp h; exact ord_zs.mpr ⟨hx, ord_zs.mp h'⟩
theorem zs_compl (X : Set (Iio c)) : zs c Xᶜ = (place c).toZFSet \ zs c X := by
  ext z
  rw [ZFSet.mem_sdiff, mem_zs]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨mem_kap.mpr ⟨x, rfl⟩, fun h => hx (ord_zs.mp h)⟩
  · rintro ⟨h, h'⟩
    obtain ⟨x, rfl⟩ := mem_kap.mp h; exact ⟨x, fun k => h' (ord_zs.mpr k), rfl⟩
theorem zs_sub (X : Set (Iio c)) : zs c X ⊆ (place c).toZFSet := fun z h => by
  obtain ⟨x, -, rfl⟩ := mem_zs.mp h; exact mem_kap.mpr ⟨x, rfl⟩

variable (V) in
/-- X is a set of L_δ[V]. -/
def ZL (X : Set (Iio c)) : Prop := zs c X ∈ Lev V (typeLT A)

include hL
theorem rl_one {X : Set (Iio c)} (h : ZL V X) : RL V {s : Fin 1 → Iio c | s 0 ∈ X} := by
  refine ⟨_, h, fun z => mem_zs.trans ?_⟩
  exact ⟨fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, e⟩, fun ⟨s, hs, e⟩ => ⟨s 0, hs, e⟩⟩
theorem RL.sec {R : Set (Fin (n+1) → Iio c)} (h : RL V R) (s : Fin n → Iio c) : ZL V {x | sn s x ∈ R} := by
  obtain ⟨⟨a, ha, h⟩, -⟩ := rl_sect hL h; exact lev_mono ha.le (h s)
theorem ZL.of_one {X : Set (Iio c)} (h : RL V {s : Fin 1 → Iio c | s 0 ∈ X}) : ZL V X := by
  have := RL.sec hL (n := 0) h Fin.elim0
  exact this
theorem ZL.inter {X Y : Set (Iio c)} (h : ZL V X) (k : ZL V Y) : ZL V (X ∩ Y) := by
  obtain ⟨b, b2, b3, hb, h1, h2⟩ := rl_two hL (rl_one hL h) (rl_one hL k)
  exact ZL.of_one hL ((h1.inter h2).rl b3 b2 (hL.limit (pos_type c)))
theorem ZL.compl {X : Set (Iio c)} (h : ZL V X) : ZL V Xᶜ := by
  obtain ⟨b, b2, b3, hb, h1, -⟩ := rl_two hL (rl_one hL h) (rl_one hL h)
  exact ZL.of_one hL (h1.compl.rl b3 b2 (hL.limit (pos_type c)))
theorem ZL.tail (a : Iio c) : ZL V (Ioi a) := by
  obtain ⟨b, b1, b2, b3⟩ := hL _ (typein_lt_type _ c)
  have h : RL V {s : Fin 2 → Iio c | s 0 < s 1} := (RB.lt (V := V) (hb := b1) 0 1).rl b3 b2 (hL.limit (pos_type c))
  have := h.sec hL fun _ => a
  exact this

omit hL
include H
theorem NormalAt.not_both {X : Set (Iio c)} (h1 : ZL V X) (h2 : ZL V Xᶜ) (h : zs c X ∈ V) (k : zs c Xᶜ ∈ V) : False := by
  refine H.empty ?_
  have := H.inter _ h1 _ h2 h k
  rw [← zs_inter, inter_compl_self] at this
  convert this using 1
  ext z; rw [mem_zs]; simp
theorem NormalAt.dich {X : Set (Iio c)} (h1 : ZL V X) : zs c X ∈ V ∨ zs c Xᶜ ∈ V := by
  rw [zs_compl]; exact H.ultra _ h1 (zs_sub X)
include hL
theorem NormalAt.up {X Y : Set (Iio c)} (h1 : ZL V X) (h2 : ZL V Y) (s : X ⊆ Y) (h : zs c X ∈ V) : zs c Y ∈ V := by
  refine (H.dich h2).resolve_right fun k => ?_
  refine H.empty ?_
  have := H.inter _ h1 _ (h2.compl hL) h k
  rw [← zs_inter] at this
  convert this using 1
  ext z; rw [mem_zs]
  exact ⟨fun h => absurd h (ZFSet.notMem_empty _), fun ⟨x, hx, _⟩ => absurd (s hx.1) hx.2⟩

/-- **The filter of V.** -/
def dfil : Filter (Iio c) where
  sets := {X | ∃ Y, ZL V Y ∧ zs c Y ∈ V ∧ Y ⊆ X}
  univ_sets := by
    rcases isEmpty_or_nonempty (Iio c) with e | ⟨⟨a⟩⟩
    · have h : ZL V (∅ : Set (Iio c)) := by
        have := (ord_mem (V := V) (typeLT A) 0).mpr (pos_type c)
        rw [Ordinal.toZFSet_zero] at this
        change zs c ∅ ∈ _
        convert this using 1
        ext z; rw [mem_zs]; simp
      rcases H.dich h with k | k
      · exact ⟨_, h, k, subset_univ _⟩
      · exact ⟨_, h.compl hL, k, subset_univ _⟩
    · refine ⟨_, ZL.tail hL a, ?_, subset_univ _⟩
      convert H.tail _ (place_lt.mpr a.2) using 1
      ext z
      rw [mem_zs, ZFSet.mem_sep]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨mem_kap.mpr ⟨x, rfl⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hx)⟩
      · rintro ⟨h, k⟩
        obtain ⟨x, rfl⟩ := mem_kap.mp h
        exact ⟨x, place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp k), rfl⟩
  sets_of_superset := fun ⟨Y, h1, h2, h3⟩ s => ⟨Y, h1, h2, h3.trans s⟩
  inter_sets := fun ⟨Y, h1, h2, h3⟩ ⟨Y', h1', h2', h3'⟩ => ⟨Y ∩ Y', h1.inter hL h1', by rw [zs_inter]; exact H.inter _ h1 _ h1' h2 h2',
    inter_subset_inter h3 h3'⟩

theorem mem_dfil {X : Set (Iio c)} (h : ZL V X) : X ∈ dfil hL H ↔ zs c X ∈ V :=
  ⟨fun ⟨_, h1, h2, h3⟩ => H.up hL h1 h h3 h2, fun k => ⟨X, h, k, Subset.rfl⟩⟩

theorem tail_dfil (a : Iio c) : Ioi a ∈ dfil hL H := by
  refine (mem_dfil hL H (ZL.tail hL a)).mpr ?_
  convert H.tail _ (place_lt.mpr a.2) using 1
  ext z
  rw [mem_zs, ZFSet.mem_sep]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨mem_kap.mpr ⟨x, rfl⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hx)⟩
  · rintro ⟨h, k⟩
    obtain ⟨x, rfl⟩ := mem_kap.mp h
    exact ⟨x, place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp k), rfl⟩

theorem fil_dich {X : Set (Iio c)} (h : ZL V X) : X ∈ dfil hL H ∨ Xᶜ ∈ dfil hL H := by
  rw [mem_dfil hL H h, mem_dfil hL H (h.compl hL)]; exact H.dich h

/-- **Normality** in the form of functions on κ. -/
theorem fil_press {f : (Fin 1 → Iio c) → Iio c} (hf : KF V f) (k : {x | f (fun _ => x) < x} ∈ dfil hL H) : ∃ a, {x | f (fun _ => x) = a} ∈ dfil hL H := by
  have r1 : ZL V {x | f (fun _ => x) < x} := by
    refine ZL.of_one hL ?_
    convert hf.lt hL (sfun_co hL 0 : KF V fun s => s 0) using 1
    ext s; exact iff_of_eq (congrArg (fun t => f t < s 0) (funext fun i => by rw [Subsingleton.elim i 0]))
  have r2 (a) : ZL V {x | f (fun _ => x) = a} := by
    refine ZL.of_one hL ?_
    convert hf.eq hL (sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' a)) : KF V fun _ => a) using 1
    ext s; exact iff_of_eq (congrArg (fun t => f t = a) (funext fun i => by rw [Subsingleton.elim i 0]))
  obtain ⟨y, hy, ky⟩ := hf
  have ky' (z) : z ∈ y ↔ ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (place (f fun _ => x).1).toZFSet := by
    rw [ky]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨s 0, ?_⟩
      rw [show (fun _ => s 0) = s from funext fun i => by rw [Subsingleton.elim i 0] ]; rfl
    · rintro ⟨x, rfl⟩; exact ⟨fun _ => x, rfl⟩
  have pin (x : Iio c) (w : ZFSet.{u}) : ZFSet.pair (place x.1).toZFSet w ∈ y ↔ w = (place (f fun _ => x).1).toZFSet := by
    rw [ky']
    constructor
    · rintro ⟨x', e⟩
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
      rwa [show x = x' from Subtype.ext (place_inj (Ordinal.toZFSet_injective e1))]
    · rintro rfl; exact ⟨x, rfl⟩
  have fc : ZFSet.IsFunc (place c).toZFSet (place c).toZFSet y := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨x, rfl⟩ := (ky' z).mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨mem_kap.mpr ⟨x, rfl⟩, mem_kap.mpr ⟨_, rfl⟩⟩
    · obtain ⟨x, rfl⟩ := mem_kap.mp hz
      exact ⟨_, (pin x _).mpr rfl, fun w hw => (pin x w).mp hw⟩
  have e1 : regr (place c) y = zs c {x | f (fun _ => x) < x} := by
    ext z
    rw [regr, ZFSet.mem_sep, mem_zs]
    constructor
    · rintro ⟨h, w, hw, p⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp h
      obtain rfl := (pin x w).mp p
      exact ⟨x, place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hw), rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact ⟨mem_kap.mpr ⟨x, rfl⟩, _, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr h), (pin x _).mpr rfl⟩
  have e2 (a : Iio c) : fiber (place c) y (place a.1) = zs c {x | f (fun _ => x) = a} := by
    ext z
    rw [fiber, ZFSet.mem_sep, mem_zs]
    constructor
    · rintro ⟨h, p⟩
      obtain ⟨x, rfl⟩ := mem_kap.mp h
      exact ⟨x, (Subtype.ext (place_inj (Ordinal.toZFSet_injective ((pin x _).mp p)))).symm, rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact ⟨mem_kap.mpr ⟨x, rfl⟩, (pin x _).mpr (by rw [show f _ = a from h])⟩
  obtain ⟨a, ha, h⟩ := H.normal y hy fc (by rw [e1]; exact (mem_dfil hL H r1).mp k)
  obtain ⟨x, hx⟩ := place_onto (ha.trans (typein_lt_type _ c))
  subst hx
  have hx : x < c := place_lt.mp ha
  exact ⟨⟨x, hx⟩, (mem_dfil hL H (r2 _)).mpr (by rw [← e2]; exact h)⟩

theorem dfil_neBot : (dfil hL H).NeBot := by
  rw [Filter.neBot_iff]
  intro e
  have : (∅ : Set (Iio c)) ∈ dfil hL H := by rw [e]; exact Filter.mem_bot
  obtain ⟨Y, -, h2, h3⟩ := this
  obtain rfl := subset_empty_iff.mp h3
  refine H.empty ?_
  convert h2 using 1
  ext z; rw [mem_zs]; simp

omit hL H in
theorem sn_init {Ω : Type u} (t : Fin (n+1) → Ω) : sn (t ∘ Fin.castSucc) (t (Fin.last n)) = t := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]

/-- **The structure of the functions and relations of L_δ[V] on κ**: no numbers, δ any limit of limit ordinals. -/
def dm : Measured (Iio c) where
  fn _ := {f | KF V f}
  rel _ := {R | RL V R}
  D := dfil hL H
  neBot := dfil_neBot hL H
  coord := fun i => sfun_co hL i
  comp := fun hf hg => SFun.comp hL hf hg
  lt := fun hf hg => KF.lt hL hf hg
  compl := fun h => RL.compl hL h
  inter := fun h k => RL.inter hL h k
  pull := fun h hg => RL.comp hL h hg
  tail := tail_dfil hL H
  decide := fun h s => fil_dich hL H (RL.sec hL h s)
  amen := fun {n R} h => by
    have := (rl_sect hL h).2
    have e : {s : Fin n → Iio c | {x | sn s x ∈ R} ∈ dfil hL H} = {s | zs c {x | sn s x ∈ R} ∈ V} := Set.ext fun s => mem_dfil hL H (RL.sec hL h s)
    rw [e]; exact this
  press := fun {n f} hf => by
    classical
    haveI := dfil_neBot hL H
    obtain ⟨a₀, -⟩ := Filter.nonempty_of_mem (f := dfil hL H) Filter.univ_mem
    have hf : KF V f := hf
    -- f(s, x) = a, as a relation of s, a, x
    have g : RL V {t : Fin (n+2) → Iio c | f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _))) = t (Fin.last n).castSucc} := by
      refine KF.eq hL (f := fun t : Fin (n+2) → Iio c => f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _)))) ?_ (sfun_co hL _)
      have := SFun.re hL hf (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _) : Fin (n+1) → Fin (n+2))
      have e : (fun t : Fin (n+2) → Iio c => f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _)))) =
          fun t => f (t ∘ (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _) : Fin (n+1) → Fin (n+2))) := by
        funext t; refine congrArg f (funext fun i => ?_); refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
      rw [e]; exact this
    have sec (s : Fin n → Iio c) (a : Iio c) : {x | sn (sn s a) x ∈ {t : Fin (n+2) → Iio c |
        f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _))) = t (Fin.last n).castSucc}} = {x | f (sn s x) = a} := by
      ext x; simp [sn]
    have P0 := (rl_sect hL g).2
    let P (s : Fin n → Iio c) (a : Iio c) : Prop := zs c {x | f (sn s x) = a} ∈ V
    have zP (s a) : ZL V {x | f (sn s x) = a} := by rw [← sec]; exact RL.sec hL g _
    have hP : RL V {t : Fin (n+1) → Iio c | P (t ∘ Fin.castSucc) (t (Fin.last n))} := by
      convert P0 using 1
      ext t
      have := sec (t ∘ Fin.castSucc) (t (Fin.last n))
      rw [sn_init] at this
      rw [mem_setOf_eq, mem_setOf_eq, this]
    have uq {s a a'} (h : P s a) (h' : P s a') : a = a' := by
      obtain ⟨x, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem ((mem_dfil hL H (zP s a)).mpr h) ((mem_dfil hL H (zP s a')).mpr h'))
      exact (show f (sn s x) = a from h1).symm.trans h2
    let h (s : Fin n → Iio c) : Iio c := if q : ∃ a, P s a then q.choose else a₀
    have h1 {s a} (k : P s a) : h s = a := by
      have q : ∃ a, P s a := ⟨a, k⟩
      change (if q : ∃ a, P s a then q.choose else a₀) = a
      rw [dif_pos q]; exact uq q.choose_spec k
    have h2 {s} (k : ¬ ∃ a, P s a) : h s = a₀ := dif_neg k
    refine ⟨h, KF.of_graph hL ?_, fun s k => ?_⟩
    · have e1 : RL V {t : Fin (n+1) → Iio c | ∃ a, P (t ∘ Fin.castSucc) a} := by
        have := RL.reindex hL (RL.ex hL hP) (Fin.castSucc : Fin n → Fin (n+1))
        convert this using 1
        ext t
        refine exists_congr fun a => iff_of_eq ?_
        change P _ _ = P _ _
        congr 1
        · funext i; simp [sn]
        · simp [sn]
      have e2 : RL V {t : Fin (n+1) → Iio c | t (Fin.last n) = a₀} :=
        KF.eq hL (sfun_co hL (Fin.last n) : KF V fun t => t (Fin.last n)) (sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' a₀)) : KF V fun _ => a₀)
      have := RL.union hL hP (RL.inter hL (RL.compl hL e1) e2)
      convert this using 1
      ext t
      constructor
      · intro e
        by_cases q : ∃ a, P (t ∘ Fin.castSucc) a
        · obtain ⟨a, ha⟩ := id q
          refine .inl ?_
          change P _ (t (Fin.last n))
          rw [show t (Fin.last n) = a from (show t (Fin.last n) = h _ from e).trans (h1 ha)]; exact ha
        · exact .inr ⟨q, (show t (Fin.last n) = h _ from e).trans (h2 q)⟩
      · rintro (k | ⟨q, e⟩)
        · exact (h1 k).symm
        · exact (show t (Fin.last n) = a₀ from e).trans (h2 q).symm
    · have hs : KF V fun t : Fin 1 → Iio c => f (sn s (t 0)) := by
        have := SFun.comp hL hf (n := 1) (g := fun i t => (sn (fun i (_ : Fin 1 → Iio c) => s i) (fun t : Fin 1 → Iio c => t 0) :
          Fin (n+1) → (Fin 1 → Iio c) → Iio c) i t) (Fin.lastCases (by simp only [sn, Fin.snoc_last]; exact sfun_co hL 0) fun i => by
            simp only [sn, Fin.snoc_castSucc]; exact sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' (s i))))
        have e : (fun t : Fin 1 → Iio c => f (sn s (t 0))) = fun t => f fun i => (sn (fun i (_ : Fin 1 → Iio c) => s i) (fun t : Fin 1 → Iio c => t 0) :
            Fin (n+1) → (Fin 1 → Iio c) → Iio c) i t := by
          funext t; refine congrArg f (funext fun i => ?_); refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
        rw [e]; exact this
      obtain ⟨a, ha⟩ := fil_press hL H hs k
      have := h1 ((mem_dfil hL H (zP s a)).mp ha)
      rw [this]; exact ha

theorem dm_constants : (dm hL H).Constants := fun a => sfun_cst hL (lev_mono (typein_lt_type _ c).le (place_lev' a))

end Measure
end LogicUnity.CrossRepo.MainCoitPart
