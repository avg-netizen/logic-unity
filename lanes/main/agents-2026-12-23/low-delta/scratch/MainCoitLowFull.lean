import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldImg

/-!
# One bounded formula that recognises levels

A nice set X is full (`Full`) if it has certificates for all formula-terms over each of its elements, and for their values. This is said by closure conditions, one for each clause of the syntax, so it is one
formula. In a full nice set, y is a definable subset of u iff there is a certificate (`full_iff`). The levels at limits of limits are full (`full_lev`).

`exists_lvF`: **there is one bounded formula Θ(z, Y, B) such that, for each class V, Θ(z, Y, B) implies that z is a level of V, and for each δ with ω·δ = δ and b < δ there are Y, B in L_δ[V] with
Θ(L_b[V], Y, B).** There is no κ in it, and no numbers for sets.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Low
open Set Ordinal FirstOrder Cardinal
open Rel Dir Dir.Cld
open PlainMeas.Jh (Nice Hi LL LL_mul FD FT VT p1 p2 cco cop ccm cfr cun RV RF kTz kMem kSing kBig kImp kAll kNeg kDif kAnd kEx kSep tSep Just Ru
  rf_exists rf_sound rv_exists rv_sound val_cert just_val cst_low sep_cst hi_L sys_L exists_Y IsY fd_eq fd_knows co_mem co_eq co_big co_imp co_all)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Certificates for terms -/

/-- A certificate for "t is the code of a variable-term over u". -/
def VC (_ X : Set ZFSet.{u}) (u t : ZFSet.{u}) : Prop := ∃ c : X, (∀ q : X, q.1 ∈ c.1 → RV X u c.1 q.1) ∧ t ∈ c.1
/-- A certificate for "t is the code of a formula-term over u". -/
def FC (_ X : Set ZFSet.{u}) (u t : ZFSet.{u}) : Prop := ∃ c d : X, (∀ q : X, q.1 ∈ c.1 → RV X u c.1 q.1) ∧ (∀ q : X, q.1 ∈ d.1 → RF X u c.1 d.1 q.1) ∧ t ∈ d.1
/-- A certificate for the value of the formula-term t. -/
def LC (V X : Set ZFSet.{u}) (u t : ZFSet.{u}) : Prop := ∃ e y : X, Just V X e.1 ∧ ZFSet.pair (kSep u t) (ZFSet.pair ∅ y.1) ∈ e.1

/-- **X has all certificates.** -/
def Full (V X : Set ZFSet.{u}) : Prop := ∀ u : X,
  ((∀ a : X, a.1 ∈ u.1 → VC V X u.1 (cco a.1)) ∧ VC V X u.1 (cop .fst) ∧ ∀ t : X, VC V X u.1 t.1 → VC V X u.1 (ccm t.1 (cop .snd))) ∧
  (FC V X u.1 kTz ∧ (∀ s t : X, VC V X u.1 s.1 → VC V X u.1 t.1 → FC V X u.1 (kMem s.1 t.1) ∧ FC V X u.1 (kMem s.1 (kSing t.1))) ∧ (∀ t : X, VC V X u.1 t.1 → FC V X u.1 (kBig t.1)) ∧
    (∀ s t : X, FC V X u.1 s.1 → FC V X u.1 t.1 → FC V X u.1 (kImp s.1 t.1)) ∧ ∀ t : X, FC V X u.1 t.1 → FC V X u.1 (kAll u.1 t.1)) ∧
  ∀ t : X, FC V X u.1 t.1 → LC V X u.1 t.1

section UnF
variable {n : ℕ} {f g : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → ZFSet.{u}}

theorem un_two {R : ∀ (_ _ : Set ZFSet.{u}) (_ _ : ZFSet.{u}), Prop} (h : Un 2 fun V X v => R V X (v 0).1 (v 1).1) (hf : Cld.UFn n f) (hg : Cld.UFn n g) : Un n fun V X v => R V X (f V X v) (g V X v) := by
  refine un_sub (R := fun V X v x => R V X (f V X v) x) (un_sub (R := fun V X v x => R V X x (v (Fin.last n)).1) ?_ hf.up) hg
  refine (h.ren (![Fin.last (n+1), (Fin.last n).castSucc] : Fin 2 → Fin (n+2))).congr fun V X _ v => Iff.rfl

theorem un_vc (hf : Cld.UFn n f) (hg : Cld.UFn n g) : Un n fun V X v => VC V X (f V X v) (g V X v) := un_two (by unfold VC; simp only [RV]; ul) hf hg
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem un_fc (hf : Cld.UFn n f) (hg : Cld.UFn n g) : Un n fun V X v => FC V X (f V X v) (g V X v) :=
  un_two (by unfold FC; simp only [RV, RF, kMem, kNeg, kDif, kSing, kTz, kBig, kImp, kAnd, kAll, kEx]; ul) hf hg
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem un_lc (hf : Cld.UFn n f) (hg : Cld.UFn n g) : Un n fun V X v => LC V X (f V X v) (g V X v) := un_two (by unfold LC; simp only [Just, Ru, kSep, kSing]; ul) hf hg
theorem un_crt2 (hf : Cld.UFn n f) (hg : Cld.UFn n g) : Un n fun V X v => Crt V X (f V X v) (g V X v) := un_two un_crt hf hg
end UnF

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- Fullness is given by one formula. -/
theorem un_full : Un.{u} 0 fun V X _ => Full V X := by
  unfold Full
  simp only [kMem, kNeg, kDif, kSing, kTz, kBig, kImp, kAnd, kAll, kEx]
  repeat' (first
    | with_reducible refine un_vc ?_ ?_
    | with_reducible refine un_fc ?_ ?_
    | with_reducible refine un_lc ?_ ?_
    | with_reducible refine Un.and ?_ ?_
    | with_reducible refine Un.all ?_
    | with_reducible refine Un.imp ?_ ?_
    | ul)

section Use
variable {V X : Set ZFSet.{u}} (N : Nice V X) (h : Full V X)
include N h

theorem full_vc {u : ZFSet.{u}} (hu : u ∈ X) {τ : PlainMeas.Jh.Tm.{u}} (k : VT u τ) : VC V X u (PlainMeas.Jh.code τ) := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h ⟨u, hu⟩
  have mm {t : ZFSet.{u}} (k : VC V X u t) : t ∈ X := by obtain ⟨c, -, m⟩ := k; exact N.tr _ c.2 _ m
  induction k with
  | con a ha => exact h1 ⟨a, N.tr _ hu _ ha⟩ ha
  | fst => exact h2
  | nxt t _ ih => exact h3 ⟨_, mm ih⟩ ih

theorem full_fc {u : ZFSet.{u}} (hu : u ∈ X) {τ : PlainMeas.Jh.Tm.{u}} (k : FT u τ) : FC V X u (PlainMeas.Jh.code τ) := by
  obtain ⟨-, ⟨h1, h2, h3, h4, h5⟩, -⟩ := h ⟨u, hu⟩
  have mv {t : ZFSet.{u}} (k : VC V X u t) : t ∈ X := by obtain ⟨c, -, m⟩ := k; exact N.tr _ c.2 _ m
  have mm {t : ZFSet.{u}} (k : FC V X u t) : t ∈ X := by obtain ⟨c, d, -, -, m⟩ := k; exact N.tr _ d.2 _ m
  have v {τ} (k : VT u τ) := full_vc N h hu k
  induction k with
  | bot => exact h1
  | mem a b ha hb => rw [co_mem]; exact (h2 ⟨_, mv (v ha)⟩ ⟨_, mv (v hb)⟩ (v ha) (v hb)).1
  | eq a b ha hb => rw [co_eq]; exact (h2 ⟨_, mv (v ha)⟩ ⟨_, mv (v hb)⟩ (v ha) (v hb)).2
  | big a ha => rw [co_big]; exact h3 ⟨_, mv (v ha)⟩ (v ha)
  | imp a b _ _ i j => rw [co_imp]; exact h4 ⟨_, mm i⟩ ⟨_, mm j⟩ i j
  | all a _ i => rw [co_all]; exact h5 ⟨_, mm i⟩ i

/-- **In a full nice set the definable subsets are those with a certificate.** -/
theorem full_iff {y u : ZFSet.{u}} (hu : u ∈ X) : y ∈ FD V u ↔ y ∈ X ∧ Crt V X y u := by
  refine ⟨?_, fun k => crt_sound N k.2⟩
  rintro ⟨τ, k, rfl⟩
  have fc := full_fc N h hu k
  have mc : PlainMeas.Jh.code τ ∈ X := by obtain ⟨c, d, -, -, m⟩ := fc; exact N.tr _ d.2 _ m
  obtain ⟨e, y, J, m⟩ := (h ⟨u, hu⟩).2.2 ⟨_, mc⟩ fc
  have ey : y.1 = PlainMeas.Jh.val V (tSep u τ) ∅ := just_val N e.2 J (tSep u τ) _ _ m
  rw [← ey]
  obtain ⟨c, d, c1, d1, m'⟩ := fc
  exact ⟨y.2, c, d, ⟨_, mc⟩, e, c1, d1, m', J, m⟩
end Use

/-- **The levels at limits of limits are full.** -/
theorem full_lev {V : Set ZFSet.{u}} {γ : Ordinal.{u}} (hγ : LL γ) : Full V (Lev V γ) := by
  have H := hi_L V
  have N := H.nice hγ.lim
  intro u
  have v1 {τ} (k : VT u.1 τ) : VC V (Lev V γ) u.1 (PlainMeas.Jh.code τ) := by obtain ⟨c, h1, h2, h3⟩ := rv_exists H hγ.lim u.2 k; exact ⟨⟨c, h1⟩, h2, h3⟩
  have v2 {t} (k : VC V (Lev V γ) u.1 t) : ∃ τ, VT u.1 τ ∧ PlainMeas.Jh.code τ = t := by obtain ⟨c, h1, h2⟩ := k; exact rv_sound N.tr c.2 h1 t h2
  have f1 {τ} (k : FT u.1 τ) : FC V (Lev V γ) u.1 (PlainMeas.Jh.code τ) := by obtain ⟨c, h1, d, h2, h3, h4, h5⟩ := rf_exists H hγ.lim u.2 k; exact ⟨⟨c, h1⟩, ⟨d, h2⟩, h3, h4, h5⟩
  have f2 {t} (k : FC V (Lev V γ) u.1 t) : ∃ τ, FT u.1 τ ∧ PlainMeas.Jh.code τ = t := by obtain ⟨c, d, h1, h2, h3⟩ := k; exact rf_sound N.tr c.2 d.2 h1 h2 t h3
  refine ⟨⟨fun a ha => v1 (.con a.1 ha), v1 .fst, fun t k => ?_⟩, ⟨f1 .bot, fun s t k k' => ?_, fun t k => ?_, fun s t k k' => ?_, fun t k => ?_⟩, fun t k => ?_⟩
  · obtain ⟨τ, h, e⟩ := v2 k; rw [← e]; exact v1 (.nxt τ h)
  · obtain ⟨τ, h, e⟩ := v2 k; obtain ⟨τ', h', e'⟩ := v2 k'
    rw [← e, ← e', ← co_mem, ← co_eq]; exact ⟨f1 (.mem _ _ h h'), f1 (.eq _ _ h h')⟩
  · obtain ⟨τ, h, e⟩ := v2 k; rw [← e, ← co_big]; exact f1 (.big _ h)
  · obtain ⟨τ, h, e⟩ := f2 k; obtain ⟨τ', h', e'⟩ := f2 k'
    rw [← e, ← e', ← co_imp]; exact f1 (.imp _ _ h h')
  · obtain ⟨τ, h, e⟩ := f2 k; rw [← e, ← co_all]; exact f1 (.all _ h)
  · obtain ⟨τ, h, e⟩ := f2 k
    obtain ⟨w, w1, w2, w3⟩ := val_cert H hγ _ (cst_low H u.2 (sep_cst h))
    exact ⟨⟨w, w1⟩, ⟨_, (N.parts (N.parts (N.tr _ w1 _ w3)).2).2⟩, w2, by rw [← e]; exact w3⟩

/-! ### Sets of levels -/

/-- Each element z of Y consists of the definable subsets of the elements of Y in z. -/
def Gd (V X : Set ZFSet.{u}) (Y : ZFSet.{u}) : Prop := ∀ z : X, z.1 ∈ Y → ∀ y : X, y.1 ∈ z.1 ↔ ∃ w : X, w.1 ∈ Y ∧ w.1 ∈ z.1 ∧ Crt V X y.1 w.1

theorem un_gd : Un.{u} 1 fun V X v => Gd V X (v 0).1 := by
  unfold Gd
  ul
  exact un_crt.ren ![2, 3]

/-- **The elements of Y are levels.** -/
theorem gd_sound {V X : Set ZFSet.{u}} (N : Nice V X) (h : Full V X) {Y : ZFSet.{u}} (hY : Y ∈ X) (g : Gd V X Y) (z : ZFSet.{u}) : z ∈ Y → ∃ β, ∀ x, x ∈ z ↔ x ∈ Lev V β := by
  classical
  induction z using ZFSet.inductionOn with
  | _ z ih =>
    intro hz
    have mz := N.tr _ hY _ hz
    let I := {w : ZFSet.{u} // w ∈ z ∧ w ∈ Y}
    haveI : Small.{u} I := small_of_injective (β := {w // w ∈ z}) (f := fun w : I => ⟨w.1, w.2.1⟩) fun _ _ h => Subtype.ext (congrArg (fun z => z.1) h)
    let f (w : I) : Ordinal.{u} := (ih w.1 w.2.1 w.2.2).choose
    have hf (w : I) : ∀ x, x ∈ w.1 ↔ x ∈ Lev V (f w) := (ih w.1 w.2.1 w.2.2).choose_spec
    have fd (w : I) (y : ZFSet.{u}) : y ∈ FD V w.1 ↔ y ∈ Lev V (Order.succ (f w)) := by rw [fd_eq (U := Lev V (f w)) (hf w) (lev_transitive _), ← lev_succ]
    have bdd : BddAbove (range fun w => Order.succ (f w)) := Ordinal.bddAbove_of_small
    refine ⟨⨆ w, Order.succ (f w), fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨w, wY, wz, c⟩ := (g ⟨z, mz⟩ hz ⟨x, N.tr _ mz _ hx⟩).mp hx
      exact lev_mono (le_ciSup bdd ⟨w.1, wz, wY⟩) ((fd ⟨w.1, wz, wY⟩ x).mp (crt_sound N c))
    · obtain ⟨b, hb, k⟩ := mem_lev.mp hx
      haveI : Nonempty I := by
        by_contra c
        haveI := not_nonempty_iff.mp c
        rw [ciSup_of_empty] at hb; exact absurd hb not_lt_bot
      obtain ⟨w, hw⟩ := exists_lt_of_lt_ciSup hb
      rw [← lev_succ] at k
      have k := (fd w x).mpr (lev_mono (Order.succ_le_succ_iff.mpr (Order.lt_succ_iff.mp hw)) k)
      have mw := N.tr _ mz _ w.2.1
      obtain ⟨mx, c⟩ := (full_iff N h mw).mp k
      exact (g ⟨z, mz⟩ hz ⟨x, mx⟩).mpr ⟨⟨w.1, mw⟩, w.2.2, w.2.1, c⟩

/-- The set of the levels below d. -/
theorem gd_lev {V : Set ZFSet.{u}} {d γ : Ordinal.{u}} (hγ : LL γ) {Y : ZFSet.{u}} (hY : Y ∈ Lev V γ) (kY : IsY (Lev V) Y d) : Gd V (Lev V γ) Y := by
  intro z hz y
  refine ⟨gs_lev hγ hY kY z hz y, fun ⟨w, wY, wz, c⟩ => ?_⟩
  obtain ⟨β, hβ, kz⟩ := (kY _).mp hz
  obtain ⟨b, hb, kw⟩ := (kY _).mp wY
  have bβ : b < β := by
    by_contra c
    exact ZFSet.mem_irrefl w.1 ((kw _).mpr (lev_mono (not_lt.mp c) ((kz _).mp wz)))
  have := crt_sound ((hi_L V).nice hγ.lim) c
  rw [fd_eq (U := Lev V b) kw (lev_transitive _), ← lev_succ] at this
  exact (kz _).mpr (lev_mono (Order.succ_le_of_lt bβ) this)

/-! ### The bounded formula -/

/-- B is a full nice set, Y ∈ B is a good set of levels, z ∈ Y. -/
def Lv (V : Set ZFSet.{u}) (z Y B : ZFSet.{u}) : Prop := (Nice V {x | x ∈ B} ∧ Full V {x | x ∈ B}) ∧ Y ∈ B ∧ z ∈ Y ∧ Gd V {x | x ∈ B} Y

/-- **One bounded formula recognises levels.** Variables: z, Y, B. -/
theorem exists_lvF : ∃ Θ : Fm 3, (∀ (V : Set ZFSet.{u}) (z Y B : ZFSet.{u}), Θ.Sat (ZV V) ![z, Y, B] ↔ Lv V z Y B) ∧
    (∀ (V : Set ZFSet.{u}) (z Y B : ZFSet.{u}), Lv V z Y B → ∃ β, ∀ x, x ∈ z ↔ x ∈ Lev V β) ∧
    ∀ (V : Set ZFSet.{u}) (δ : Ordinal.{u}), Omc δ → ∀ b < δ, ∃ z ∈ Lev V δ, ∃ Y ∈ Lev V δ, ∃ B ∈ Lev V δ, (∀ x, x ∈ z ↔ x ∈ Lev V b) ∧ Lv V z Y B := by
  -- nice, for transitive sets
  have nc : Ud.{u} 0 fun V X _ => (∃ x : X, ∀ z : X, ¬ z.1 ∈ x.1) ∧ (∀ a b : X, ∃ x : X, ∀ z : X, z.1 ∈ x.1 ↔ z.1 = a.1 ∨ z.1 = b.1) ∧
      (∀ a b : X, ∃ x : X, ∀ z : X, z.1 ∈ x.1 ↔ z.1 ∈ a.1 ∧ ¬ z.1 ∈ b.1) ∧ ∀ a : X, ∃ x : X, ∀ z : X, z.1 ∈ x.1 ↔ z.1 ∈ a.1 ∧ z.1 ∈ V := by udf
  have ncI {V X : Set ZFSet.{u}} (t : Trans' X) : ((∃ x : X, ∀ z : X, ¬ z.1 ∈ x.1) ∧ (∀ a b : X, ∃ x : X, ∀ z : X, z.1 ∈ x.1 ↔ z.1 = a.1 ∨ z.1 = b.1) ∧
      (∀ a b : X, ∃ x : X, ∀ z : X, z.1 ∈ x.1 ↔ z.1 ∈ a.1 ∧ ¬ z.1 ∈ b.1) ∧ ∀ a : X, ∃ x : X, ∀ z : X, z.1 ∈ x.1 ↔ z.1 ∈ a.1 ∧ z.1 ∈ V) ↔ Nice V X := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨t, ?_, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_, fun {a} ha => ?_⟩
      · obtain ⟨x, hx⟩ := h1
        have : x.1 = ∅ := (ZFSet.eq_empty _).mpr fun z hz => hx ⟨z, t _ x.2 _ hz⟩ hz
        exact this ▸ x.2
      · obtain ⟨x, hx⟩ := h2 ⟨a, ha⟩ ⟨b, hb⟩
        have : x.1 = {a, b} := ZFSet.ext fun z => by
          rw [ZFSet.mem_pair]
          exact ⟨fun hz => (hx ⟨z, t _ x.2 _ hz⟩).mp hz, fun hz => (hx ⟨z, hz.elim (fun e => e ▸ ha) fun e => e ▸ hb⟩).mpr hz⟩
        exact this ▸ x.2
      · obtain ⟨x, hx⟩ := h3 ⟨a, ha⟩ ⟨b, hb⟩
        have : x.1 = a \ b := ZFSet.ext fun z => by
          rw [ZFSet.mem_sdiff]
          exact ⟨fun hz => (hx ⟨z, t _ x.2 _ hz⟩).mp hz, fun hz => (hx ⟨z, t _ ha _ hz.1⟩).mpr hz⟩
        exact this ▸ x.2
      · obtain ⟨x, hx⟩ := h4 ⟨a, ha⟩
        have : x.1 = ZFSet.sep (fun z => z ∈ V) a := ZFSet.ext fun z => by
          rw [ZFSet.mem_sep]
          exact ⟨fun hz => (hx ⟨z, t _ x.2 _ hz⟩).mp hz, fun hz => (hx ⟨z, t _ ha _ hz.1⟩).mpr hz⟩
        exact this ▸ x.2
    · intro N
      exact ⟨⟨⟨∅, N.emp⟩, fun z => ZFSet.notMem_empty _⟩, fun a b => ⟨⟨_, N.upr a.2 b.2⟩, fun z => ZFSet.mem_pair⟩, fun a b => ⟨⟨_, N.dif a.2 b.2⟩, fun z => ZFSet.mem_sdiff⟩,
        fun a => ⟨⟨_, N.cap a.2⟩, fun z => ZFSet.mem_sep⟩⟩
  obtain ⟨χ1, k1⟩ := nc
  obtain ⟨χ2, k2⟩ := un_full.{u}
  obtain ⟨χ3, k3⟩ := un_gd.{u}
  obtain ⟨ψ1, l1⟩ := exists_rel.{u} 0 χ1 3 Fin.elim0 2
  obtain ⟨ψ2, l2⟩ := exists_rel.{u} 0 χ2 3 Fin.elim0 2
  obtain ⟨ψ3, l3⟩ := exists_rel.{u} 1 χ3 3 (fun _ => 1) 2
  have bt : Bd.{u+1} 3 fun S x => ∀ a, S.E a (x 2) → ∀ b, S.E b a → S.E b (x 2) := by bdf
  have b (ψ : Fm 3) : Bd.{u+1} 3 fun S x => ψ.Sat S x := ⟨ψ, fun _ _ => Iff.rfl⟩
  have bm : Bd.{u+1} 3 fun S x => S.E (x 1) (x 2) ∧ S.E (x 0) (x 1) := by bdf
  obtain ⟨Θ, hΘ⟩ := bt.and ((b ψ1).and ((b ψ2).and (bm.and (b ψ3))))
  have main (V : Set ZFSet.{u}) (z Y B : ZFSet.{u}) : Θ.Sat (ZV V) ![z, Y, B] ↔ Lv V z Y B := by
    refine (hΘ (ZV V) ![z, Y, B]).symm.trans ?_
    have e1 : ψ1.Sat (ZV V) ![z, Y, B] ↔ In' V {x | x ∈ B} χ1 Fin.elim0 := l1 V {x | x ∈ B} _ _ (fun _ => Iff.rfl) fun i => i.elim0
    have e2 : ψ2.Sat (ZV V) ![z, Y, B] ↔ In' V {x | x ∈ B} χ2 Fin.elim0 := l2 V {x | x ∈ B} _ _ (fun _ => Iff.rfl) fun i => i.elim0
    have e3 (h : Y ∈ B) : ψ3.Sat (ZV V) ![z, Y, B] ↔ In' V {x | x ∈ B} χ3 fun _ => ⟨Y, h⟩ := l3 V {x | x ∈ B} _ _ (fun _ => Iff.rfl) fun _ => rfl
    constructor
    · rintro ⟨h1, h2, h3, ⟨h4, h5⟩, h6⟩
      have t : Trans' {x | x ∈ B} := h1
      have N := (ncI t).mp ((k1 V _ t _).mpr (e1.mp h2))
      exact ⟨⟨N, (k2 V _ N _).mpr (e2.mp h3)⟩, h4, h5, (k3 V _ N _).mpr ((e3 h4).mp h6)⟩
    · rintro ⟨⟨N, h3⟩, h4, h5, h6⟩
      exact ⟨N.tr, e1.mpr ((k1 V _ N.tr _).mp ((ncI N.tr).mpr N)), e2.mpr ((k2 V _ N _).mp h3), ⟨h4, h5⟩, (e3 h4).mpr ((k3 V _ N _).mp h6)⟩
  refine ⟨Θ, main, fun V z Y B h => gd_sound h.1.1 h.1.2 h.2.1 h.2.2.2 z h.2.2.1, fun V δ hδ b hb => ?_⟩
  have LE := hδ.limit
  obtain ⟨Y, hY, kY⟩ := exists_Y (sys_L V) (hi_L V) (fun _ g => fd_knows (hi_L V) g) (Order.succ b)
  have hγ : LL (ω * ω * Order.succ (Order.succ b)) := LL_mul (Order.bot_lt_succ _)
  have γδ : ω * ω * Order.succ (Order.succ b) < δ := hδ.mulw (LE.succ_lt (LE.succ_lt hb))
  generalize ω * ω * Order.succ (Order.succ b) = γ at hY hγ γδ
  obtain ⟨B, hB, kB⟩ := lev_set V γ
  obtain ⟨z, hz, kz⟩ := lev_set V b
  have eB : Lev V γ = {z | z ∈ B} := Set.ext fun z => (kB z).symm
  refine ⟨z, lev_mono (LE.succ_lt hb).le hz, Y, lev_mono γδ.le hY, B, lev_mono (LE.succ_lt γδ).le hB, kz, ⟨eB ▸ (hi_L V).nice hγ.lim, eB ▸ full_lev hγ⟩, (kB _).mpr hY, (kY _).mpr ⟨b, Order.lt_succ b, kz⟩, eB ▸ gd_lev hγ hY kY⟩

end LogicUnity.CrossRepo.MainCoitPart.Low
