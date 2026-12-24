import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldAgree

/-!
# If δ is closed, the image is closed

`exists_H`: the set of the triples ((x, y), b·x + y) with b·x + y < s is in the level b + ω·(s+2) of L[V], for b > 0 (used with s = b·b).
`image_mul`: δ is closed and j keeps bounded formulas; then j(b)·j(b) ≤ j(b·b) for b < δ. `iterate_closed`: **so for closed δ the iterate of (L_δ[V], ∈, V), if it is well-founded, is a level L_δ'[V'] with closed δ'.**
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert
open PlainMeas.Jh (Nice hi_L)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- (x, y) is before (x', y'). -/
def Lxx (x y x' y' : ZFSet.{u}) : Prop := x ∈ x' ∨ x = x' ∧ y ∈ y'

/-- h is an attempt at the recursion that gives b·x + y at (x, y). -/
def Att (X : Set ZFSet.{u}) (b h : ZFSet.{u}) : Prop := ∀ x y z : X, ZFSet.pair (ZFSet.pair x.1 y.1) z.1 ∈ h →
  (∀ x' y' : X, y'.1 ∈ b → Lxx x'.1 y'.1 x.1 y.1 → ∃ z' : X, ZFSet.pair (ZFSet.pair x'.1 y'.1) z'.1 ∈ h) ∧
    ∀ z' : X, z'.1 ∈ z.1 ↔ ∃ x' y' : X, y'.1 ∈ b ∧ Lxx x'.1 y'.1 x.1 y.1 ∧ ZFSet.pair (ZFSet.pair x'.1 y'.1) z'.1 ∈ h

set_option maxRecDepth 4000 in
theorem un_att : Un.{u} 2 fun _ X v => Att X (v 0).1 (v 1).1 := by
  unfold Att Lxx; ul

theorem lex_lt {b x y x' y' : Ordinal.{u}} (hy' : y' < b) (h : x' < x ∨ x' = x ∧ y' < y) : b * x' + y' < b * x + y := by
  rcases h with h | ⟨rfl, h⟩
  · calc b * x' + y' < b * x' + b := (add_lt_add_iff_left _).mpr hy'
      _ = b * Order.succ x' := (mul_succ b x').symm
      _ ≤ b * x := mul_le_mul_right (Order.succ_le_of_lt h) _
      _ ≤ _ := le_self_add
  · exact (add_lt_add_iff_left _).mpr h

theorem lex_div {b x y w : Ordinal.{u}} (hy : y < b) (h : w < b * x + y) : ∃ x' y', y' < b ∧ (x' < x ∨ x' = x ∧ y' < y) ∧ w = b * x' + y' := by
  have b0 : b ≠ 0 := (zero_le.trans_lt hy).ne'
  refine ⟨w / b, w % b, mod_lt _ b0, ?_, (div_add_mod w b).symm⟩
  have h1 : w < b * Order.succ x := by rw [mul_succ]; exact h.trans ((add_lt_add_iff_left _).mpr hy)
  rcases (Order.lt_succ_iff.mp ((Ordinal.lt_mul_iff_div_lt b0).mp h1)).lt_or_eq with l | l
  · exact .inl l
  · refine .inr ⟨l, ?_⟩
    rw [← div_add_mod w b, l] at h
    exact (add_lt_add_iff_left _).mp h

/-- **An attempt has the right values.** -/
theorem att_val {X : Set ZFSet.{u}} (t : Trans' X) {b : Ordinal.{u}} (hb : b.toZFSet ∈ X) {h : ZFSet.{u}} (hh : Att X b.toZFSet h) (s : Ordinal.{u}) :
    ∀ x y, y < b → b * x + y = s → ∀ z, x.toZFSet ∈ X → y.toZFSet ∈ X → z ∈ X → ZFSet.pair (ZFSet.pair x.toZFSet y.toZFSet) z ∈ h → z = s.toZFSet := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
  rintro x y hyb rfl z hx hy hz m
  obtain ⟨h1, h2⟩ := hh ⟨_, hx⟩ ⟨_, hy⟩ ⟨z, hz⟩ m
  have lt {x' y' : Ordinal.{u}} : Lxx x'.toZFSet y'.toZFSet x.toZFSet y.toZFSet ↔ x' < x ∨ x' = x ∧ y' < y :=
    or_congr ozm (and_congr ⟨fun e => Ordinal.toZFSet_injective e, fun e => e ▸ rfl⟩ ozm)
  have mx {x' y' : Ordinal.{u}} (l : x' < x ∨ x' = x ∧ y' < y) : x'.toZFSet ∈ X := by
    rcases l with l | ⟨rfl, -⟩
    · exact t _ hx _ (ozm.mpr l)
    · exact hx
  have my {y' : Ordinal.{u}} (l : y' < b) : y'.toZFSet ∈ X := t _ hb _ (ozm.mpr l)
  ext w
  constructor
  · intro hw
    obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩, h3, h4, h5⟩ := (h2 ⟨w, t _ hz _ hw⟩).mp hw
    obtain ⟨y', ly, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h3
    obtain ⟨x', rfl⟩ : ∃ o : Ordinal.{u}, x' = o.toZFSet := by
      rcases h4 with h4 | ⟨h4, -⟩
      · obtain ⟨o, -, e⟩ := Ordinal.mem_toZFSet_iff.mp h4; exact ⟨o, e.symm⟩
      · exact ⟨x, h4⟩
    have l := lex_lt ly (lt.mp h4)
    rw [ih _ l x' y' ly rfl w hx' hy' (t _ hz _ hw) h5]
    exact ozm.mpr l
  · intro hw
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
    obtain ⟨x', y', ly, l, rfl⟩ := lex_div hyb ho
    obtain ⟨z', hz'⟩ := h1 ⟨_, mx l⟩ ⟨_, my ly⟩ (ozm.mpr ly) (lt.mpr l)
    have e := ih _ ho x' y' ly rfl z'.1 (mx l) (my ly) z'.2 hz'
    have := (h2 z').mpr ⟨⟨_, mx l⟩, ⟨_, my ly⟩, ozm.mpr ly, lt.mpr l, hz'⟩
    rw [e] at this; exact this

/-- H is the set of the triples ((x, y), b·x + y) with b·x + y < s. -/
def IsH (b s : Ordinal.{u}) (H : ZFSet.{u}) : Prop := ∀ q, q ∈ H ↔ ∃ x y : Ordinal.{u}, y < b ∧ b * x + y < s ∧ q = ZFSet.pair (ZFSet.pair x.toZFSet y.toZFSet) (b * x + y).toZFSet

theorem IsH.pair {b s : Ordinal.{u}} {H : ZFSet.{u}} (h : IsH b s H) {x y z : ZFSet.{u}} : ZFSet.pair (ZFSet.pair x y) z ∈ H ↔
    ∃ x' y' : Ordinal.{u}, y' < b ∧ b * x' + y' < s ∧ x = x'.toZFSet ∧ y = y'.toZFSet ∧ z = (b * x' + y').toZFSet := by
  rw [h]
  refine exists_congr fun x' => exists_congr fun y' => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [ZFSet.pair_inj, ZFSet.pair_inj, and_assoc]

theorem IsH.att {X : Set ZFSet.{u}} (t : Trans' X) {b s : Ordinal.{u}} {H : ZFSet.{u}} (h : IsH b s H) (hX : ∀ o < s, o.toZFSet ∈ X) : Att X b.toZFSet H := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ m
  obtain ⟨x, y, ly, ls, rfl, rfl, rfl⟩ := h.pair.mp m
  have lt {x' y' : Ordinal.{u}} : Lxx x'.toZFSet y'.toZFSet x.toZFSet y.toZFSet ↔ x' < x ∨ x' = x ∧ y' < y :=
    or_congr ozm (and_congr ⟨fun e => Ordinal.toZFSet_injective e, fun e => e ▸ rfl⟩ ozm)
  have od {x' : ZFSet.{u}} {y' : ZFSet.{u}} (l : Lxx x' y' x.toZFSet y.toZFSet) : ∃ o : Ordinal.{u}, x' = o.toZFSet := by
    rcases l with h4 | ⟨h4, -⟩
    · obtain ⟨o, -, e⟩ := Ordinal.mem_toZFSet_iff.mp h4; exact ⟨o, e.symm⟩
    · exact ⟨x, h4⟩
  constructor
  · rintro ⟨x', hx'⟩ ⟨y', hy'⟩ h3 h4
    obtain ⟨y', ly', rfl⟩ := Ordinal.mem_toZFSet_iff.mp h3
    obtain ⟨x', rfl⟩ := od h4
    have l := lex_lt ly' (lt.mp h4)
    exact ⟨⟨_, hX _ (l.trans ls)⟩, h.pair.mpr ⟨x', y', ly', l.trans ls, rfl, rfl, rfl⟩⟩
  · rintro ⟨w, hw⟩
    constructor
    · intro hw
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
      obtain ⟨x', y', ly', l, rfl⟩ := lex_div ly ho
      have mx : x'.toZFSet ∈ X := by
        rcases l with l | ⟨rfl, -⟩
        · exact t _ hx _ (ozm.mpr l)
        · exact hx
      have my : y'.toZFSet ∈ X := by
        rcases le_or_gt b (b * x + y) with c | c
        · exact hX _ (ly'.trans_le (c.trans ls.le))
        · refine hX _ (lt_of_le_of_lt (le_add_left le_rfl) (ho.trans ls))
      exact ⟨⟨_, mx⟩, ⟨_, my⟩, ozm.mpr ly', lt.mpr l, h.pair.mpr ⟨x', y', ly', ho.trans ls, rfl, rfl, rfl⟩⟩
    · rintro ⟨⟨x', hx'⟩, ⟨y', hy'⟩, h3, h4, h5⟩
      obtain ⟨x', y', ly', -, rfl, rfl, rfl⟩ := h.pair.mp h5
      exact ozm.mpr (lex_lt ly' (lt.mp h4))

/-- Pairs with entries below the parameters, in some attempt. -/
def Sm (X : Set ZFSet.{u}) (q s b : ZFSet.{u}) : Prop := ∃ h : X, Att X b h.1 ∧ q ∈ h.1 ∧ ∃ x y z : X, q = ZFSet.pair (ZFSet.pair x.1 y.1) z.1 ∧ x.1 ∈ s ∧ y.1 ∈ b ∧ z.1 ∈ s

theorem un_sm : Un.{u} 3 fun _ X v => Sm X (v 0).1 (v 1).1 (v 2).1 := by
  unfold Sm
  refine Un.ex (Un.and (un_att.ren ![2, 3]) ?_)
  ul

/-- **The set of these triples is in the hierarchy.** -/
theorem exists_H (V : Set ZFSet.{u}) {b : Ordinal.{u}} (b0 : 0 < b) (s : Ordinal.{u}) : ∃ H ∈ Lev V (b + ω * (s + 2)), IsH b s H := by
  have lm (t : Ordinal.{u}) : Order.IsSuccLimit (b + ω * (t + 1)) := by
    rw [mul_add, mul_one, ← add_assoc]; exact Ordinal.isSuccLimit_add _ isSuccLimit_omega0
  have up (t : Ordinal.{u}) : b + ω * (t + 1) < b + ω * (t + 2) := by
    refine (add_lt_add_iff_left _).mpr ((mul_lt_mul_iff_right₀ omega0_pos).mpr ((add_lt_add_iff_left _).mpr ?_))
    exact_mod_cast Nat.lt_succ_self 1
  have two (t : Ordinal.{u}) : t + 1 + 1 = t + 2 := by rw [add_assoc, one_add_one_eq_two]
  have os {o t : Ordinal.{u}} (h : o ≤ t) : o.toZFSet ∈ Lev V (b + ω * (t + 1)) := by
    refine (ord_mem _ _).mpr (h.trans_lt ?_)
    calc t < t + 1 := lt_add_of_pos_right _ one_pos
      _ ≤ ω * (t + 1) := le_mul_of_one_le_left bot_le (Order.one_le_iff_pos.mpr omega0_pos)
      _ ≤ _ := le_add_left le_rfl
  have ob (t : Ordinal.{u}) : b.toZFSet ∈ Lev V (b + ω * (t + 1)) := (ord_mem _ _).mpr (lt_add_of_pos_right _ (mul_pos omega0_pos (zero_le.trans_lt (lt_add_of_pos_right t one_pos))))
  have cut (t : Ordinal.{u}) {y : ZFSet.{u}} (h : y ∈ Lev V (Order.succ (b + ω * (t + 1)))) : y ∈ Lev V (b + ω * (t + 2)) := lev_mono (Order.succ_le_of_lt (up t)) h
  induction s using Ordinal.limitRecOn with
  | zero => exact ⟨∅, cut 0 (lev_mono (Order.le_succ _) ((hi_L V).nice (lm 0)).emp), fun q => ⟨fun h => absurd h (ZFSet.notMem_empty _), fun ⟨_, _, _, h, _⟩ => absurd h not_lt_zero⟩⟩
  | add_one t ih =>
    obtain ⟨H, hH, k⟩ := ih
    have N := (hi_L V).nice (lm (t + 1))
    have hH' : H ∈ Lev V (b + ω * (t + 1 + 1)) := by rw [two]; exact hH
    let q := ZFSet.pair (ZFSet.pair (t / b).toZFSet (t % b).toZFSet) t.toZFSet
    have ht : t ≤ t + 1 := le_self_add
    have hq : q ∈ Lev V (b + ω * (t + 1 + 1)) := N.pair (N.pair (os ((show t / b ≤ t from Ordinal.div_le_of_le_mul (le_mul_of_one_le_left bot_le (Order.one_le_iff_pos.mpr b0))).trans ht)) (os ((show t % b ≤ t from Ordinal.mod_le t b).trans ht))) (os ht)
    obtain ⟨H', hH', k'⟩ := Dl.cut (V := V) (a := b + ω * (t + 1 + 1)) (Q := fun w => w ∈ H ∨ w = q) ((Dl.memc hH' 0).or (Dl.eqc hq 0))
    refine ⟨H', cut _ hH', fun w => (k' w).trans ⟨fun ⟨_, h⟩ => ?_, fun ⟨x, y, ly, l, e⟩ => ?_⟩⟩
    · rcases h with h | rfl
      · obtain ⟨x, y, ly, l, e⟩ := (k w).mp h
        exact ⟨x, y, ly, l.trans (lt_add_of_pos_right _ one_pos), e⟩
      · exact ⟨t / b, t % b, mod_lt _ b0.ne', by rw [div_add_mod]; exact lt_add_of_pos_right _ one_pos, by rw [div_add_mod]⟩
    · rcases (Order.lt_succ_iff.mp (by rwa [Order.succ_eq_add_one]) : b * x + y ≤ t).lt_or_eq with l | l
      · have : w ∈ H := (k w).mpr ⟨x, y, ly, l, e⟩
        exact ⟨N.tr _ ‹H ∈ Lev V (b + ω * (t + 1 + 1))› _ this, .inl this⟩
      · have h1 : t / b = x := by rw [← l, mul_add_div _ b0.ne', div_eq_zero_of_lt ly, add_zero]
        have h2 : t % b = y := by rw [← l, mul_add_mod_self, mod_eq_of_lt ly]
        have : w = q := by rw [e]; simp only [q, h1, h2, l]
        exact ⟨this ▸ hq, .inr this⟩
  | limit s hs ih =>
    have N := (hi_L V).nice (lm s)
    have t := N.tr
    obtain ⟨φ, kφ⟩ := un_sm.{u}
    have D : Dl V (Lev V (b + ω * (s + 1))) 3 fun v => Sm (Lev V (b + ω * (s + 1))) (v 0).1 (v 1).1 (v 2).1 := (Df.of φ).congr fun v => kφ _ _ N v
    have D1 := Df.fixN (n := 1) (k := 2) D ![⟨_, os (le_refl s)⟩, ⟨_, ob s⟩]
    obtain ⟨H, hH, k⟩ := Dl.cut (V := V) (a := b + ω * (s + 1)) (Q := fun w => Sm (Lev V (b + ω * (s + 1))) w s.toZFSet b.toZFSet) D1
    refine ⟨H, cut _ hH, fun w => (k w).trans ⟨?_, ?_⟩⟩
    · rintro ⟨-, h, h1, h2, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, rfl, h3, h4, h5⟩
      obtain ⟨x, lx, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h3
      obtain ⟨y, ly, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h4
      have e := att_val t (ob s) h1 _ x y ly rfl z hx hy hz h2
      subst e
      exact ⟨x, y, ly, ozm.mp h5, rfl⟩
    · rintro ⟨x, y, ly, l, rfl⟩
      have l' := hs.succ_lt l
      obtain ⟨H', h1, h2⟩ := ih _ l'
      have h1 : H' ∈ Lev V (b + ω * (s + 1)) := by
        refine lev_mono (add_le_add_right (mul_le_mul_right ?_ _) _) h1
        have := hs.succ_lt (hs.succ_lt l')
        rw [Order.succ_eq_add_one, Order.succ_eq_add_one, two] at this
        exact this.le.trans le_self_add
      have m : ZFSet.pair (ZFSet.pair x.toZFSet y.toZFSet) (b * x + y).toZFSet ∈ H' := (h2 _).mpr ⟨x, y, ly, Order.lt_succ _, rfl⟩
      have xs : x < s := lt_of_le_of_lt ((le_mul_of_one_le_left bot_le (Order.one_le_iff_pos.mpr b0)).trans le_self_add) l
      refine ⟨t _ h1 _ m, ⟨H', h1⟩, h2.att t (fun o ho => os (ho.trans l').le), m, ⟨_, os xs.le⟩, ⟨_, t _ (ob s) _ (ozm.mpr ly)⟩, ⟨_, os l.le⟩, rfl, ozm.mpr xs, ozm.mpr ly, ozm.mpr l⟩

/-! ### Transfer -/

/-- h is increasing from the pairs of elements of b into g. -/
def Inc (X : Set ZFSet.{u}) (h b g : ZFSet.{u}) : Prop := (∀ x y : X, x.1 ∈ b → y.1 ∈ b → ∃ z : X, z.1 ∈ g ∧ ZFSet.pair (ZFSet.pair x.1 y.1) z.1 ∈ h) ∧
  ∀ x y z x' y' z' : X, ZFSet.pair (ZFSet.pair x.1 y.1) z.1 ∈ h → ZFSet.pair (ZFSet.pair x'.1 y'.1) z'.1 ∈ h → Lxx x.1 y.1 x'.1 y'.1 → z.1 ∈ z'.1

set_option maxRecDepth 4000 in
theorem un_inc : Un.{u} 3 fun _ X v => Inc X (v 0).1 (v 1).1 (v 2).1 := by
  unfold Inc Lxx; ul

theorem inc_sound {X : Set ZFSet.{u}} (t : Trans' X) {b g : Ordinal.{u}} {h : ZFSet.{u}} (hb : b.toZFSet ∈ X) (_ : g.toZFSet ∈ X) (k : Inc X h b.toZFSet g.toZFSet) : b * b ≤ g := by
  obtain ⟨k1, k2⟩ := k
  have mb {x : Ordinal.{u}} (l : x < b) : x.toZFSet ∈ X := t _ hb _ (ozm.mpr l)
  have key (s : Ordinal.{u}) : ∀ x y (_ : x < b) (_ : y < b), b * x + y = s → ∀ z : Ordinal.{u}, z.toZFSet ∈ X → ZFSet.pair (ZFSet.pair x.toZFSet y.toZFSet) z.toZFSet ∈ h → s ≤ z := by
    induction s using WellFoundedLT.induction with
    | ind s ih =>
    rintro x y lx ly rfl z hz m
    refine le_of_forall_lt fun w hw => ?_
    obtain ⟨x', y', ly', l, rfl⟩ := lex_div ly hw
    have lx' : x' < b := l.elim (fun l => l.trans lx) fun l => l.1 ▸ lx
    obtain ⟨⟨z', hz'⟩, h1, h2⟩ := k1 ⟨_, mb lx'⟩ ⟨_, mb ly'⟩ (ozm.mpr lx') (ozm.mpr ly')
    obtain ⟨z', -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
    refine (ih _ hw x' y' lx' ly' rfl z' hz' h2).trans_lt (ozm.mp (k2 ⟨_, mb lx'⟩ ⟨_, mb ly'⟩ ⟨_, hz'⟩ ⟨_, mb lx⟩ ⟨_, mb ly⟩ ⟨_, hz⟩ h2 m ?_))
    exact l.imp ozm.mpr fun l => ⟨congrArg Ordinal.toZFSet l.1, ozm.mpr l.2⟩
  refine le_of_forall_lt fun w hw => ?_
  have b0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hw; exact not_lt_zero hw
  have lx : w / b < b := (Ordinal.lt_mul_iff_div_lt b0).mp hw
  have ly := mod_lt w b0
  obtain ⟨⟨z, hz⟩, h1, h2⟩ := k1 ⟨_, mb lx⟩ ⟨_, mb ly⟩ (ozm.mpr lx) (ozm.mpr ly)
  obtain ⟨z, lz, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
  exact (key _ _ _ lx ly (div_add_mod w b) z hz h2).trans_lt lz

section Image
variable {V V' T : Set ZFSet.{u}} {δ : Ordinal.{u}} (hδ : Closed δ) {j : Lev V δ → T} (hj : Bdd V V' j)
include hδ hj

/-- **j(b)·j(b) ≤ j(b·b).** -/
theorem image_mul {b : Ordinal.{u}} (hb : b < δ) (b0 : 0 < b) : ∃ hg : b * b < δ, ∀ b' g' : Ordinal.{u}, (j (od V hb)).1 = b'.toZFSet → (j (od V hg)).1 = g'.toZFSet → b' * b' ≤ g' := by
  have hg := hδ.mul hb hb
  refine ⟨hg, fun b' g' e1 e2 => ?_⟩
  have O := omc_of_closed hδ
  have LE := O.limit
  obtain ⟨H, hH, k⟩ := exists_H V b0 (b * b)
  have hγ : Order.IsSuccLimit (b + ω * (b * b + 2)) := by
    rw [← one_add_one_eq_two, ← add_assoc, mul_add, mul_one, ← add_assoc]; exact Ordinal.isSuccLimit_add _ isSuccLimit_omega0
  have g2 : b * b + 2 < δ := by
    have := LE.succ_lt (LE.succ_lt hg)
    rwa [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] at this
  have γδ : b + ω * (b * b + 2) < δ := hδ.add hb (O.mul g2)
  have gγ : b * b < b + ω * (b * b + 2) := by
    calc b * b < b * b + 2 := lt_add_of_pos_right _ two_pos
      _ ≤ ω * (b * b + 2) := le_mul_of_one_le_left bot_le (Order.one_le_iff_pos.mpr omega0_pos)
      _ ≤ _ := le_add_left le_rfl
  have bγ : b < b + ω * (b * b + 2) := lt_add_of_pos_right _ (mul_pos omega0_pos (zero_le.trans_lt (lt_add_of_pos_right (b * b) two_pos)))
  generalize b + ω * (b * b + 2) = γ at hH hγ γδ gγ bγ
  obtain ⟨B, hB, kB⟩ := lev_set V γ
  let B' : Lev V δ := ⟨B, lev_mono (LE.succ_lt γδ).le hB⟩
  let H' : Lev V δ := ⟨H, lev_mono γδ.le hH⟩
  have eB : Lev V γ = {z | z ∈ B'.1} := Set.ext fun z => (kB z).symm
  have N : Nice V {z | z ∈ B'.1} := eB ▸ (hi_L V).nice hγ
  have m0 : H'.1 ∈ B'.1 := (kB _).mpr hH
  have m1 : (od V hb).1 ∈ B'.1 := (kB _).mpr ((ord_mem _ _).mpr bγ)
  have m2 : (od V hg).1 ∈ B'.1 := (kB _).mpr ((ord_mem _ _).mpr gγ)
  have oB {o : Ordinal.{u}} (h : o < γ) : o.toZFSet ∈ B'.1 := (kB _).mpr ((ord_mem _ _).mpr h)
  have inc : Inc {z | z ∈ B'.1} H b.toZFSet (b * b).toZFSet := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h1 h2
      obtain ⟨x, lx, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
      obtain ⟨y, ly, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h2
      have l : b * x + y < b * b := by
        calc b * x + y < b * x + b := (add_lt_add_iff_left _).mpr ly
          _ = b * Order.succ x := (mul_succ b x).symm
          _ ≤ b * b := mul_le_mul_right (Order.succ_le_of_lt lx) _
      exact ⟨⟨_, oB (l.trans gγ)⟩, ozm.mpr l, k.pair.mpr ⟨x, y, ly, l, rfl, rfl, rfl⟩⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨x', hx'⟩ ⟨y', hy'⟩ ⟨z', hz'⟩ h1 h2 h3
      obtain ⟨x, y, ly, -, rfl, rfl, rfl⟩ := k.pair.mp h1
      obtain ⟨x', y', ly', -, rfl, rfl, rfl⟩ := k.pair.mp h2
      exact ozm.mpr (lex_lt ly (h3.imp ozm.mp fun h => ⟨Ordinal.toZFSet_injective h.1, ozm.mp h.2⟩))
  have mm : ∀ i, ((![H', od V hb, od V hg] : Fin 3 → Lev V δ) i).1 ∈ B'.1 := by intro i; fin_cases i; exacts [m0, m1, m2]
  have tr := (Un.transfer hj un_inc N ![H', od V hb, od V hg] mm).mp inc
  have tr : Inc {z | z ∈ (j B').1} (j H').1 (j (od V hb)).1 (j (od V hg)).1 := tr
  have n1 := hj.mem.mp m1
  have n2 := hj.mem.mp m2
  rw [e1] at tr n1
  rw [e2] at tr n2
  exact inc_sound (hj.trans N.tr) n1 n2 tr
end Image

/-- An ordinal above ω that is closed under squares is closed. -/
theorem closed_of_sq {d : Ordinal.{u}} (h : ω < d) (sq : ∀ x < d, x * x < d) : Closed d := by
  have p : IsPrincipal (· * ·) d := fun x y hx hy => by
    have m : max x y < d := max_lt hx hy
    exact (mul_le_mul' (le_max_left x y) (le_max_right x y)).trans_lt (sq _ m)
  rcases isPrincipal_mul_iff_le_two_or_omega0_opow_opow.mp p with h2 | ⟨a, rfl⟩
  · exact absurd (h.trans_le h2) (not_lt.mpr (by exact_mod_cast (natCast_lt_omega0 2).le))
  · refine closed_opow.mpr ⟨a, pos_iff_ne_zero.mpr ?_, rfl⟩
    rintro rfl
    have h : ω < (ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (0 : Ordinal.{u})) := h
    rw [opow_zero, opow_one] at h; exact lt_irrefl _ h

/-! ### The iterate -/

section Iterate
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I : Type u} [LinearOrder I]

/-- **If δ is closed and M_I is isomorphic to a level L_δ'[V'], then δ' is closed.** -/
theorem iterate_closed (hc : Closed (typeLT A)) {V' : Set ZFSet.{u}} {δ' : Ordinal.{u}} (i : Iso (dS hE.lims H I) (levZ V' δ')) : Closed δ' := by
  let j : Lev V (typeLT A) → Lev V' δ' := fun x => i.e (cst hE H I x)
  have hj : Bdd V V' j := cst_bdd hE H i
  have LE := hE.limit
  -- cofinal
  have cof (y : Lev V' δ') : ∃ b, ∃ hb : b < typeLT A, ∀ b' : Ordinal.{u}, (j (od V hb)).1 = b'.toZFSet → y.1 ∈ Lev V' b' := by
    obtain ⟨p, rfl⟩ := i.e.surjective y
    obtain ⟨x, hx⟩ := cst_cofinal hE H p
    have hx : (i.e p).1 ∈ (j x).1 := (i.mem _ _).mp hx
    obtain ⟨b, hb, h2⟩ := lev_lt LE x.2
    refine ⟨b, hb, fun b' e => ?_⟩
    obtain ⟨β, e1, e2⟩ := image_lev hE hj hb
    obtain rfl := Ordinal.toZFSet_injective (e1.symm.trans e)
    obtain ⟨B, hB, kB⟩ := lev_set V b
    let B' : Lev V (typeLT A) := ⟨B, lev_mono (LE.succ_lt hb).le hB⟩
    have tB : Trans' {z | z ∈ B'.1} := fun x hx z hz => (kB z).mpr (lev_transitive (V := V) b x ((kB x).mp hx) z hz)
    exact (e2 B' kB _).mp (hj.trans tB _ (hj.mem.mp ((kB _).mpr h2)) _ hx)
  have img {b : Ordinal.{u}} (hb : b < typeLT A) : ∃ b' < δ', (j (od V hb)).1 = b'.toZFSet := by
    obtain ⟨β, e1, -⟩ := image_lev hE hj hb
    refine ⟨β, ?_, e1⟩
    have := (j (od V hb)).2
    rw [e1] at this; exact (ord_mem _ _).mp this
  have mono {b d : Ordinal.{u}} (hb : b < typeLT A) (hd : d < typeLT A) (l : b < d) {b' d' : Ordinal.{u}} (e : (j (od V hb)).1 = b'.toZFSet) (e' : (j (od V hd)).1 = d'.toZFSet) : b' < d' := by
    have := hj.mem.mp (show (od V hb).1 ∈ (od V hd).1 from ozm.mpr l)
    rw [e, e'] at this; exact ozm.mp this
  -- ω < κ' ≤ δ'
  have wA : ω < typeLT A := (omega_lt hE.lims H).trans (typein_lt_type _ c)
  have le (b : Ordinal.{u}) : ∀ (hb : b < typeLT A) (b' : Ordinal.{u}), (j (od V hb)).1 = b'.toZFSet → b ≤ b' := by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
    intro hb b' e
    refine le_of_forall_lt fun x hx => ?_
    obtain ⟨x', -, ex⟩ := img (hx.trans hb)
    exact (ih x hx (hx.trans hb) x' ex).trans_lt (mono _ hb hx ex e)
  obtain ⟨w', hw, ew⟩ := img wA
  refine closed_of_sq ((le _ wA w' ew).trans_lt hw) fun x hx => ?_
  obtain ⟨b, hb, k⟩ := cof ⟨x.toZFSet, (ord_mem _ _).mpr hx⟩
  obtain ⟨b', -, eb⟩ := img hb
  have xb : x < b' := (ord_mem _ _).mp (k b' eb)
  have b0 : 0 < b := by
    rcases eq_zero_or_pos b with rfl | h
    · have : (j (od V hb)).1 = ∅ := by
        refine (ZFSet.eq_empty _).mpr fun z hz => ?_
        have bd : Bd.{u+1} 1 fun S x => ∀ z, S.E z (x 0) → False := by bdf
        exact (hj.bd bd ![od V hb]).mp (fun z (hz : z ∈ (0 : Ordinal.{u}).toZFSet) => by rw [Ordinal.toZFSet_zero] at hz; exact ZFSet.notMem_empty _ hz) z hz
      rw [eb, ← Ordinal.toZFSet_zero] at this
      rw [Ordinal.toZFSet_injective this] at xb; exact absurd xb not_lt_zero
    · exact h
  obtain ⟨hg, h⟩ := image_mul hc hj hb b0
  obtain ⟨g', lg, eg⟩ := img hg
  exact ((mul_le_mul' xb.le xb.le).trans (h b' g' eb eg)).trans_lt lg
end Iterate

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
