import MeasInLow

/-!
# Multiplication by ω from the left

b ↦ ω·b on κ is a set of L_δ[V] (`om_lev`; `fun_lev`, `fun_set`: a general criterion for such functions). `kom`: this function in M_I. It keeps order, sums,
indecomposable elements and points in both directions (`kom_lt`, `kom_add`, `kom_ind`, `kom_point`), fixes each point κ_i (`kom_pt`), and it moves 1 to ω (`kom_jk`).
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench
open LogicUnity.CrossRepo.MainMeasIn (Sums ido_iff ido_pow)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section Sets
variable {V : Set ZFSet.{u}}

/-- f is the function F below y. -/
def IsF (F : Ordinal.{u} → Ordinal.{u}) (f : ZFSet.{u}) (y : Ordinal.{u}) : Prop := ∀ z, z ∈ f ↔ ∃ b < y, z = ZFSet.pair b.toZFSet (F b).toZFSet

theorem IsF.vl {F : Ordinal.{u} → Ordinal.{u}} {f : ZFSet.{u}} {y : Ordinal.{u}} (h : IsF F f y) {a w : ZFSet.{u}} :
    ZFSet.pair a w ∈ f ↔ ∃ b < y, a = b.toZFSet ∧ w = (F b).toZFSet := by
  rw [h]; exact exists_congr fun b => and_congr_right fun _ => ZFSet.pair_inj

/-- **Levels of functions**: if a bounded formula with a parameter k holds of the parts of F below ordinals, and all its solutions are parts of F, then the
parts of F are in the levels. -/
theorem fun_lev {F : Ordinal.{u} → Ordinal.{u}} {Q : ∀ S : Str.{u+1}, S.M → S.M → Prop} (hQ : Bd 2 fun S t => Q S (t 0) (t 1)) {k : ZFSet.{u}} {y₀ e : Ordinal.{u}}
    (h1 : ∀ f : ZFSet.{u}, Q (ZV V) f k → ∀ b < y₀, ∀ w : ZFSet.{u}, ZFSet.pair b.toZFSet w ∈ f → w = (F b).toZFSet) (h2 : ∀ f, ∀ y ≤ y₀, IsF F f y → Q (ZV V) f k)
    (hk : k ∈ Lev V e) (hy : y₀ ≤ e) (hp : ∀ b < y₀, ZFSet.pair b.toZFSet (F b).toZFSet ∈ Lev V e) : ∀ y ≤ y₀, ∃ f ∈ Lev V (e + y + 1), IsF F f y := by
  intro y
  induction y using Ordinal.limitRecOn with
  | zero =>
    intro _
    refine ⟨∅, ?_, fun z => iff_of_false (ZFSet.notMem_empty z) fun ⟨b, hb, _⟩ => not_lt_zero hb⟩
    have := (ord_mem (V := V) (e + 0 + 1) 0).mpr (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ_of_le zero_le)
    rwa [Ordinal.toZFSet_zero] at this
  | add_one b ih =>
    intro hb
    rw [← Order.succ_eq_add_one] at hb ⊢
    have lb : b < y₀ := (Order.lt_succ b).trans_le hb
    obtain ⟨f, hf, q⟩ := ih lb.le
    refine ⟨insert (ZFSet.pair b.toZFSet (F b).toZFSet) f, ?_, fun z => ?_⟩
    · have := lev_insert (lev_mono (by rw [add_assoc]; exact le_self_add) (hp b lb)) hf
      rw [Order.succ_eq_add_one] at this
      rwa [Order.succ_eq_add_one, ← add_assoc e b 1]
    · rw [ZFSet.mem_insert_iff, q]
      constructor
      · rintro (rfl | ⟨b', h, rfl⟩)
        exacts [⟨b, Order.lt_succ b, rfl⟩, ⟨b', h.trans (Order.lt_succ b), rfl⟩]
      · rintro ⟨b', h, rfl⟩
        rcases (Order.lt_succ_iff.mp h).lt_or_eq with l | rfl
        exacts [.inr ⟨b', l, rfl⟩, .inl rfl]
  | limit y hl ih =>
    intro hy'
    have hR : Bd.{u+1} 4 fun S t => Q S (t 3) (t 1) ∧ (S.E (t 0) (t 3) ∧ S.So (t 3) fun b w => S.E b (t 2) ∧ S.Pr (t 0) b w) :=
      ((hQ.rename (k := 4) ![3, 1]).congr fun S x => Iff.rfl).and ((Bd.mem (vr 0) (vr 3)).and
        (bd_so (n := 4) (f := fun _ t => t 3) (T := fun S t b w => S.E b (t 2) ∧ S.Pr (t 0) b w) (vr 3) ((Bd.mem (vr 6) (vr 2)).and (bd_pr (vr 0) (vr 6) (vr 7)))))
    have pos : 0 < y := hl.bot_lt
    have m1 : k ∈ Lev V (e + y) := lev_mono le_self_add hk
    have m2 : y.toZFSet ∈ Lev V (e + y) := (ord_mem _ _).mpr ((hy'.trans hy).trans_lt (by conv_lhs => rw [← add_zero e]
                                                                                          exact (add_lt_add_iff_left e).mpr pos))
    have D := Df.fix (Df.fix (Df.ex (n := 3) (Q := fun (t : Fin 3 → Lev V (e + y)) (f : Lev V (e + y)) =>
      Q (ZV V) f.1 (t 1).1 ∧ ((ZV V).E (t 0).1 f.1 ∧ (ZV V).So f.1 fun b w => (ZV V).E b (t 2).1 ∧ (ZV V).Pr (t 0).1 b w)) (hR.dl (V := V) (e + y))) (⟨_, m2⟩ : Lev V (e + y))) (⟨_, m1⟩ : Lev V (e + y))
    obtain ⟨g, hg, q⟩ := Dl.cut (V := V) (a := e + y) (Q := fun z => ∃ f : Lev V (e + y), Q (ZV V) f.1 k ∧ ((ZV V).E z f.1 ∧ (ZV V).So f.1 fun b w =>
      (ZV V).E b y.toZFSet ∧ (ZV V).Pr z b w)) (D.congr fun t => Iff.rfl)
    refine ⟨g, by rwa [Order.succ_eq_add_one] at hg, fun z => (q z).trans ?_⟩
    constructor
    · rintro ⟨-, ⟨f, hf⟩, k1, k2, k3⟩
      obtain ⟨b, w, k4, k5, k6⟩ := Str.so_iff.mp k3
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp k5
      exact ⟨b, hb, by rw [prZ.mp k6, h1 f k1 b (hb.trans_le hy') w (vlZ.mp k4)]⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' : Order.succ b < y := hl.succ_lt hb
      obtain ⟨f, hf, q⟩ := ih _ hb' (hb'.le.trans hy')
      have lf : e + Order.succ b + 1 ≤ e + y := by
        rw [add_assoc, ← Order.succ_eq_add_one]; exact (add_le_add_iff_left e).mpr (hl.succ_lt hb').le
      have pf := (q _).mpr ⟨b, Order.lt_succ b, rfl⟩
      exact ⟨lev_mono le_self_add (hp b (hb.trans_le hy')), ⟨f, lev_mono lf hf⟩, h2 f _ (hb'.le.trans hy') q, pf, Str.so_iff.mpr ⟨_, _, vlZ.mpr pf, Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, prZ.mpr rfl⟩⟩

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
/-- **The function F on κ is in L_δ[V]**, if a bounded formula with the parameter κ describes its parts. -/
theorem fun_set {F : Ordinal.{u} → Ordinal.{u}} {Q : ∀ S : Str.{u+1}, S.M → S.M → Prop} (hQ : Bd 2 fun S t => Q S (t 0) (t 1)) (hF : ∀ b < place c, F b < place c)
    (h1 : ∀ f : ZFSet.{u}, Q (ZV V) f (place c).toZFSet → ∀ b < place c, ∀ w : ZFSet.{u}, ZFSet.pair b.toZFSet w ∈ f → w = (F b).toZFSet)
    (h2 : ∀ f, ∀ y ≤ place c, IsF F f y → Q (ZV V) f (place c).toZFSet) : ∃ X ∈ Lev V (typeLT A), IsF F X (place c) := by
  have kl := kap_lim hE H
  have two := kap_two hE H
  have pos := kap_pos hE H
  have lt2 : place c < place c + place c := by
    conv_lhs => rw [← add_zero (place c)]
    exact (add_lt_add_iff_left _).mpr pos
  obtain ⟨p, hp, ep⟩ := lev_cut (V := V) (a := place c + place c) (eq' 0 0 : Rel.F 1) Fin.elim0
  have hp' : p ∈ Lev V (typeLT A) := lev_mono (Order.succ_le_of_lt two) hp
  have pm (z) : z ∈ p ↔ z ∈ Lev V (place c + place c) := (ep z).trans ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  have bG : Bd.{u+1} 3 fun S t => ∃ f, S.E f (t 0) ∧ (Q S f (t 1) ∧ (S.E (t 2) f ∧ S.So f fun b w => S.E b (t 1) ∧ S.Pr (t 2) b w)) :=
    Bd.ex (Q := fun S t f => Q S f (t 1) ∧ (S.E (t 2) f ∧ S.So f fun b w => S.E b (t 1) ∧ S.Pr (t 2) b w)) (vr 0)
      (((hQ.rename (k := 4) ![3, 1]).congr fun S x => Iff.rfl).and ((Bd.mem (vr 2) (vr 3)).and
        (bd_so (n := 4) (f := fun _ t => t 3) (T := fun S t b w => S.E b (t 1) ∧ S.Pr (t 2) b w) (vr 3) ((Bd.mem (vr 6) (vr 1)).and (bd_pr (vr 2) (vr 6) (vr 7))))))
  obtain ⟨g, hg, eg⟩ := sfun_sep (c := c) (n := 0) (k := 2) hE (F := fun i _ => (![p, (place c).toZFSet] : Fin 2 → ZFSet.{u}) i)
    (fun i => sfun_const₀ hE (by fin_cases i; exacts [hp', lev_kap hE])) (sfun_const₀ hE hp') bG
  refine ⟨g Fin.elim0, hg.into _, fun z => (eg _ z).trans ?_⟩
  change z ∈ p ∧ (∃ f, f ∈ p ∧ (Q (ZV V) f (place c).toZFSet ∧ (z ∈ f ∧ (ZV V).So f fun b w => b ∈ (place c).toZFSet ∧ (ZV V).Pr z b w))) ↔ _
  constructor
  · rintro ⟨-, f, -, hf, -, h⟩
    obtain ⟨b', w, k1, hb', k2⟩ := Str.so_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb'
    exact ⟨b, hb, by rw [prZ.mp k2, h1 f hf b hb w (vlZ.mp k1)]⟩
  · rintro ⟨b, hb, rfl⟩
    have hsb := kap_nomax hE H hb
    have pr (b) (hb : b < place c) : ZFSet.pair b.toZFSet (F b).toZFSet ∈ Lev V (Order.succ (place c)) := by
      obtain ⟨e, he, q⟩ := pair_kap hE H hb (hF b hb)
      exact lev_mono (he.le.trans (Order.le_succ _)) q
    obtain ⟨f, hf, kf⟩ := fun_lev (V := V) (y₀ := Order.succ b) hQ (fun f hf b' hb' => h1 f hf b' (hb'.trans hsb)) (fun f y hy => h2 f y (hy.trans hsb.le))
      ((ord_mem _ _).mpr (Order.lt_succ (place c))) (hsb.le.trans (Order.le_succ _)) (fun b' hb' => pr b' (hb'.trans hsb)) _ le_rfl
    have kb := (kf _).mpr ⟨b, Order.lt_succ b, rfl⟩
    refine ⟨(pm _).mpr (lev_mono (Order.succ_le_of_lt lt2) (pr b hb)), f, (pm _).mpr (lev_mono ?_ hf), h2 f _ hsb.le kf, kb,
      Str.so_iff.mpr ⟨_, _, vlZ.mpr kb, Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, prZ.mpr rfl⟩⟩
    rw [Order.succ_eq_add_one, add_assoc, add_assoc]
    refine (add_le_add_iff_left _).mpr ?_
    rw [← add_assoc]
    have h1' : (1 : Ordinal.{u}) < place c := by exact_mod_cast nat_kap hE H 1
    exact (kap_add hE H (kap_add hE H h1' hsb) h1').le

/-! ### ω·b -/

/-- No limit z has w < z ≤ v: so v < w + ω. -/
def Str.Nr (S : Str.{v}) (w x : S.M) : Prop := ¬ (S.E w x ∧ S.Dr 1 x) ∧ ∀ z, S.E z x → S.E w z → ¬ S.Dr 1 z

theorem bd_nr {n : ℕ} {f g : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hg : Vr n g) : Bd n fun S t => S.Nr (f S t) (g S t) := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg
  have : Bd.{v} 2 fun S t => S.Nr (t 0) (t 1) :=
    ((Bd.mem (vr 0) (vr 1)).and (bd_dr 1 (vr 1))).not.and (Bd.all (Q := fun S t z => S.E (t 0) z → ¬ S.Dr 1 z) (vr 1) ((Bd.mem (vr 0) (vr 2)).imp (bd_dr 1 (vr 2)).not))
  exact (this.rename ![i, j]).congr fun S x => by rw [hi, hj]; exact Iff.rfl

theorem nrZ (w x : Ordinal.{u}) : (ZV V).Nr w.toZFSet x.toZFSet ↔ x < w + ω := by
  have key : (ZV V).Nr w.toZFSet x.toZFSet ↔ ∀ z ≤ x, w < z → ¬ Der 1 z := by
    constructor
    · rintro ⟨k1, k2⟩ z hz lz dz
      rcases hz.lt_or_eq with l | rfl
      · exact k2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) (Ordinal.toZFSet_mem_toZFSet_iff.mpr lz) ((drZ 1 z).mpr dz)
      · exact k1 ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr lz, (drZ 1 z).mpr dz⟩
    · intro k
      refine ⟨fun ⟨k1, k2⟩ => k x le_rfl (Ordinal.toZFSet_mem_toZFSet_iff.mp k1) ((drZ 1 x).mp k2), fun z hz lz dz => ?_⟩
      obtain ⟨z, hz', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      exact k z hz'.le (Ordinal.toZFSet_mem_toZFSet_iff.mp lz) ((drZ 1 z).mp dz)
  rw [key]
  constructor
  · intro k
    by_contra l
    exact k (w + ω) (not_lt.mp l) (by conv_lhs => rw [← add_zero w]
                                      exact (add_lt_add_iff_left w).mpr omega0_pos) ((der_one _).mpr (isSuccLimit_add w isSuccLimit_omega0))
  · intro l z hz lz dz
    have e : w + (z - w) = z := Ordinal.add_sub_cancel_of_le lz.le
    have l2 : z - w < ω := (add_lt_add_iff_left w).mp (by rw [e]; exact hz.trans_lt l)
    obtain ⟨n, hn⟩ := lt_omega0.mp l2
    have lm := (der_one z).mp dz
    rw [← e, hn] at lm lz
    cases n with
    | zero => rw [Nat.cast_zero, add_zero] at lz; exact lt_irrefl _ lz
    | succ n =>
      rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one] at lm
      exact absurd lm (Order.not_isSuccLimit_succ _)

/-- f is a part of the function b ↦ ω·b, for values up to k. -/
def Str.Om (S : Str.{v}) (f k : S.M) : Prop := S.Al f fun b y =>
  (∀ x, S.E x y → S.E x k ∧ S.So f fun b' w => S.E b' b ∧ S.Nr w x) ∧ ∀ b', S.E b' b → S.So f fun b'' w => b'' = b' ∧ ∀ x, S.E x k → S.Nr w x → S.E x y

theorem bd_om : Bd.{v} 2 fun S t => S.Om (t 0) (t 1) := by
  refine bd_al (T := fun S t b y => (∀ x, S.E x y → S.E x (t 1) ∧ S.So (t 0) fun b' w => S.E b' b ∧ S.Nr w x) ∧
    ∀ b', S.E b' b → S.So (t 0) fun b'' w => b'' = b' ∧ ∀ x, S.E x (t 1) → S.Nr w x → S.E x y) (vr 0)
    ((Bd.all (n := 6) (Q := fun S t x => S.E x (t 1) ∧ S.So (t 0) fun b' w => S.E b' (t 4) ∧ S.Nr w x) (vr 5) ?_).and
      (Bd.all (n := 6) (Q := fun S t b' => S.So (t 0) fun b'' w => b'' = b' ∧ ∀ x, S.E x (t 1) → S.Nr w x → S.E x (t 5)) (vr 4) ?_))
  · exact (Bd.mem (vr 6) (vr 1)).and (bd_so (n := 7) (f := fun _ t => t 0) (T := fun S t b' w => S.E b' (t 4) ∧ S.Nr w (t 6)) (vr 0) ((Bd.mem (vr 9) (vr 4)).and (bd_nr (vr 10) (vr 6))))
  · exact bd_so (n := 7) (f := fun _ t => t 0) (T := fun S t b'' w => b'' = t 6 ∧ ∀ x, S.E x (t 1) → S.Nr w x → S.E x (t 5)) (vr 0) ((Bd.eq (vr 9) (vr 6)).and
      (Bd.all (n := 11) (Q := fun S t x => S.Nr (t 10) x → S.E x (t 5)) (vr 1) ((bd_nr (vr 10) (vr 11)).imp (.mem (vr 11) (vr 5)))))

theorem lt_om {x b : Ordinal.{u}} : x < ω * b ↔ ∃ b' < b, x < ω * b' + ω := by
  constructor
  · intro h
    exact ⟨x / ω, (Ordinal.lt_mul_iff_div_lt omega0_ne_zero).mp h, by
      have := Ordinal.lt_mul_succ_div x omega0_ne_zero
      rwa [Ordinal.mul_succ] at this⟩
  · rintro ⟨b', hb, h⟩
    rw [← Ordinal.mul_succ] at h
    exact h.trans_le (mul_le_mul_right (Order.succ_le_of_lt hb) _)

include hE H in
theorem om_kap {b : Ordinal.{u}} (hb : b < place c) : ω * b < place c := by
  obtain ⟨p, hp, l, d⟩ := ind_unb hE H b hb
  obtain ⟨p', hp', l', d'⟩ := ind_unb hE H p hp
  obtain ⟨a, rfl⟩ := (ido_iff p).mp d
  obtain ⟨a', rfl⟩ := (ido_iff p').mp d'
  have l' := (opow_lt_opow_iff_right one_lt_omega0).mp l'
  refine lt_of_le_of_lt ?_ hp'
  calc ω * b ≤ ω * ω ^ a := mul_le_mul_right l.le _
    _ = ω ^ (1 + a) := by rw [opow_add, opow_one]
    _ ≤ ω ^ a' := opow_le_opow_right omega0_pos (by
      refine le_trans ?_ (Order.add_one_le_of_lt l')
      rcases lt_or_ge a ω with h | h
      · obtain ⟨n, rfl⟩ := lt_omega0.mp h
        exact_mod_cast (Nat.add_comm 1 n).le
      · rw [one_add_of_omega0_le h]; exact le_self_add)

include hE H in
/-- **b ↦ ω·b on κ is in L_δ[V].** -/
theorem om_lev : ∃ X ∈ Lev V (typeLT A), IsF (fun b => ω * b) X (place c) := by
  refine fun_set hE H (Q := fun S f k => S.Om f k) bd_om (fun b hb => om_kap hE H hb) (fun f hf b => ?_) fun f y hy k => ?_
  · have h := Str.al_iff.mp hf
    induction b using WellFoundedLT.induction with
    | _ b ih =>
      intro hb y hy
      obtain ⟨h1, h2⟩ := h _ _ (vlZ.mpr hy)
      ext x
      constructor
      · intro hx
        obtain ⟨k1, k2⟩ := h1 x hx
        obtain ⟨x, hx', rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show x ∈ (place c).toZFSet from k1)
        obtain ⟨b', w, k3, k4, k5⟩ := Str.so_iff.mp k2
        obtain ⟨b', hb', rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show b' ∈ b.toZFSet from k4)
        rw [ih b' hb' (hb'.trans hb) w (vlZ.mp k3), nrZ] at k5
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_om.mpr ⟨b', hb', k5⟩)
      · intro hx
        obtain ⟨x, hx', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        obtain ⟨b', hb', l⟩ := lt_om.mp hx'
        obtain ⟨b'', w, k3, rfl, k5⟩ := Str.so_iff.mp (h2 b'.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb'))
        refine k5 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hx'.trans (om_kap hE H hb))) ?_
        rw [ih b' hb' (hb'.trans hb) w (vlZ.mp k3), nrZ]; exact l
  · refine Str.al_iff.mpr fun a w h => ?_
    obtain ⟨b, hb, rfl, rfl⟩ := k.vl.mp (vlZ.mp h)
    refine ⟨fun x hx => ?_, fun b' hb' => ?_⟩
    · obtain ⟨x, hx', rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show x ∈ (ω * b).toZFSet from hx)
      obtain ⟨b', hb', l⟩ := lt_om.mp hx'
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hx'.trans (om_kap hE H (hb.trans_le hy))), Str.so_iff.mpr ⟨b'.toZFSet, (ω * b').toZFSet, vlZ.mpr (k.vl.mpr ⟨b', hb'.trans hb, rfl, rfl⟩),
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hb', (nrZ _ _).mpr l⟩⟩
    · obtain ⟨b', hb₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show b' ∈ b.toZFSet from hb')
      refine Str.so_iff.mpr ⟨_, (ω * b').toZFSet, vlZ.mpr (k.vl.mpr ⟨b', hb₁.trans hb, rfl, rfl⟩), rfl, fun x hx l => ?_⟩
      obtain ⟨x, hx', rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show x ∈ (place c).toZFSet from hx)
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_om.mpr ⟨b', hb₁, (nrZ _ _).mp l⟩)
end Sets
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.om_lev
