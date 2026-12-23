import LogicUnity.CrossRepo.RoadCrossRootMainMeasColIter

/-!
# Addition below κ is a set of L_δ[V]

`Str.Ad S f x`: a bounded formula which says that f is a part of the function b ↦ x + b, closed downwards (`adZ`). `ad_lev`: these functions are in
L_δ[V], at a level that is computed. `kap_add`: κ is closed under addition; proof with one point of the iterate. `add_lev`: the graph of addition
below κ, as a set of pairs ((a, b), a + b), is in L_δ[V].
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-- f is a part of the function b ↦ x + b, closed downwards: each value u at b consists of the elements of x and the values at smaller arguments. -/
def Str.Ad (S : Str.{v}) (f x : S.M) : Prop := S.Al f fun b y =>
  (∀ v, S.E v y → S.E v x ∨ S.So f fun b' w => S.E b' b ∧ w = v) ∧ (∀ v, S.E v x → S.E v y) ∧ ∀ b', S.E b' b → S.So f fun b'' w => b'' = b' ∧ S.E w y

theorem bd_ad {n : ℕ} {f x : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hx : Vr n x) : Bd n fun S t => S.Ad (f S t) (x S t) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hx
  have v {n : ℕ} (i : Fin n) : Vr.{v} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  have : Bd.{v} 2 fun S t => S.Ad (t 0) (t 1) := by
    refine bd_al (T := fun S t b y => (∀ v, S.E v y → S.E v (t 1) ∨ S.So (t 0) fun b' w => S.E b' b ∧ w = v) ∧ (∀ v, S.E v (t 1) → S.E v y) ∧
      ∀ b', S.E b' b → S.So (t 0) fun b'' w => b'' = b' ∧ S.E w y) (v 0) ((Bd.all (n := 6) (Q := fun S t v => S.E v (t 1) ∨ S.So (t 0) fun b' w => S.E b' (t 4) ∧ w = v) (v 5) ?_).and
        ((Bd.all (n := 6) (Q := fun S t v => S.E v (t 5)) (v 1) (Bd.mem (v 6) (v 5))).and
          (Bd.all (n := 6) (Q := fun S t b' => S.So (t 0) fun b'' w => b'' = b' ∧ S.E w (t 5)) (v 4) ?_)))
    · exact (Bd.mem (v 6) (v 1)).or (bd_so (n := 7) (f := fun _ t => t 0) (T := fun S t b' w => S.E b' (t 4) ∧ w = t 6) (v 0) ((Bd.mem (v 9) (v 4)).and (.eq (v 10) (v 6))))
    · exact bd_so (n := 7) (f := fun _ t => t 0) (T := fun S t b'' w => b'' = t 6 ∧ S.E w (t 5)) (v 0) ((Bd.eq (v 9) (v 6)).and (.mem (v 10) (v 5)))
  exact (this.rename ![i, j]).congr fun S x => by rw [hi, hj]; exact Iff.rfl

section Sets
variable {V : Set ZFSet.{u}}

theorem adZ {f : ZFSet.{u}} {x : Ordinal.{u}} (h : (ZV V).Ad f x.toZFSet) : ∀ (b : Ordinal.{u}) (y : ZFSet.{u}), ZFSet.pair b.toZFSet y ∈ f → y = (x + b).toZFSet := by
  have h := Str.al_iff.mp h
  intro b
  induction b using WellFoundedLT.induction with
  | _ b ih =>
    intro y hy
    obtain ⟨h1, h2, h3⟩ := h _ _ (vlZ.mpr hy)
    ext v
    constructor
    · intro hv
      rcases h1 v hv with k | k
      · obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (he.trans_le le_self_add)
      · obtain ⟨b', w, k0, k1, rfl⟩ := Str.so_iff.mp k
        obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp k1
        rw [ih e he _ (vlZ.mp k0)]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((add_lt_add_iff_left x).mpr he)
    · intro hv
      obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
      rcases lt_or_ge e x with l | l
      · exact h2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
      · have e1 : x + (e - x) = e := Ordinal.add_sub_cancel_of_le l
        have l' : e - x < b := by rw [← e1] at he; exact (add_lt_add_iff_left x).mp he
        obtain ⟨b'', w, k0, rfl, k2⟩ := Str.so_iff.mp (h3 (e - x).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr l'))
        rw [ih _ l' w (vlZ.mp k0), e1] at k2
        exact k2

/-- f is the function b ↦ x + b for b < y. -/
def IsAd (f : ZFSet.{u}) (x y : Ordinal.{u}) : Prop := ∀ z, z ∈ f ↔ ∃ b < y, z = ZFSet.pair b.toZFSet (x + b).toZFSet

theorem IsAd.vl {f : ZFSet.{u}} {x y : Ordinal.{u}} (h : IsAd f x y) {a u : ZFSet.{u}} : ZFSet.pair a u ∈ f ↔ ∃ b < y, a = b.toZFSet ∧ u = (x + b).toZFSet := by
  rw [h]; exact exists_congr fun b => and_congr_right fun _ => ZFSet.pair_inj

theorem IsAd.ad {f : ZFSet.{u}} {x y : Ordinal.{u}} (h : IsAd f x y) : (ZV V).Ad f x.toZFSet := by
  refine Str.al_iff.mpr fun a u k => ?_
  obtain ⟨b, hb, rfl, rfl⟩ := h.vl.mp (vlZ.mp k)
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun b' hb' => ?_⟩
  · obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
    rcases lt_or_ge e x with l | l
    · exact .inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    · have e1 : x + (e - x) = e := Ordinal.add_sub_cancel_of_le l
      have l' : e - x < b := by rw [← e1] at he; exact (add_lt_add_iff_left x).mp he
      exact .inr (Str.so_iff.mpr ⟨(e - x).toZFSet, e.toZFSet, vlZ.mpr (h.vl.mpr ⟨_, l'.trans hb, rfl, by rw [e1]⟩), Ordinal.toZFSet_mem_toZFSet_iff.mpr l', rfl⟩)
  · obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (he.trans_le le_self_add)
  · obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb'
    exact Str.so_iff.mpr ⟨_, (x + e).toZFSet, vlZ.mpr (h.vl.mpr ⟨e, he.trans hb, rfl, rfl⟩), rfl, Ordinal.toZFSet_mem_toZFSet_iff.mpr ((add_lt_add_iff_left x).mpr he)⟩

/-- **The level of the functions b ↦ x + b.** -/
theorem ad_lev {x e y₀ : Ordinal.{u}} (hx : x < e) (hy : y₀ ≤ e) (hp : ∀ b < y₀, ZFSet.pair b.toZFSet (x + b).toZFSet ∈ Lev V e) :
    ∀ y ≤ y₀, ∃ f ∈ Lev V (e + y + 1), IsAd f x y := by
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
    obtain ⟨f, hf, k⟩ := ih lb.le
    refine ⟨insert (ZFSet.pair b.toZFSet (x + b).toZFSet) f, ?_, fun z => ?_⟩
    · have := lev_insert (lev_mono (by rw [add_assoc]; exact le_self_add) (hp b lb)) hf
      rw [Order.succ_eq_add_one] at this
      rwa [Order.succ_eq_add_one, ← add_assoc e b 1]
    · rw [ZFSet.mem_insert_iff, k]
      constructor
      · rintro (rfl | ⟨b', h, rfl⟩)
        exacts [⟨b, Order.lt_succ b, rfl⟩, ⟨b', h.trans (Order.lt_succ b), rfl⟩]
      · rintro ⟨b', h, rfl⟩
        rcases (Order.lt_succ_iff.mp h).lt_or_eq with l | rfl
        exacts [.inr ⟨b', l, rfl⟩, .inl rfl]
  | limit y hl ih =>
    intro hy'
    have v {n : ℕ} (i : Fin n) : Vr.{u+1} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
    -- the union of the functions for smaller y
    have hQ : Bd.{u+1} 4 fun S t => S.Ad (t 3) (t 1) ∧ (S.E (t 0) (t 3) ∧ S.So (t 3) fun b w => S.E b (t 2) ∧ S.Pr (t 0) b w) :=
      (bd_ad (v 3) (v 1)).and ((Bd.mem (v 0) (v 3)).and (bd_so (n := 4) (f := fun _ t => t 3) (T := fun S t b w => S.E b (t 2) ∧ S.Pr (t 0) b w) (v 3)
        ((Bd.mem (v 6) (v 2)).and (bd_pr (v 0) (v 6) (v 7)))))
    have pos : 0 < y := hl.bot_lt
    have m1 : x.toZFSet ∈ Lev V (e + y) := (ord_mem _ _).mpr (hx.trans_le le_self_add)
    have m2 : y.toZFSet ∈ Lev V (e + y) := (ord_mem _ _).mpr ((hy'.trans hy).trans_lt (by conv_lhs => rw [← add_zero e]
                                                                                          exact (add_lt_add_iff_left e).mpr pos))
    have D := Df.fix (Df.fix (Df.ex (n := 3) (Q := fun (t : Fin 3 → Lev V (e + y)) (f : Lev V (e + y)) =>
      (ZV V).Ad f.1 (t 1).1 ∧ ((ZV V).E (t 0).1 f.1 ∧ (ZV V).So f.1 fun b w => (ZV V).E b (t 2).1 ∧ (ZV V).Pr (t 0).1 b w)) (hQ.dl (V := V) (e + y))) (⟨_, m2⟩ : Lev V (e + y))) (⟨_, m1⟩ : Lev V (e + y))
    obtain ⟨g, hg, k⟩ := Dl.cut (V := V) (a := e + y) (Q := fun z => ∃ f : Lev V (e + y), (ZV V).Ad f.1 x.toZFSet ∧ ((ZV V).E z f.1 ∧ (ZV V).So f.1 fun b w =>
      (ZV V).E b y.toZFSet ∧ (ZV V).Pr z b w)) (D.congr fun t => Iff.rfl)
    refine ⟨g, by rwa [Order.succ_eq_add_one] at hg, fun z => (k z).trans ?_⟩
    constructor
    · rintro ⟨-, ⟨f, hf⟩, h1, h2, h3⟩
      obtain ⟨b, w, h4, h5, h6⟩ := Str.so_iff.mp h3
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h5
      exact ⟨b, hb, by rw [prZ.mp h6, adZ h1 b w (vlZ.mp h4)]⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' : Order.succ b < y := hl.succ_lt hb
      obtain ⟨f, hf, q⟩ := ih _ hb' (hb'.le.trans hy')
      have lf : e + Order.succ b + 1 ≤ e + y := by
        rw [add_assoc, ← Order.succ_eq_add_one]; exact (add_le_add_iff_left e).mpr (hl.succ_lt hb').le
      have pf := (q _).mpr ⟨b, Order.lt_succ b, rfl⟩
      exact ⟨lev_mono le_self_add (hp b (hb.trans_le hy')), ⟨f, lev_mono lf hf⟩, q.ad, pf, Str.so_iff.mpr ⟨_, _, vlZ.mpr pf, Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, prZ.mpr rfl⟩⟩
end Sets

/-! ### κ is closed under addition -/

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- A constant. -/
noncomputable abbrev Cs (I : Type u) [LinearOrder I] {a : Ordinal.{u}} (h : a < place c) : SIter hE H I := SIter.cst hE H I ⟨a.toZFSet, below_lev h⟩

/-- In M_1 the elements of the point are the constants. -/
theorem pt_elem (x : SIter hE H PUnit.{u+1}) : SIter.mem hE H _ x (SIter.pt hE H PUnit.unit) ↔ ∃ (a : Ordinal.{u}) (h : a < place c), x = Cs hE H PUnit.{u+1} h := by
  let ρ : PEmpty.{u+1} → PUnit.{u+1} := fun x => x.elim
  have hρ : StrictMono ρ := fun a => a.elim
  have hl : ∀ a, ρ a < PUnit.unit := fun a => a.elim
  refine (seed_elements hE H hρ hl (fun j => .inl rfl) x).trans ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨⟨z, hz⟩, rfl⟩ := (cst_bijective hE H PEmpty.{u+1}).2 q
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ((cst_mem hE H _ _).mp hq)
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Cs hE H _ ha, (cst_mem hE H _ _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha), rfl⟩

/-- Bounded formulas about constants. -/
theorem cst_bd {I : Type u} [LinearOrder I] {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (x : Fin n → Lev V (typeLT A)) :
    Q (siterS hE H I) (fun i => SIter.cst hE H I (x i)) ↔ Q (ZV V) fun i => (x i).1 := by
  obtain ⟨φ, e⟩ := hQ
  exact (e _ _).trans ((cst_sat hE H φ x).trans (e _ _).symm)

include hE H in
theorem kap_lim : Order.IsSuccLimit (place c) :=
  ⟨fun m => absurd (kap_pos hE H) (not_lt.mpr (m zero_le)), Order.isSuccPrelimit_iff_succ_lt.mpr fun _ h => kap_nomax hE H h⟩

include hE H in
theorem pair_kap {a b : Ordinal.{u}} (ha : a < place c) (hb : b < place c) : ∃ e < place c, ZFSet.pair a.toZFSet b.toZFSet ∈ Lev V e :=
  ⟨_, kap_nomax hE H (kap_nomax hE H (kap_nomax hE H (max_lt ha hb))), lev_pair ((ord_mem _ _).mpr (Order.lt_succ_of_le (le_max_left _ _)))
    ((ord_mem _ _).mpr (Order.lt_succ_of_le (le_max_right _ _)))⟩

include hE H in
theorem kap_two : place c + place c < typeLT A := by
  obtain ⟨s, hs⟩ := hE _ (typein_lt_type (· < ·) c)
  set k := place c
  have k2 : k + k ≤ k * k := by
    have : (2 : Ordinal.{u}) ≤ k := by exact_mod_cast (nat_kap hE H 2).le
    calc k + k = k * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]
      _ ≤ k * k := mul_le_mul_right this k
  have le (x : Ordinal.{u}) : x ≤ k * k → x ≤ s x := by
    induction x using WellFoundedLT.induction with
    | _ x ih =>
      intro hx
      refine le_of_forall_lt fun y hy => (ih y hy (hy.le.trans hx)).trans_lt (hs.mono y x hy hx)
  exact (le _ k2).trans_lt (hs.hi _ k2)

include hE H in
/-- **κ is closed under addition.** -/
theorem kap_add {a b : Ordinal.{u}} (ha : a < place c) (hb : b < place c) : a + b < place c := by
  by_contra bad
  -- the least b
  let T : Set Ordinal.{u} := {b | ¬ a + b < place c}
  have hT : T.Nonempty := ⟨b, bad⟩
  have m := csInf_mem hT
  set y := sInf T
  have low {b'} (h : b' < y) : a + b' < place c := not_not.mp (notMem_of_lt_csInf' h)
  have hy : y < place c := (csInf_le' (show b ∈ T from bad)).trans_lt hb
  have m : ¬ a + y < place c := m
  have pos : 0 < y := pos_iff_ne_zero.mpr fun h => m (by rw [h, add_zero]; exact ha)
  -- the function is in L_δ[V]
  obtain ⟨f, hf, kf⟩ := ad_lev (V := V) (x := a) (e := place c) (y₀ := y) ha hy.le (fun b' h => by
    obtain ⟨e, he, k⟩ := pair_kap hE H (h.trans hy) (low h)
    exact lev_mono he.le k) y le_rfl
  have hc : place c < typeLT A := typein_lt_type _ c
  have hf : f ∈ Lev V (typeLT A) := lev_mono (((add_assoc _ _ _).le.trans ((add_le_add_iff_left _).mpr (kap_nomax hE H hy).le)).trans (kap_two hE H).le) hf
  -- one of its values is not below the point
  have v {n : ℕ} (i : Fin n) : Vr.{u+1} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  have b1 : Bd.{u+1} 2 fun S t => S.So (t 0) fun _ w => t 1 = w ∨ S.E (t 1) w :=
    bd_so (T := fun S t _ w => t 1 = w ∨ S.E (t 1) w) (v 0) ((Bd.eq (v 1) (v 5)).or (.mem (v 1) (v 5)))
  have h1 := (los_bd hE H b1 (I := PUnit.{u+1}) ![⟨fun _ => f, 0, fun _ => f, Fin.elim0, sfun_const₀ hE hf, rfl⟩,
    ⟨fun s => (place (s PUnit.unit).1).toZFSet, 1, _, fun _ => PUnit.unit, sfun_coord ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 0, rfl⟩]).mpr
      (ae_of_forall _ fun s => by
        have hs := place_lt.mpr (s PUnit.unit).2
        by_contra k
        have k : ¬ (ZV V).So f fun _ w => (place (s PUnit.unit).1).toZFSet = w ∨ (ZV V).E (place (s PUnit.unit).1).toZFSet w := k
        rw [Str.so_iff] at k; push Not at k
        have lt {b'} (h : b' < y) : a + b' < place (s PUnit.unit).1 := by
          have k := k b'.toZFSet (a + b').toZFSet (vlZ.mpr (kf.vl.mpr ⟨b', h, rfl, rfl⟩))
          exact lt_of_le_of_ne (not_lt.mp fun l => k.2 (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) fun e => k.1 (by rw [e])
        refine m (lt_of_le_of_lt ?_ hs)
        refine le_of_forall_lt fun e he => ?_
        rcases lt_or_ge e a with l | l
        · have := lt pos; rw [add_zero] at this; exact l.trans this
        · have e1 : a + (e - a) = e := Ordinal.add_sub_cancel_of_le l
          have := lt (b' := e - a) (by rw [← e1] at he; exact (add_lt_add_iff_left a).mp he)
          rwa [e1] at this)
  obtain ⟨p, w, h2, h3⟩ := Str.so_iff.mp h1
  -- its argument is a constant
  have b2 : Bd.{u+1} 2 fun S t => S.Al (t 0) fun a _ => S.E a (t 1) := bd_al (T := fun S t a _ => S.E a (t 1)) (v 0) (.mem (v 4) (v 1))
  have R := siter_rich hE H (I := PUnit.{u+1})
  have h4 := (cst_bd hE H (I := PUnit.{u+1}) b2 ![⟨f, hf⟩, ⟨y.toZFSet, below_lev hy⟩]).mpr (Str.al_iff.mpr fun q w h => by
    obtain ⟨b', hb', rfl, rfl⟩ := kf.vl.mp (vlZ.mp h)
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hb')
  have h5 : SIter.mem hE H _ p (Cs hE H _ hy) := Str.al_iff.mp h4 p w h2
  obtain ⟨b', hb', rfl⟩ := (pt_elem hE H p).mp ((R.tr _ _ (R.pK PUnit.unit) ((pt_elem hE H _).mpr ⟨y, hy, rfl⟩)).2 _ h5)
  have h6 : b' < y := Ordinal.toZFSet_mem_toZFSet_iff.mp ((cst_mem hE H _ _).mp h5)
  -- and its value too
  have b3 : Bd.{u+1} 3 fun S t => S.Al (t 0) fun a w => a = t 1 → w = t 2 :=
    bd_al (T := fun S t a w => a = t 1 → w = t 2) (v 0) ((Bd.eq (v 5) (v 1)).imp (.eq (v 6) (v 2)))
  have h7 := (cst_bd hE H (I := PUnit.{u+1}) b3 ![⟨f, hf⟩, ⟨b'.toZFSet, below_lev hb'⟩, ⟨(a + b').toZFSet, below_lev (low h6)⟩]).mpr (Str.al_iff.mpr fun q w h => by
    obtain ⟨b1, hb1, rfl, rfl⟩ := kf.vl.mp (vlZ.mp h)
    intro e
    have : b1 = b' := Ordinal.toZFSet_injective e
    subst this; rfl)
  have h8 : w = Cs hE H _ (low h6) := Str.al_iff.mp h7 _ w h2 rfl
  have h9 : SIter.mem hE H _ w (SIter.pt hE H PUnit.unit) := (pt_elem hE H w).mpr ⟨_, _, h8⟩
  have kp := pt_kap hE H PUnit.unit.{u+1}
  rcases h3 with h3 | h3
  · have h3 : SIter.pt hE H PUnit.unit = w := h3
    rw [← h3] at h9
    exact R.irr (SIter.pt hE H PUnit.unit) h9
  · exact R.irr (SIter.pt hE H PUnit.unit) ((R.tr _ _ kp h9).2 _ h3)

/-! ### The set -/

/-- The graph of addition below κ. -/
def IsAdd (c : A) (X : ZFSet.{u}) : Prop := ∀ z, z ∈ X ↔ ∃ a b : Ordinal.{u}, a < place c ∧ b < place c ∧ z = ZFSet.pair (ZFSet.pair a.toZFSet b.toZFSet) (a + b).toZFSet

/-- The formula: L is the level at κ, k is κ. -/
def Str.Gr (S : Str.{v}) (L k z : S.M) : Prop := ∃ f, S.E f L ∧ ∃ a, S.E a k ∧ (S.Ad f a ∧ S.So f fun b w => S.E b k ∧ ∃ s, S.E s z ∧ ∃ q, S.E q s ∧ (S.Pr q a b ∧ S.Pr z q w))

theorem bd_gr : Bd.{v} 3 fun S t => S.Gr (t 0) (t 1) (t 2) := by
  have v {n : ℕ} (i : Fin n) : Vr.{v} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  exact Bd.ex (Q := fun S t f => ∃ a, S.E a (t 1) ∧ (S.Ad f a ∧ S.So f fun b w => S.E b (t 1) ∧ ∃ s, S.E s (t 2) ∧ ∃ q, S.E q s ∧ (S.Pr q a b ∧ S.Pr (t 2) q w))) (v 0)
    (Bd.ex (n := 4) (Q := fun S t a => S.Ad (t 3) a ∧ S.So (t 3) fun b w => S.E b (t 1) ∧ ∃ s, S.E s (t 2) ∧ ∃ q, S.E q s ∧ (S.Pr q a b ∧ S.Pr (t 2) q w)) (v 1)
      ((bd_ad (v 3) (v 4)).and (bd_so (n := 5) (f := fun _ t => t 3) (T := fun S t b w => S.E b (t 1) ∧ ∃ s, S.E s (t 2) ∧ ∃ q, S.E q s ∧ (S.Pr q (t 4) b ∧ S.Pr (t 2) q w)) (v 3)
        ((Bd.mem (v 7) (v 1)).and (Bd.ex (n := 9) (Q := fun S t s => ∃ q, S.E q s ∧ (S.Pr q (t 4) (t 7) ∧ S.Pr (t 2) q (t 8))) (v 2)
          (Bd.ex (n := 10) (Q := fun S t q => S.Pr q (t 4) (t 7) ∧ S.Pr (t 2) q (t 8)) (v 9) ((bd_pr (v 10) (v 4) (v 7)).and (bd_pr (v 2) (v 10) (v 8)))))))))

include hE H in
/-- **The graph of addition below κ is in L_δ[V].** -/
theorem add_lev : ∃ X ∈ Lev V (typeLT A), IsAdd c X := by
  obtain ⟨p, hp, ep⟩ := lev_cut (V := V) (a := place c) (eq' 0 0 : F 1) Fin.elim0
  have hp' : p ∈ Lev V (typeLT A) := lev_mono (Order.succ_le_of_lt (typein_lt_type _ c)) hp
  have pm (z) : z ∈ p ↔ z ∈ Lev V (place c) := (ep z).trans ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  obtain ⟨g, hg, eg⟩ := sfun_sep (c := c) (n := 0) (k := 2) hE (F := fun i _ => (![p, (place c).toZFSet] : Fin 2 → ZFSet.{u}) i)
    (fun i => sfun_const₀ hE (by fin_cases i; exacts [hp', lev_kap hE])) (sfun_const₀ hE hp') bd_gr
  refine ⟨g Fin.elim0, hg.into _, fun z => (eg _ z).trans ?_⟩
  change z ∈ p ∧ (ZV V).Gr p (place c).toZFSet z ↔ _
  have kl := kap_lim hE H
  constructor
  · rintro ⟨-, f, -, a', ha', hf, h⟩
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha'
    obtain ⟨b', w, h1, hb', s, -, q, -, h2, h3⟩ := Str.so_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb'
    exact ⟨a, b, ha, hb, by rw [prZ.mp h3, prZ.mp h2, adZ hf b w (vlZ.mp h1)]⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    have hs := kap_add hE H ha hb
    have hsb := kap_nomax hE H hb
    refine ⟨(pm _).mpr ?_, ?_⟩
    · obtain ⟨e, he, k⟩ := pair_kap hE H ha hb
      exact lev_mono (kl.succ_lt (kl.succ_lt (max_lt he (kl.succ_lt hs)))).le (lev_pair (lev_mono (le_max_left _ _) k)
        ((ord_mem _ _).mpr ((Order.lt_succ _).trans_le (le_max_right _ _))))
    · -- the function
      let e := Order.succ (Order.succ (Order.succ (a + Order.succ b)))
      have he : e < place c := kap_nomax hE H (kap_nomax hE H (kap_nomax hE H (kap_add hE H ha hsb)))
      have s3 : a + Order.succ b < e := (Order.lt_succ _).trans ((Order.lt_succ _).trans (Order.lt_succ _))
      have big (x : Ordinal.{u}) : x ≤ a + x := by
        conv_lhs => rw [← zero_add x]
        exact add_le_add_left zero_le x
      obtain ⟨f, hf, kf⟩ := ad_lev (V := V) (x := a) (e := e) (y₀ := Order.succ b) (le_self_add.trans_lt s3) ((big _).trans s3.le) (fun b' h => by
        have l := (add_lt_add_iff_left a).mpr h
        exact lev_pair ((ord_mem _ _).mpr (((big b').trans_lt l).trans (Order.lt_succ _))) ((ord_mem _ _).mpr (l.trans (Order.lt_succ _)))) _ le_rfl
      have kb := (kf _).mpr ⟨b, Order.lt_succ b, rfl⟩
      have q0 : ZFSet.pair a.toZFSet b.toZFSet ∈ ({ZFSet.pair a.toZFSet b.toZFSet} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
      refine ⟨f, (pm _).mpr (lev_mono ?_ hf), a.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ha, kf.ad, Str.so_iff.mpr ⟨_, _, vlZ.mpr kb, Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,
        ({ZFSet.pair a.toZFSet b.toZFSet} : ZFSet.{u}), ?_, _, q0, prZ.mpr rfl, prZ.mpr rfl⟩⟩
      · have := kap_nomax hE H (kap_add hE H he hsb)
        rw [Order.succ_eq_add_one] at this; exact this.le
      · change _ ∈ ZFSet.pair _ _
        rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl
end Iterates
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.add_lev
