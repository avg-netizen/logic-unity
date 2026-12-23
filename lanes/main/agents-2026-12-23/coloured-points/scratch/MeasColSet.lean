import MeasColName
import MeasColLevel

/-!
# A set that is harmless without the points

`ptX hE H I X`: the ordinals below the image of κ in M_I with the two colours "x is in the image of X" and "x is a point". `points_matter`:
**there is a set X in L_δ[V] of ordinals below κ such that names can be compared by a program along every I if the points are not named,
and by no program along any nonempty I if they are.** X consists of the even numbers and of all λ + n with λ < κ a limit and n in a set K that
is recursively enumerable and not computable. So X is computable below ω, and no condition on the order with X alone decides whether X can be used
together with the points. `shift_lev`: such sets are in L_δ[V].
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### The set -/

section Sets
variable {V : Set ZFSet.{u}}

/-- f is a part of the function n ↦ l + n, closed downwards. -/
def Str.Cnt (S : Str.{v}) (f l : S.M) : Prop := S.Al f fun i y => (S.Emp i ∧ y = l) ∨ S.So f fun i' y' => S.Suc i' i ∧ S.Suc y' y

theorem cntZ {f : ZFSet.{u}} {l : Ordinal.{u}} (h : (ZV V).Cnt f l.toZFSet) : ∀ (n : ℕ) (y : ZFSet.{u}), ZFSet.pair (num n) y ∈ f → y = (l + n).toZFSet := by
  have h := Str.al_iff.mp h
  intro n
  induction n with
  | zero =>
    intro y hy
    rcases h _ _ (vlZ.mpr hy) with ⟨-, e⟩ | k
    · rw [Nat.cast_zero, add_zero]; exact e
    · obtain ⟨i, y', -, k, -⟩ := Str.so_iff.mp k
      exact absurd k.1 (ZFSet.notMem_empty i)
  | succ n ih =>
    intro y hy
    rcases h _ _ (vlZ.mpr hy) with ⟨k, -⟩ | k
    · exact (k (num n) (mem_num.mpr ⟨n, Nat.lt_succ_self n, rfl⟩)).elim
    · obtain ⟨i, y', k0, k1, k2⟩ := Str.so_iff.mp k
      obtain ⟨m, -, rfl⟩ := mem_num.mp (show i ∈ num (n+1) from k1.1)
      have e : (num (n+1) : ZFSet.{u}) = num (m+1) := sucZ.mp k1
      obtain rfl : n = m := by have := num_inj e; omega
      rw [sucZ.mp k2, ih y' (vlZ.mp k0), Nat.cast_succ, ← add_assoc, Ordinal.toZFSet_add_one]

/-- The function i ↦ l + i for i ≤ n. -/
noncomputable def cntF (l : Ordinal.{u}) : ℕ → ZFSet.{u}
  | 0 => {ZFSet.pair (num 0) l.toZFSet}
  | n+1 => insert (ZFSet.pair (num (n+1)) (l + (n+1 : ℕ)).toZFSet) (cntF l n)

theorem mem_cntF {l : Ordinal.{u}} {z : ZFSet.{u}} : ∀ {n : ℕ}, z ∈ cntF l n ↔ ∃ i ≤ n, z = ZFSet.pair (num i) (l + (i : ℕ)).toZFSet
  | 0 => by
    rw [cntF, ZFSet.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, le_rfl, by rw [Nat.cast_zero, add_zero]⟩
    · rintro ⟨i, hi, rfl⟩; obtain rfl := Nat.le_zero.mp hi; rw [Nat.cast_zero, add_zero]
  | n+1 => by
    rw [cntF, ZFSet.mem_insert_iff, mem_cntF]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n+1, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge n i with h | h
      · obtain rfl : i = n+1 := by omega
        exact .inl rfl
      · exact .inr ⟨i, h, rfl⟩

theorem cnt_cntF (l : Ordinal.{u}) (n : ℕ) : (ZV V).Cnt (cntF l n) l.toZFSet := by
  refine Str.al_iff.mpr fun a y k => ?_
  obtain ⟨i, hi, e⟩ := mem_cntF.mp (vlZ.mp k)
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e
  cases i with
  | zero => exact .inl ⟨empZ.mpr rfl, by rw [Nat.cast_zero, add_zero]⟩
  | succ i =>
    refine .inr (Str.so_iff.mpr ⟨num i, (l + (i : ℕ)).toZFSet, vlZ.mpr (mem_cntF.mpr ⟨i, by omega, rfl⟩), sucZ.mpr rfl, sucZ.mpr ?_⟩)
    rw [Nat.cast_succ, ← add_assoc, Ordinal.toZFSet_add_one]

/-- The formula that defines the set. The variables are the sets E and K, the level at κ, and κ. -/
def Str.Sh (S : Str.{v}) (E K L k z : S.M) : Prop := ∃ f, S.E f L ∧ ∃ l, S.E l k ∧ (S.Cnt f l ∧
  ((S.Emp l ∧ ∃ m, S.E m E ∧ ∃ p, S.E p f ∧ S.Pr p m z) ∨ (S.Dr 1 l ∧ ∃ m, S.E m K ∧ ∃ p, S.E p f ∧ S.Pr p m z)))

theorem bd_cnt {n : ℕ} {f l : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hl : Vr n l) : Bd n fun S x => S.Cnt (f S x) (l S x) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hl
  have v {n : ℕ} (i : Fin n) : Vr.{v} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  have : Bd.{v} 2 fun S x => S.Cnt (x 0) (x 1) :=
    bd_al (T := fun S x i y => (S.Emp i ∧ y = x 1) ∨ S.So (x 0) fun i' y' => S.Suc i' i ∧ S.Suc y' y) (v 0)
      (((bd_emp (v 4)).and (.eq (v 5) (v 1))).or
        (bd_so (n := 6) (f := fun _ x => x 0) (T := fun S x i' y' => S.Suc i' (x 4) ∧ S.Suc y' (x 5)) (v 0) ((bd_suc (v 8) (v 4)).and (bd_suc (v 9) (v 5)))))
  exact (this.rename ![i, j]).congr fun S x => by rw [hi, hj]; exact Iff.rfl

theorem bd_sh : Bd.{v} 5 fun S x => S.Sh (x 0) (x 1) (x 2) (x 3) (x 4) := by
  have v {n : ℕ} (i : Fin n) : Vr.{v} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  have mem (j : Fin 7) : Bd.{v} 7 fun S x => ∃ m, S.E m (x j) ∧ ∃ p, S.E p (x 5) ∧ S.Pr p m (x 4) :=
    Bd.ex (Q := fun S x m => ∃ p, S.E p (x 5) ∧ S.Pr p m (x 4)) (v j)
      (Bd.ex (n := 8) (Q := fun S x p => S.Pr p (x 7) (x 4)) (v 5) (bd_pr (v 8) (v 7) (v 4)))
  exact Bd.ex (Q := fun S x f => ∃ l, S.E l (x 3) ∧ (S.Cnt f l ∧
      ((S.Emp l ∧ ∃ m, S.E m (x 0) ∧ ∃ p, S.E p f ∧ S.Pr p m (x 4)) ∨ (S.Dr 1 l ∧ ∃ m, S.E m (x 1) ∧ ∃ p, S.E p f ∧ S.Pr p m (x 4))))) (v 2)
    (Bd.ex (n := 6) (Q := fun S x l => S.Cnt (x 5) l ∧
      ((S.Emp l ∧ ∃ m, S.E m (x 0) ∧ ∃ p, S.E p (x 5) ∧ S.Pr p m (x 4)) ∨ (S.Dr 1 l ∧ ∃ m, S.E m (x 1) ∧ ∃ p, S.E p (x 5) ∧ S.Pr p m (x 4)))) (v 3)
      ((bd_cnt (v 5) (v 6)).and (((bd_emp (v 6)).and (mem 0)).or ((bd_dr 1 (v 6)).and (mem 1)))))

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
theorem add_kap {l : Ordinal.{u}} (h : l < place c) : ∀ n : ℕ, l + n < place c
  | 0 => by rwa [Nat.cast_zero, add_zero]
  | n+1 => by have := kap_nomax hE H (add_kap h n); rwa [Order.succ_eq_add_one, add_assoc, ← Nat.cast_succ] at this

include hE H in
theorem cntF_lev {l : Ordinal.{u}} (h : l < place c) (n : ℕ) : ∃ a < place c, cntF l n ∈ Lev V a := by
  have pr (i : ℕ) : ∃ a < place c, ZFSet.pair (num i) (l + (i : ℕ)).toZFSet ∈ Lev V a := by
    refine ⟨_, kap_nomax hE H (kap_nomax hE H (kap_nomax hE H (max_lt (nat_kap hE H i) (add_kap hE H h i)))), lev_pair ?_ ?_⟩
    · rw [num_zf]; exact (ord_mem _ _).mpr (Order.lt_succ_of_le (le_max_left _ _))
    · exact (ord_mem _ _).mpr (Order.lt_succ_of_le (le_max_right _ _))
  have e0 : (∅ : ZFSet.{u}) ∈ Lev V (Order.succ 0) := by
    have := (ord_mem (V := V) (Order.succ 0) 0).mpr (Order.lt_succ 0)
    rwa [Ordinal.toZFSet_zero] at this
  have ins {x y : ZFSet.{u}} (hx : ∃ a < place c, x ∈ Lev V a) (hy : ∃ a < place c, y ∈ Lev V a) : ∃ a < place c, insert x y ∈ Lev V a := by
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    exact ⟨_, kap_nomax hE H (max_lt ha hb), lev_insert (lev_mono (le_max_left a b) hx) (lev_mono (le_max_right a b) hy)⟩
  induction n with
  | zero =>
    have := ins (pr 0) ⟨_, kap_nomax hE H (kap_pos hE H), e0⟩
    rwa [Nat.cast_zero, add_zero] at this
  | succ n ih => exact ins (pr (n+1)) ih

/-- **The set of all λ + n < κ with λ = 0 and n in E, or λ a limit and n in K**, is in L_δ[V] if E and K are r.e. -/
def IsShift (c : A) (E K : ℕ → Prop) (X : ZFSet.{u}) : Prop := ∀ z, z ∈ X ↔ ∃ (l : Ordinal.{u}) (n : ℕ), l < place c ∧ z = (l + n).toZFSet ∧ ((l = 0 ∧ E n) ∨ (Der 1 l ∧ K n))

include hE H in
theorem shift_lev {E K : ℕ → Prop} (hE' : REPred E) (hK : REPred K) : ∃ X ∈ Lev V (typeLT A), IsShift c E K X := by
  obtain ⟨e, he, ke⟩ := re_lev hE H hE'
  obtain ⟨k, hk, kk⟩ := re_lev hE H hK
  obtain ⟨p, hp, ep⟩ := lev_cut (V := V) (a := place c) (eq' 0 0 : F 1) Fin.elim0
  have hp' : p ∈ Lev V (typeLT A) := lev_mono (Order.succ_le_of_lt (typein_lt_type _ c)) hp
  have pm (z) : z ∈ p ↔ z ∈ Lev V (place c) := (ep z).trans ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  obtain ⟨g, hg, eg⟩ := sfun_sep (c := c) (n := 0) (k := 4) hE (F := fun i _ => (![e, k, p, (place c).toZFSet] : Fin 4 → ZFSet.{u}) i)
    (fun i => sfun_const₀ hE (by fin_cases i; exacts [he, hk, hp', lev_kap hE])) (sfun_const₀ hE (lev_kap (c := c) hE)) bd_sh
  refine ⟨g Fin.elim0, hg.into _, fun z => (eg _ z).trans ?_⟩
  change z ∈ (place c).toZFSet ∧ (ZV V).Sh e k p (place c).toZFSet z ↔ _
  have val {f m : ZFSet.{u}} {l : Ordinal.{u}} {T : ℕ → Prop} {x : ZFSet.{u}} (hx : ∀ z, z ∈ x ↔ ∃ n, z = num n ∧ T n) (hf : (ZV V).Cnt f l.toZFSet)
      (h : ∃ m, (ZV V).E m x ∧ ∃ p, (ZV V).E p f ∧ (ZV V).Pr p m z) : ∃ n : ℕ, z = (l + n).toZFSet ∧ T n := by
    obtain ⟨m, hm, q, hq, r⟩ := h
    obtain ⟨n, rfl, hn⟩ := (hx m).mp hm
    exact ⟨n, cntZ hf n z (prZ.mp r ▸ hq), hn⟩
  constructor
  · rintro ⟨-, f, -, l', hl', hf, h⟩
    obtain ⟨l, hl, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hl'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨n, e1, e2⟩ := val (m := z) ke hf h2
      refine ⟨l, n, hl, e1, .inl ⟨?_, e2⟩⟩
      have := empZ.mp h1
      exact Ordinal.toZFSet_injective (this.trans (Ordinal.toZFSet_zero).symm)
    · obtain ⟨n, e1, e2⟩ := val (m := z) kk hf h2
      exact ⟨l, n, hl, e1, .inr ⟨(drZ 1 l).mp h1, e2⟩⟩
  · rintro ⟨l, n, hl, rfl, h⟩
    refine ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (add_kap hE H hl n), cntF l n, (pm _).mpr ?_, l.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hl, cnt_cntF l n, ?_⟩
    · obtain ⟨a, ha, h⟩ := cntF_lev hE H hl n
      exact lev_mono ha.le h
    · have q : ZFSet.pair (num n) (l + n).toZFSet ∈ cntF l n := mem_cntF.mpr ⟨n, le_rfl, rfl⟩
      rcases h with ⟨rfl, h⟩ | ⟨h1, h⟩
      · exact .inl ⟨empZ.mpr Ordinal.toZFSet_zero, num n, (ke _).mpr ⟨n, rfl, h⟩, _, q, prZ.mpr rfl⟩
      · exact .inr ⟨(drZ 1 l).mpr h1, num n, (kk _).mpr ⟨n, rfl, h⟩, _, q, prZ.mpr rfl⟩

/-- Below ω the set is E; above a limit it is K. -/
theorem IsShift.fin {E K : ℕ → Prop} {X : ZFSet.{u}} (h : IsShift c E K X) (h0 : 0 < place c) (n : ℕ) : (n : Ordinal.{u}).toZFSet ∈ X ↔ E n := by
  constructor
  · intro k
    obtain ⟨l, m, hl, e, k⟩ := (h _).mp k
    have e := Ordinal.toZFSet_injective e
    rcases k with ⟨rfl, k⟩ | ⟨k1, -⟩
    · rw [zero_add] at e; exact Nat.cast_injective e ▸ k
    · have := (Ordinal.natCast_lt_of_isSuccLimit ((der_one l).mp k1) n).trans_le (le_self_add (b := (m : Ordinal.{u})))
      exact absurd e this.ne
  · exact fun k => (h _).mpr ⟨0, n, h0, by rw [zero_add], .inl ⟨rfl, k⟩⟩

theorem IsShift.lim {E K : ℕ → Prop} {X : ZFSet.{u}} (h : IsShift c E K X) {l : Ordinal.{u}} (hl : l < place c) (d : Der 1 l) (n : ℕ) :
    (l + n).toZFSet ∈ X ↔ K n := by
  refine ⟨fun k => ?_, fun k => (h _).mpr ⟨l, n, hl, rfl, .inr ⟨d, k⟩⟩⟩
  obtain ⟨l', m, hl', e, k⟩ := (h _).mp k
  have e := Ordinal.toZFSet_injective e
  -- two limits with the same λ + n
  have dv {a : Ordinal.{u}} (h : Der 1 a) : ω ∣ a := ((lim_iff a).mp h).2
  have uq {a b : Ordinal.{u}} {i j : ℕ} (ha : ω ∣ a) (hb : ω ∣ b) (e : a + i = b + j) : i = j := by
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    have := congrArg (· % ω) e
    simp only [mul_add_mod_self] at this
    rw [mod_eq_of_lt (natCast_lt_omega0 i), mod_eq_of_lt (natCast_lt_omega0 j)] at this
    exact Nat.cast_injective this
  rcases k with ⟨rfl, -⟩ | ⟨k1, k⟩
  · have := (Ordinal.natCast_lt_of_isSuccLimit ((der_one l).mp d) m).trans_le (le_self_add (b := (n : Ordinal.{u})))
    rw [zero_add] at e
    exact absurd e.symm this.ne
  · exact uq (dv d) (dv k1) e ▸ k
end Sets

/-! ### Comparison without points -/

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
/-- If the set is the even numbers below ω, there is a computable rule for names: the names are the places in ω. -/
theorem even_compare (X : Lev V (typeLT A)) (hX : ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ X.1 ↔ n % 2 = 0) : (words Bool).Compare (baseX c X) := by
  classical
  let o (n : ℕ) : Iio (place c) := ⟨(n : Ordinal.{u}), nat_kap hE H n⟩
  have co (n : ℕ) : (baseX c X).col (o n) = (n % 2 == 0) := Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((hX n).trans beq_iff_eq.symm))
  have oo {x : Iio (place c)} {n : ℕ} (h : x < o n) : ∃ m < n, x = o m := by
    have h : x.1 < (n : Ordinal.{u}) := h
    obtain ⟨m, e⟩ := Ordinal.lt_omega0.mp (h.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨m, Nat.cast_lt.mp (e ▸ h), Subtype.ext e⟩
  have ol {m n : ℕ} : o m < o n ↔ m < n := show (m : Ordinal.{u}) < n ↔ _ from Nat.cast_lt
  let v : ℕ → WithBot (Iio (place c)) := fun n => n.casesOn ⊥ fun n => (o n : WithBot (Iio (place c)))
  have vl (n : ℕ) (x : Iio (place c)) : v n < x ↔ ∀ m < n, o m < x := by
    cases n with
    | zero => exact iff_of_true (WithBot.bot_lt_coe x) fun m h => absurd h m.not_lt_zero
    | succ n =>
      refine WithBot.coe_lt_coe.trans ⟨fun h m hm => ?_, fun h => h n n.lt_succ_self⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with l | rfl
      · exact (ol.mpr l).trans h
      · exact h
  let step : ℕ → Bool → Option ℕ := fun n b => some (bif b == (n % 2 == 0) then n+1 else n+2)
  refine (compare_iff_rule (baseX c X)).mpr ⟨ℕ, inferInstance, step, fun q => decide (q.1 ≤ q.2), fun _ => True, v, 0, ⟨?_, ?_, ⟨?_, ?_⟩, trivial, rfl, ?_⟩⟩
  · have h1 : Primrec fun q : ℕ × Bool => (q.2 == (q.1 % 2 == 0)) :=
      Primrec.beq.comp .snd (Primrec.beq.comp (Primrec.nat_mod.comp .fst (.const 2)) (.const 0))
    exact (Primrec.option_some.comp (Primrec.cond h1 (Primrec.succ.comp .fst) (Primrec.succ.comp (Primrec.succ.comp .fst)))).to_comp.to₂
  · exact (PrimrecPred.decide (Primrec.nat_le.comp .fst .snd)).to_comp
  · rintro n b _ - ⟨⟩ -
    by_cases h : b = (n % 2 == 0)
    · refine ⟨o n, by simp [v, h]; rfl, (vl n _).mpr fun m hm => ol.mpr hm, (co n).trans h.symm, fun x hx _ => not_lt.mp fun l => ?_⟩
      obtain ⟨m, hm, rfl⟩ := oo l
      exact lt_irrefl _ ((vl n _).mp hx m hm)
    · have h' : (b == (n % 2 == 0)) = false := beq_eq_false_iff_ne.mpr h
      refine ⟨o (n+1), by simp [v, h']; rfl, (vl n _).mpr fun m hm => ol.mpr (by omega), ?_, fun x hx cx => not_lt.mp fun l => ?_⟩
      · rw [co]
        have : ((n+1) % 2 == 0) = !(n % 2 == 0) := by
          rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [Nat.add_mod, e]
        rw [this]; revert h; cases b <;> cases (n % 2 == 0) <;> simp
      · obtain ⟨m, hm, rfl⟩ := oo l
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with l | rfl
        · exact lt_irrefl _ ((vl n _).mp hx m l)
        · exact h (cx.symm.trans (co _))
  · exact fun n b _ h => (h _ rfl trivial).elim
  · intro m n _ _
    rw [decide_eq_true_iff]
    cases m with
    | zero => exact iff_of_true n.zero_le bot_le
    | succ m =>
      cases n with
      | zero => exact iff_of_false (by simp) (by simp [v]; exact WithBot.bot_lt_coe _)
      | succ n =>
        refine (show m + 1 ≤ n + 1 ↔ m ≤ n by omega).trans ((not_lt.symm.trans (not_congr (ol (m := n) (n := m)).symm)).trans (not_lt.trans ?_))
        exact WithBot.coe_le_coe.symm

/-! ### No comparison with points -/

variable (I : Type u) [LinearOrder I]

open Classical in
/-- The image of κ in M_I, with the image of X and the points. -/
noncomputable def ptX (X : Lev V (typeLT A)) : CW.{u+1} (Bool × Bool) :=
  { O := KI hE H I, col := fun x => (decide (SIter.mem hE H I x.1 (SIter.cst hE H I X)), decide (∃ i, x = kpt hE H i)) }

/-- The n-th element after x is in X. -/
def Str.Nx (S : Str.{v}) (k X : S.M) : ℕ → S.M → Prop
  | 0, x => S.E x X
  | n+1, x => ∃ y, S.E y k ∧ (S.Suc x y ∧ S.Nx k X n y)

theorem bd_nx (n : ℕ) : ∀ {m : ℕ} {k X f : ∀ S : Str.{v}, (Fin m → S.M) → S.M}, Vr m k → Vr m X → Vr m f → Bd m fun S x => S.Nx (k S x) (X S x) n (f S x) := by
  induction n with
  | zero => exact fun _ hX hf => .mem hf hX
  | succ n ih =>
    intro m k X f hk hX hf
    exact Bd.ex (Q := fun S x y => S.Suc (f S x) y ∧ S.Nx (k S x) (X S x) n y) hk ((bd_suc hf.up .last).and (ih hk.up hX.up .last))

include hE H in
theorem nxZ (X : ZFSet.{u}) (n : ℕ) : ∀ a < place c, (ZV V).Nx (place c).toZFSet X n a.toZFSet ↔ (a + n).toZFSet ∈ X := by
  induction n with
  | zero => intro a _; rw [Nat.cast_zero, add_zero]; exact Iff.rfl
  | succ n ih =>
    intro a ha
    have ha' : a + 1 < place c := by have := kap_nomax hE H ha; rwa [Order.succ_eq_add_one] at this
    have e : a + ((n+1 : ℕ) : Ordinal.{u}) = a + 1 + n := by rw [add_comm n 1, Nat.cast_add, Nat.cast_one, add_assoc]
    rw [e, ← ih _ ha']
    constructor
    · rintro ⟨y, -, h1, h2⟩
      have := sucZ.mp h1
      rw [← Ordinal.toZFSet_add_one] at this
      exact this ▸ h2
    · exact fun h => ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr ha', sucZ.mpr (Ordinal.toZFSet_add_one a), h⟩

variable {I}

theorem ksc_suc (x : KI hE H I) (y : SIter hE H I) : (siterS hE H I).Suc x.1 y ↔ y = (ksc hE H x).1 := by
  have G := ki_grid hE H (I := I)
  have key (z) : SIter.mem hE H I z (ksc hE H x).1 ↔ SIter.mem hE H I z x.1 ∨ z = x.1 := by
    constructor
    · intro h
      have l : KI.mk' hE H h < ksc hE H x := h
      rcases lt_trichotomy (KI.mk' hE H h) x with k | k | k
      · exact .inl k
      · exact .inr (congrArg Subtype.val k)
      · exact absurd (G.sc2 x _ (WithBot.coe_lt_coe.mpr k)) (not_le.mpr l)
    · have l : x < ksc hE H x := WithBot.coe_lt_coe.mp (G.sc1 x)
      rintro (h | rfl)
      · exact (show KI.mk' hE H h < x from h).trans l
      · exact l
  rw [suc_iff]
  exact ⟨fun h => siter_ext hE H fun z => (h z).trans (key z).symm, fun h => h ▸ key⟩

/-- The n-th element after x. -/
noncomputable def nth (x : KI hE H I) : ℕ → KI hE H I
  | 0 => x
  | n+1 => ksc hE H (nth x n)

theorem nx_ki (X : SIter hE H I) (n : ℕ) : ∀ x : KI hE H I, (siterS hE H I).Nx (SIter.kap hE H I) X n x.1 ↔ SIter.mem hE H I (nth hE H x n).1 X := by
  have sh (x : KI hE H I) (n : ℕ) : nth hE H (ksc hE H x) n = nth hE H x (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun y : KI hE H I => ksc hE H (y : WithBot (KI hE H I))) ih
  induction n with
  | zero => exact fun x => Iff.rfl
  | succ n ih =>
    intro x
    rw [← sh, ← ih]
    constructor
    · rintro ⟨y, -, h1, h2⟩; exact (ksc_suc hE H x y).mp h1 ▸ h2
    · exact fun h => ⟨_, (ksc hE H x).2, (ksc_suc hE H x _).mpr rfl, h⟩

/-- **Above each limit, in particular above each point, the image of X is K.** -/
theorem shift_nth {E K : ℕ → Prop} {X : Lev V (typeLT A)} (h : IsShift c E K X.1) {x : KI hE H I} (hx : Der 1 x) (n : ℕ) :
    SIter.mem hE H I (nth hE H x n).1 (SIter.cst hE H I X) ↔ K n := by
  have v {n : ℕ} (i : Fin n) : Vr.{u+1} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  have tr {Q : ∀ S : Str.{u+1}, S.M → S.M → Prop} (hQ : Bd 2 fun S x => Q S (x 0) (x 1)) (k : Q (ZV V) (place c).toZFSet X.1) :
      Q (siterS hE H I) (SIter.kap hE H I) (SIter.cst hE H I X) := by
    obtain ⟨φ, e⟩ := hQ
    refine (e _ ![_, _]).mpr ((iff_of_eq (congrArg (φ.Sat _) ?_)).mp ((cst_sat hE H (I := I) φ ![⟨_, lev_kap (c := c) hE⟩, X]).mpr
      ((iff_of_eq (congrArg (φ.Sat _) ?_)).mp ((e (ZV V) ![_, _]).mp k))))
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  have nx := bd_nx.{u+1} n (m := 3) (v 0) (v 1) (v 2)
  have dx := (dr_ki hE H 1 x).mpr hx
  rw [← nx_ki]
  constructor
  · intro k
    by_contra q
    exact tr (Q := fun S k X => ∀ x, S.E x k → (S.Dr 1 x → ¬ S.Nx k X n x))
      (Bd.all (Q := fun S p x => S.Dr 1 x → ¬ S.Nx (p 0) (p 1) n x) (v 0) ((bd_dr 1 (v 2)).imp nx.not)) (fun y hy d k => by
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
        exact q ((h.lim ha ((drZ 1 a).mp d) n).mp ((nxZ hE H X.1 n a ha).mp k))) x.1 x.2 dx k
  · intro q
    exact tr (Q := fun S k X => ∀ x, S.E x k → (S.Dr 1 x → S.Nx k X n x))
      (Bd.all (Q := fun S p x => S.Dr 1 x → S.Nx (p 0) (p 1) n x) (v 0) ((bd_dr 1 (v 2)).imp nx)) (fun y hy d => by
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
        exact (nxZ hE H X.1 n a ha).mpr ((h.lim ha ((drZ 1 a).mp d) n).mpr q)) x.1 x.2 dx

/-- **With points, a program for comparison computes K.** -/
theorem shift_compare [Nonempty I] {E K : ℕ → Prop} {X : Lev V (typeLT A)} (h : IsShift c E K X.1) (i1 : ∀ n, ∃ m ≥ n, K m) (i2 : ∀ n, ∃ m ≥ n, ¬ K m)
    (k : (words (Bool × Bool)).Compare (ptX hE H I X)) : ComputablePred fun n => K (n+1) := by
  classical
  have G := ki_grid hE H (I := I)
  let w := ptX hE H I X
  have cp (i : I) : w.col (kpt hE H i) = (decide (K 0), true) :=
    Prod.ext (decide_eq_decide.mpr (shift_nth hE H h (pt_der hE H i) 0)) (decide_eq_true ⟨i, rfl⟩)
  -- there is a least point
  obtain ⟨i₀, h0⟩ : ∃ i₀ : I, ∀ i, kpt hE H i₀ ≤ kpt hE H i := by
    obtain ⟨t, -, q⟩ := id k
    have o (i : I) : (words (Bool × Bool)).Copy [(decide (K 0), true)] w fun _ => kpt hE H i :=
      ⟨fun a b l => absurd l (by have := a.2; have := b.2; simp only [words, List.length_cons, List.length_nil] at *; exact not_lt.mpr (Fin.le_def.mpr (by omega))),
        fun a => (cp i).trans (by have := a.2; simp)⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨d, -, hd, -⟩ := q _ _ ⟨_, o i⟩ ⟨_, o i⟩
    have z : 0 < [(decide (K 0), true)].length := by simp
    obtain ⟨i₀, e⟩ : ∃ i, d ⟨0, z⟩ = kpt hE H i := of_decide_eq_true (congrArg Prod.snd (hd.1.2 ⟨0, z⟩))
    exact ⟨i₀, fun i => e ▸ hd.2 _ (o i) ⟨0, z⟩⟩
  let r : ℕ → w.O := nth hE H (kpt hE H i₀)
  have hr : StrictMono r := strictMono_nat_of_lt_succ fun n => WithBot.coe_lt_coe.mp (G.sc1 (nth hE H (kpt hE H i₀) n))
  have init : ∀ n x, r 0 ≤ x → x < r n → ∃ m, x = r m := by
    intro n
    induction n with
    | zero => exact fun x a b => absurd b (not_lt.mpr a)
    | succ n ih =>
      intro x a b
      rcases lt_trichotomy x (r n) with l | l | l
      · exact ih x a l
      · exact ⟨n, l⟩
      · exact absurd (G.sc2 (nth hE H (kpt hE H i₀) n) x (WithBot.coe_lt_coe.mpr l)) (not_le.mpr b)
  refine above_compare (w := w) (r := r) (f := fun b => (b, false)) (K := fun n => K (n+1)) hr init (fun x hx => ?_) (fun a b e => congrArg Prod.fst e) (fun n => ?_)
    (fun n => ?_) (fun n => ?_) k
  · have hx := hx.trans (cp i₀)
    obtain ⟨i, rfl⟩ : ∃ i, x = kpt hE H i := of_decide_eq_true (congrArg Prod.snd hx)
    exact h0 i
  · refine Prod.ext (decide_eq_decide.mpr (shift_nth hE H h (pt_der hE H i₀) (n+1))) (decide_eq_false fun q => ?_)
    exact G.sc3 _ (G.pL _ q)
  · obtain ⟨m, a, b⟩ := i1 (n+1); exact ⟨m-1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  · obtain ⟨m, a, b⟩ := i2 (n+1); exact ⟨m-1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

theorem comp_shift {K : ℕ → Prop} (h : ComputablePred fun n => K (n+1)) : ComputablePred K := by
  classical
  obtain ⟨t, ht, e⟩ := ComputablePred.computable_iff.mp h
  refine computablePred_of (f := fun n => n.casesOn (decide (K 0)) fun n => t n) (Computable.nat_casesOn (h := fun _ n => t n) .id (.const _) (ht.comp .snd).to₂) fun n => ?_
  cases n with
  | zero => exact decide_eq_true_iff
  | succ n => exact (iff_of_eq (congrFun e n)).symm

/-- A set of numbers that is not computable is infinite with infinite complement. -/
theorem noncomp_inf {K : ℕ → Prop} (h : ¬ ComputablePred K) : (∀ n, ∃ m ≥ n, K m) ∧ ∀ n, ∃ m ≥ n, ¬ K m := by
  classical
  have fin (b : Bool) (N : ℕ) (hN : ∀ n ≥ N, decide (K n) = b) : ComputablePred K := by
    let l : List Bool := (List.range N).map fun n => decide (K n)
    refine computablePred_of (f := fun n => l.getD n b) ((Primrec.list_getD b).comp (.const l) .id).to_comp fun n => ?_
    by_cases hn : n < N
    · simp [l, hn]
    · rw [← decide_eq_true_iff (p := K n), hN n (not_lt.mp hn)]; simp [l, hn]
  constructor <;> intro n <;> by_contra q <;> push Not at q
  · exact h (fin false n fun m hm => decide_eq_false (q m hm))
  · exact h (fin true n fun m hm => decide_eq_true (q m hm))

/-- **The points matter.** There is one set X of ordinals below κ in L_δ[V], computable below ω, such that along every I names can be compared if
the points are not named, and along no nonempty I if they are. -/
theorem points_matter : ∃ X : Lev V (typeLT A), (∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ X.1 ↔ n % 2 = 0) ∧
    (∀ (I : Type u) [LinearOrder I], (words Bool).Compare (iterX hE H I X)) ∧
    ∀ (I : Type u) [LinearOrder I] [Nonempty I], ¬ (words (Bool × Bool)).Compare (ptX hE H I X) := by
  classical
  have nc : ¬ ComputablePred (Kv 0) := fun h => by
    obtain ⟨t, ht, e⟩ := ComputablePred.computable_iff.mp h
    have e' (n) : t n = true ↔ Kv 0 n := (iff_of_eq (congrFun e n)).symm
    exact kv_no_sep ht (fun n k => (e' n).mpr k) fun n k => Bool.eq_false_iff.mpr fun l => kv_unique ((e' n).mp l) k
  have ev : REPred fun n : ℕ => n % 2 = 0 := ComputablePred.to_re (computablePred_of (f := fun n => n % 2 == 0)
    (Primrec.beq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0)).to_comp fun n => beq_iff_eq)
  obtain ⟨X, hX, h⟩ := shift_lev hE H ev (kv_re 0)
  have e := h.fin (kap_pos hE H)
  refine ⟨⟨X, hX⟩, e, fun I _ => (const_compare hE H I _).mpr (even_compare hE H ⟨X, hX⟩ e), fun I _ _ k => nc ?_⟩
  exact comp_shift (shift_compare hE H (X := ⟨X, hX⟩) h (noncomp_inf nc).1 (noncomp_inf nc).2 k)

end Iterates
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.points_matter
#print axioms LogicUnity.CrossRepo.MainCoitPart.shift_lev
