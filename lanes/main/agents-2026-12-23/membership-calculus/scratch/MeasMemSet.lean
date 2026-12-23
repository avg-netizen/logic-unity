import MeasMemIter
import MeasMemWord

/-!
# Order with a set in the iterates

The elements of the image of κ in M_I, with their order, are a linear order (`kapOrd`). `iterC`: this order, coloured by finitely many
sets q₁, …, q_k of M_I and by "x is a point κ_i". `iterX`: coloured by one set X of L_δ[V]. `baseX`: κ itself, coloured by X.

* `iter_occ`: which words occur is decidable, along every I and for all sets q of M_I, also for those named with points. `iter_least`: least copies, if M_I is well-founded.
* `const_occ`, `const_least`, `const_agree`, `const_compare`: for one set X of L_δ[V] (no points) the same words occur in M_I and in κ,
  the least copies in M_I are the images of the least copies in κ, all iterates agree, and names can be compared in M_I iff they can in κ.
  So **without points the calculus with a set of L_δ[V] is a calculus of (κ, <, X), and the iteration is not seen**.
* `one_set`: **there is one set X in L_δ[V], a set of natural numbers, for which no program compares names, along every I.**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- The part K with membership is a linear order. -/
@[reducible] noncomputable def Rich.ordK {S : Str.{v}} {I : Type w} [LinearOrder I] {K : S.M → Prop} {pt : I → S.M} (R : Rich S I K pt) : LinearOrder {x // K x} :=
  have : IsStrictTotalOrder {x // K x} fun a b => S.E a.1 b.1 :=
    { trichotomous := fun a b k1 k2 => Subtype.ext (((R.lin _ _ a.2 b.2).resolve_left k1).resolve_right k2)
      irrefl := fun a => R.irr a.1
      trans := fun _ _ d k1 k2 => (R.tr _ _ d.2 k2).2 _ k1 }
  @linearOrderOfSTO _ (fun a b => S.E a.1 b.1) this (Classical.decRel _)

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]

/-- The elements of the image of κ. -/
def KI : Type (u+1) := {x : SIter hE H I // SIter.mem hE H I x (SIter.kap hE H I)}

noncomputable instance kapOrd : LinearOrder (KI hE H I) := (siter_rich hE H (I := I)).ordK

theorem kap_lt {x y : KI hE H I} : x < y ↔ SIter.mem hE H I x.1 y.1 := Iff.rfl

open Classical in
/-- The world of M_I with the sets q and the points. -/
noncomputable def iterC {k : ℕ} (q : Fin k → SIter hE H I) : (words ((Fin k → Bool) × Bool)).World :=
  { O := KI hE H I
    col := fun x => (fun i => decide (SIter.mem hE H I x.1 (q i)), decide (∃ i, x.1 = SIter.pt hE H i)) }

/-- **Which words occur is decidable**, along every I, for all finite lists of sets and with the points. -/
theorem iter_occ {k : ℕ} (q : Fin k → SIter hE H I) : (words ((Fin k → Bool) × Bool)).Occ (iterC hE H I q) := words_occ _

/-- If M_I is well-founded, there are least copies, for all finite lists of sets and with the points. -/
theorem iter_least (wf : WellFounded (SIter.mem hE H I)) {k : ℕ} (q : Fin k → SIter hE H I) :
    (words ((Fin k → Bool) × Bool)).Least (iterC hE H I q) :=
  words_least (wf := (⟨InvImage.wf (fun x : KI hE H I => x.1) wf⟩ : WellFoundedLT (KI hE H I))) _

open Classical in
/-- The world of M_I with one set. -/
noncomputable def iterX (X : Lev V (typeLT A)) : (words Bool).World :=
  { O := KI hE H I, col := fun x => decide (SIter.mem hE H I x.1 (SIter.cst hE H I X)) }

variable (c) in
open Classical in
/-- κ with the set X. -/
noncomputable def baseX (X : Lev V (typeLT A)) : (words Bool).World :=
  { O := Iio (place c), col := fun x => decide (x.1.toZFSet ∈ X.1) }

theorem below_lev {a : Ordinal.{u}} (h : a < place c) : a.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (h.trans (typein_lt_type _ c))

/-- κ in M_I. -/
noncomputable def jk (a : Iio (place c)) : KI hE H I :=
  ⟨SIter.cst hE H I ⟨a.1.toZFSet, below_lev a.2⟩, (cst_mem hE H _ _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr a.2)⟩

theorem jk_mono : StrictMono (jk hE H I) := fun _ _ h => (cst_mem hE H _ _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)

theorem jk_col (X : Lev V (typeLT A)) (a : Iio (place c)) : (iterX hE H I X).col (jk hE H I a) = (baseX c X).col a :=
  decide_eq_decide.mpr (cst_mem hE H _ _)

/-- The same words occur. -/
theorem const_occ (X : Lev V (typeLT A)) (p : List Bool) : (words Bool).Occurs p (iterX hE H I X) ↔ (words Bool).Occurs p (baseX c X) := by
  classical
  constructor
  · rintro ⟨d, hd, kd⟩
    choose F e using fun i => exists_cl hE H (d i).1
    have h1 : Lg hE H I {s | ∀ i, s ∈ {s | (F i).1 s ∈ (place c).toZFSet}} := lg_fin hE H fun i => by
      have := (d i).2; rw [← e] at this; exact this
    have h2 : Lg hE H I {s | ∀ i, s ∈ {s | ∀ j, s ∈ {s | i < j → (F i).1 s ∈ (F j).1 s}}} := lg_fin hE H fun i => lg_fin hE H fun j => by
      by_cases l : i < j
      · have : SIter.mem hE H I (d i).1 (d j).1 := hd l
        rw [← e, ← e] at this
        exact AE.mono this fun s hs _ => hs
      · exact ae_of_forall _ fun s k => (l k).elim
    have h3 : Lg hE H I {s | ∀ i, s ∈ {s | ((F i).1 s ∈ X.1 ↔ p.get i = true)}} := lg_fin hE H fun i => by
      have k : decide (SIter.mem hE H I (d i).1 (SIter.cst hE H I X)) = p.get i := kd i
      have m2 := los hE H (.mem 0 1 : Fm 2) ![F i, ⟨fun _ => X.1, 0, fun _ => X.1, Fin.elim0, sfun_const₀ hE X.2, rfl⟩]
      have n2 := lg_not hE H (.mem 0 1 : Fm 2) ![F i, ⟨fun _ => X.1, 0, fun _ => X.1, Fin.elim0, sfun_const₀ hE X.2, rfl⟩]
      cases b : p.get i with
      | true =>
        rw [b, decide_eq_true_iff, ← e] at k
        exact AE.mono (show Lg hE H I {s | (F i).1 s ∈ X.1} from k) fun s hs => iff_of_true hs rfl
      | false =>
        rw [b, decide_eq_false_iff_not, ← e] at k
        have : Lg hE H I {s | ¬ (F i).1 s ∈ X.1} := n2.mpr k
        exact AE.mono this fun s hs => iff_of_false hs (by simp)
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae_ne (AE.inter (AE.inter h1 h2) h3)
    choose a ha ea using fun i => Ordinal.mem_toZFSet_iff.mp (hs1 i)
    refine ⟨fun i => ⟨a i, ha i⟩, fun i j l => ?_, fun i => ?_⟩
    · have : (F i).1 s ∈ (F j).1 s := hs2 i j l
      rw [← ea, ← ea] at this
      exact Ordinal.toZFSet_mem_toZFSet_iff.mp this
    · have : (F i).1 s ∈ X.1 ↔ p.get i = true := hs3 i
      rw [← ea] at this
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans this)
  · rintro ⟨d, hd, kd⟩
    exact ⟨jk hE H I ∘ d, (jk_mono hE H I).comp hd, fun i => (jk_col hE H I X _).trans (kd i)⟩

/-- **The least copies in M_I are the images of the least copies in κ.** -/
theorem const_least (X : Lev V (typeLT A)) (p : List Bool) (d) (h : (words Bool).LeastCopy p (baseX c X) d) :
    (words Bool).LeastCopy p (iterX hE H I X) (jk hE H I ∘ d) := by
  classical
  refine ⟨⟨(jk_mono hE H I).comp h.1.1, fun i => (jk_col hE H I X _).trans (h.1.2 i)⟩, fun d' hd' => ?_⟩
  have key (n : ℕ) : ∀ hn : n < p.length, jk hE H I (d ⟨n, hn⟩) ≤ d' ⟨n, hn⟩ := by
    induction n with
    | zero =>
      intro hn
      by_contra l
      have l := not_le.mp l
      -- below d₀ nothing has the colour p₀
      have no : ∀ x ∈ (d ⟨0, hn⟩).1.toZFSet, ¬ (x ∈ X.1 ↔ p.get ⟨0, hn⟩ = true) := fun x hx k => by
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        exact least_gap h ⟨0, hn⟩ (x := (⟨a, ha.trans (d ⟨0, hn⟩).2⟩ : Iio (place c))) ha (fun j l => absurd (show j.val < 0 from l) j.val.not_lt_zero)
          (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans k))
      have kd : decide (SIter.mem hE H I (d' ⟨0, hn⟩).1 (SIter.cst hE H I X)) = p.get ⟨0, hn⟩ := hd'.2 _
      have ld : SIter.mem hE H I (d' ⟨0, hn⟩).1 (SIter.cst hE H I ⟨_, below_lev (d ⟨0, hn⟩).2⟩) := l
      cases b : p.get ⟨0, hn⟩ with
      | true =>
        rw [b, decide_eq_true_iff] at kd
        rw [b] at no
        have := (cst_sat hE H (I := I) (.all 0 (.imp (.mem 2 1) .bot) : Fm 2) ![⟨_, below_lev (d ⟨0, hn⟩).2⟩, X]).mpr fun x hx k => no x hx (iff_of_true k rfl)
        exact this _ ld kd
      | false =>
        rw [b, decide_eq_false_iff_not] at kd
        rw [b] at no
        have := (cst_sat hE H (I := I) (.all 0 (.mem 2 1) : Fm 2) ![⟨_, below_lev (d ⟨0, hn⟩).2⟩, X]).mpr fun x hx => by_contra fun k => no x hx (iff_of_false k (by simp))
        exact kd (this _ ld)
    | succ n ih =>
      intro hn
      by_contra l
      have l := not_le.mp l
      have n' : n < p.length := by omega
      have l2 : jk hE H I (d ⟨n, n'⟩) < d' ⟨n+1, hn⟩ := (ih n').trans_lt (hd'.1 (show (⟨n, n'⟩ : Fin p.length) < ⟨n+1, hn⟩ from Nat.lt_succ_self n))
      have no : ∀ x ∈ (d ⟨n+1, hn⟩).1.toZFSet, (d ⟨n, n'⟩).1.toZFSet ∈ x → ¬ (x ∈ X.1 ↔ p.get ⟨n+1, hn⟩ = true) := fun x hx hx' k => by
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        have ha' := Ordinal.toZFSet_mem_toZFSet_iff.mp hx'
        refine least_gap h ⟨n+1, hn⟩ (x := (⟨a, ha.trans (d ⟨n+1, hn⟩).2⟩ : Iio (place c))) ha (fun j l => ?_)
          (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans k))
        have : j ≤ (⟨n, n'⟩ : Fin p.length) := Nat.lt_succ_iff.mp (show j.val < n+1 from l)
        exact lt_of_le_of_lt (h.1.1.monotone this) (show d ⟨n, n'⟩ < (⟨a, _⟩ : Iio (place c)) from ha')
      have kd : decide (SIter.mem hE H I (d' ⟨n+1, hn⟩).1 (SIter.cst hE H I X)) = p.get ⟨n+1, hn⟩ := hd'.2 _
      have ld : SIter.mem hE H I (d' ⟨n+1, hn⟩).1 (SIter.cst hE H I ⟨_, below_lev (d ⟨n+1, hn⟩).2⟩) := l
      have ld2 : SIter.mem hE H I (SIter.cst hE H I ⟨_, below_lev (d ⟨n, n'⟩).2⟩) (d' ⟨n+1, hn⟩).1 := l2
      cases b : p.get ⟨n+1, hn⟩ with
      | true =>
        rw [b, decide_eq_true_iff] at kd
        rw [b] at no
        have := (cst_sat hE H (I := I) (.all 0 (.imp (.mem 2 3) (.imp (.mem 3 1) .bot)) : Fm 3) ![⟨_, below_lev (d ⟨n+1, hn⟩).2⟩, X, ⟨_, below_lev (d ⟨n, n'⟩).2⟩]).mpr
          fun x hx hx' k => no x hx hx' (iff_of_true k rfl)
        exact this _ ld ld2 kd
      | false =>
        rw [b, decide_eq_false_iff_not] at kd
        rw [b] at no
        have := (cst_sat hE H (I := I) (.all 0 (.imp (.mem 2 3) (.mem 3 1)) : Fm 3) ![⟨_, below_lev (d ⟨n+1, hn⟩).2⟩, X, ⟨_, below_lev (d ⟨n, n'⟩).2⟩]).mpr
          fun x hx hx' => by_contra fun k => no x hx hx' (iff_of_false k (by simp))
        exact kd (this _ ld ld2)
  exact fun i => key i.1 i.2

theorem base_least (X : Lev V (typeLT A)) : (words Bool).Least (baseX c X) := words_least (wf := inferInstanceAs (WellFoundedLT (Iio (place c)))) _

/-- **Part 2** for every I, also if M_I is not well-founded. -/
theorem const_least' (X : Lev V (typeLT A)) : (words Bool).Least (iterX hE H I X) := fun p h => by
  obtain ⟨d, hd⟩ := base_least (c := c) X p ((const_occ hE H I X p).mp h)
  exact ⟨_, const_least hE H I X p d hd⟩

/-- The same tests work in M_I and in κ. -/
theorem const_tests (X : Lev V (typeLT A)) (t) : (words Bool).Tests t (iterX hE H I X) ↔ (words Bool).Tests t (baseX c X) := by
  constructor
  · intro h p q hp hq
    obtain ⟨d, hd⟩ := base_least (c := c) X p hp
    obtain ⟨e, he⟩ := base_least (c := c) X q hq
    obtain ⟨d', e', hd', he', k⟩ := h p q ((const_occ hE H I X p).mpr hp) ((const_occ hE H I X q).mpr hq)
    obtain rfl := Level.least_unique hd' (const_least hE H I X p d hd)
    obtain rfl := Level.least_unique he' (const_least hE H I X q e he)
    exact ⟨d, e, hd, he, fun i j => (k i j).trans (jk_mono hE H I).le_iff_le⟩
  · intro h p q hp hq
    obtain ⟨d, e, hd, he, k⟩ := h p q ((const_occ hE H I X p).mp hp) ((const_occ hE H I X q).mp hq)
    exact ⟨_, _, const_least hE H I X p d hd, const_least hE H I X q e he, fun i j => (k i j).trans (jk_mono hE H I).le_iff_le.symm⟩

/-- **Part 3** does not depend on I. -/
theorem const_compare (X : Lev V (typeLT A)) : (words Bool).Compare (iterX hE H I X) ↔ (words Bool).Compare (baseX c X) :=
  exists_congr fun t => and_congr_right fun _ => const_tests hE H I X t

/-- **Part 4**: all iterates agree. -/
theorem const_agree (X : Lev V (typeLT A)) (J : Type u) [LinearOrder J] : (words Bool).Agree (iterX hE H I X) (iterX hE H J X) := fun p q hp _ hq _ => by
  obtain ⟨d, hd⟩ := base_least (c := c) X p ((const_occ hE H I X p).mp hp)
  obtain ⟨e, he⟩ := base_least (c := c) X q ((const_occ hE H I X q).mp hq)
  exact ⟨_, _, _, _, const_least hE H I X p d hd, const_least hE H I X q e he, const_least hE H J X p d hd, const_least hE H J X q e he,
    fun i j => (jk_mono hE H I).le_iff_le.trans (jk_mono hE H J).le_iff_le.symm⟩

/-! ### One set without comparison -/

theorem num_zf : ∀ n : ℕ, (num n : ZFSet.{u}) = (n : Ordinal.{u}).toZFSet
  | 0 => by rw [Nat.cast_zero, Ordinal.toZFSet_zero]; rfl
  | n+1 => by rw [num, num_zf n, Nat.cast_succ, Ordinal.toZFSet_add_one]

include hE H in
theorem nat_kap : ∀ n : ℕ, (n : Ordinal.{u}) < place c
  | 0 => by rw [Nat.cast_zero]; exact kap_pos hE H
  | n+1 => by have := kap_nomax hE H (nat_kap n); rwa [Order.succ_eq_add_one, ← Nat.cast_succ] at this

include hE H in
theorem hf_kap {x : ZFSet.{u}} (h : Hf x) : ∃ a < place c, x ∈ Lev V a := by
  induction h with
  | empty => exact ⟨_, kap_nomax hE H (kap_pos hE H), by
      have := (ord_mem (V := V) (Order.succ 0) 0).mpr (Order.lt_succ 0)
      rwa [Ordinal.toZFSet_zero] at this⟩
  | insert _ _ hx hy =>
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    exact ⟨_, kap_nomax hE H (max_lt ha hb), lev_insert (lev_mono (le_max_left a b) hx) (lev_mono (le_max_right a b) hy)⟩

include hE H in
/-- Every r.e. set of numbers is in L_δ[V]. -/
theorem re_lev {K : ℕ → Prop} (hK : REPred K) : ∃ X ∈ Lev V (typeLT A), ∀ z, z ∈ X ↔ ∃ n, z = num n ∧ K n := by
  obtain ⟨φ, hφ⟩ := exists_fm.{u} hK
  obtain ⟨p, hp, ep⟩ := lev_cut (V := V) (a := place c) (eq' 0 0 : F 1) Fin.elim0
  have hp' : p ∈ Lev V (typeLT A) := lev_mono (Order.succ_le_of_lt (typein_lt_type _ c)) hp
  have b : Bd.{u+1} 2 fun S x => S.Nm (x 1) ∧ ∃ d, S.E d (x 0) ∧ φ.Sat S ![x 1, d] :=
    (bd_nm ⟨1, fun _ _ => rfl⟩).and (Bd.ex (Q := fun S x d => φ.Sat S ![x 1, d]) ⟨0, fun _ _ => rfl⟩
      ((Bd.sub (Q := fun S x => φ.Sat S x) ⟨φ, fun _ _ => Iff.rfl⟩ (f := ![fun _ x => x 1, fun _ x => x 2])
        (Fin.cases ⟨1, fun _ _ => rfl⟩ (Fin.cases ⟨2, fun _ _ => rfl⟩ fun i => i.elim0))).congr
          fun S x => iff_of_eq (congrArg (φ.Sat S) (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))))
  obtain ⟨X, hX, eX⟩ := lev_sep hE c (lev_kap (c := c) hE) hp' b
  refine ⟨X, hX, fun z => (eX z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, h, d, -, k⟩
    obtain ⟨n, rfl⟩ := nmZ.mp h
    exact ⟨n, rfl, (hφ n).1 V d k⟩
  · rintro ⟨n, rfl, k⟩
    obtain ⟨d, hd, kd⟩ := (hφ n).2 k
    obtain ⟨a, ha, la⟩ := hf_kap hE H hd
    refine ⟨by rw [num_zf]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (nat_kap hE H n), nmZ.mpr ⟨n, rfl⟩, d, ?_, kd V⟩
    exact (ep d).mpr ⟨lev_mono ha.le la, rfl⟩

/-- **One set for which part 3 fails along every I**: a set of natural numbers in L_δ[V]. Parts 1, 2 and 4 hold. -/
theorem one_set : ∃ X : Lev V (typeLT A), ∀ (I : Type u) [LinearOrder I], (words Bool).Occ (iterX hE H I X) ∧ (words Bool).Least (iterX hE H I X) ∧
    ¬ (words Bool).Compare (iterX hE H I X) := by
  classical
  obtain ⟨X, hX, eX⟩ := re_lev hE H (kv_re 0)
  refine ⟨⟨X, hX⟩, fun I _ => ⟨words_occ _, const_least' hE H I _, fun h => ?_⟩⟩
  have h := words_compare (baseX c ⟨X, hX⟩) (g := fun n => (⟨(n : Ordinal.{u}), nat_kap hE H n⟩ : Iio (place c)))
    (fun a b l => show (a : Ordinal.{u}) < b from Nat.cast_lt.mpr l)
    (fun n x l => by
      obtain ⟨m, e⟩ := Ordinal.lt_omega0.mp ((show x.1 < (n : Ordinal.{u}) from l).trans (Ordinal.natCast_lt_omega0 n))
      exact ⟨m, Subtype.ext e⟩)
    ((const_compare hE H I _).mp h)
  obtain ⟨t, ht, e⟩ := ComputablePred.computable_iff.mp h
  have e' (n) : t n = true ↔ Kv 0 n := by
    refine (iff_of_eq (congrFun e n)).symm.trans (decide_eq_true_iff.trans ?_)
    rw [← num_zf, eX]
    exact ⟨fun ⟨m, h, k⟩ => num_inj h ▸ k, fun k => ⟨n, rfl, k⟩⟩
  exact kv_no_sep ht (fun n k => (e' n).mpr k) fun n k => Bool.eq_false_iff.mpr fun l => kv_unique ((e' n).mp l) k

/-! ### Addition -/

/-- **With addition already occurrence computes the sets**: the pattern "x₀ is in {1}, x_{k+1} = x_k + x₀ for k < n, and x_n is in X"
occurs iff n + 1 is in X. -/
theorem add_occ (X : Set Ordinal.{u}) (n : ℕ) :
    (∃ x : ℕ → Ordinal.{u}, x 0 ∈ ({1} : Set Ordinal.{u}) ∧ (∀ k < n, x (k+1) = x k + x 0) ∧ x n ∈ X) ↔ ((n+1 : ℕ) : Ordinal.{u}) ∈ X := by
  constructor
  · rintro ⟨x, h0, h1, h2⟩
    have (k : ℕ) (hk : k ≤ n) : x k = ((k+1 : ℕ) : Ordinal.{u}) := by
      induction k with
      | zero => simpa using h0
      | succ k ih => rw [h1 k hk, ih (by omega), show x 0 = 1 from h0, ← Nat.cast_succ]
    rwa [this n le_rfl] at h2
  · exact fun h => ⟨fun k => ((k+1 : ℕ) : Ordinal.{u}), by simp, fun k _ => by simp, h⟩

end Iterates
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.iter_occ
#print axioms LogicUnity.CrossRepo.MainCoitPart.const_agree
#print axioms LogicUnity.CrossRepo.MainCoitPart.const_compare
#print axioms LogicUnity.CrossRepo.MainCoitPart.one_set
#print axioms LogicUnity.CrossRepo.MainCoitPart.add_occ
#print axioms LogicUnity.CrossRepo.MainCoitPart.iter_least
