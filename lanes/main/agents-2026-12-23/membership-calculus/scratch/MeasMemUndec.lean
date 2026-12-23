import MeasMemRep
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepLos
import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import Mathlib.Computability.PartrecCode

/-!
# Patterns with bounded facts: occurrence and comparison are undecidable

Facts: a finite list R of bounded formulas in three variables; a pattern is a finite list of facts (r, i, j, k), "R_r holds of the points
i, j, k". `los_holds`: a pattern holds of classes in M_I iff it holds of the values almost everywhere. `occ_iter`: so **a pattern of
bounded facts occurs in M_I iff it occurs in L_δ[V]**, for every index order I (points κ_i are not named here).

`undecidable`: there are three bounded formulas in membership and equality only, "x = ∅", "y = x ∪ {x}" and one χ(x, d, y), with:
no program decides which patterns occur in M_I; and there are patterns q(n) (computable in n) whose point n+2 has the same value, ∅ or
{∅}, in all copies, and no program finds the value for all q(n) that occur. So parts 1 and 3 of the benchmark test fail, for every I.
`no_occ`, `no_compare`: the same for every `Level` into which these patterns translate by a program.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v a b

/-! ### Patterns of facts -/

/-- A fact: a formula of the list and three points. -/
abbrev TFact (m : ℕ) : Type := Fin m × ℕ × ℕ × ℕ

/-- The facts of p hold for the points x. -/
def Holds {m : ℕ} (S : Str.{v}) (R : Fin m → Fm 3) (p : List (TFact m)) (x : ℕ → S.M) : Prop :=
  ∀ f ∈ p, (R f.1).Sat S ![x f.2.1, x f.2.2.1, x f.2.2.2]

/-- The pattern occurs. -/
def OccF {m : ℕ} (S : Str.{v}) (R : Fin m → Fm 3) (p : List (TFact m)) : Prop := ∃ x, Holds S R p x

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I : Type u} [LinearOrder I] {m : ℕ} (R : Fin m → Fm 3)

theorem los_holds (p : List (TFact m)) (F : ℕ → SName c V I) :
    Holds (siterS hE H I) R p (fun k => SIter.cl hE H (F k)) ↔ Lg hE H I {s | Holds (ZV V) R p fun k => (F k).1 s} := by
  have one (f : TFact m) : (R f.1).Sat (siterS hE H I) ![SIter.cl hE H (F f.2.1), SIter.cl hE H (F f.2.2.1), SIter.cl hE H (F f.2.2.2)] ↔
      Lg hE H I {s | (R f.1).Sat (ZV V) ![(F f.2.1).1 s, (F f.2.2.1).1 s, (F f.2.2.2).1 s]} := by
    have := los hE H (R f.1) ![F f.2.1, F f.2.2.1, F f.2.2.2]
    convert this using 2
    · funext i; fin_cases i <;> rfl
    · ext s; refine iff_of_eq (congrArg ((R f.1).Sat (ZV V)) ?_); funext i; fin_cases i <;> rfl
  constructor
  · intro h
    induction p with
    | nil => exact ae_of_forall _ fun s f hf => absurd hf List.not_mem_nil
    | cons f p ih =>
      refine AE.mono (AE.inter ((one f).mp (h f List.mem_cons_self)) (ih fun g hg => h g (List.mem_cons_of_mem _ hg))) fun s hs g hg => ?_
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hs.1
      · exact hs.2 g hg
  · exact fun h f hf => (one f).mpr (AE.mono h fun s hs => hs f hf)

/-- **A pattern of bounded facts occurs in M_I iff it occurs in L_δ[V].** -/
theorem occ_iter (p : List (TFact m)) : OccF (siterS hE H I) R p ↔ ∃ x : ℕ → Lev V (typeLT A), Holds (ZV V) R p fun k => (x k).1 := by
  constructor
  · rintro ⟨x, h⟩
    choose F e using fun k => exists_cl hE H (x k)
    obtain rfl : (fun k => SIter.cl hE H (F k)) = x := funext e
    obtain ⟨s, hs⟩ := (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae_ne ((los_holds hE H R p F).mp h)
    refine ⟨fun k => ⟨(F k).1 s, ?_⟩, hs⟩
    obtain ⟨n, f, a, hf, e⟩ := (F k).2
    rw [e]; exact hf.into _
  · rintro ⟨x, h⟩
    exact ⟨fun k => SIter.cst hE H I (x k), (los_holds hE H R p _).mpr ((lg_const hE H I _).mpr h)⟩

/-- Hereditarily finite sets are in L_δ[V]. -/
theorem hf_lev (hE : Ample (typeLT A)) (c : A) {x : ZFSet.{u}} (h : Hf x) : x ∈ Lev V (typeLT A) := by
  have l : Order.IsSuccLimit (typeLT A) := by
    obtain ⟨h0, h⟩ := (lim_iff' _).mp (hE.closed (pos_type c)).1
    refine ⟨fun h => absurd (h (zero_le (a := typeLT A))) (not_le_of_gt h0), fun a k => ?_⟩
    obtain ⟨z, h1, h2⟩ := h a k.1
    exact k.2 h2 h1
  induction h with
  | empty =>
    obtain ⟨s, hs, e⟩ := lev_cut (V := V) (a := (0 : Ordinal.{u})) (eq' 0 0 : F 1) Fin.elim0
    have : s = ∅ := (ZFSet.eq_empty s).mpr fun z hz => by
      obtain ⟨k, -⟩ := (e z).mp hz
      obtain ⟨b, hb, -⟩ := mem_lev.mp k
      exact absurd hb not_lt_zero
    exact lev_mono (l.succ_lt (pos_type c)).le (this ▸ hs)
  | @insert x y _ _ hx hy =>
    rw [lev_limit l] at hx hy
    simp only [mem_iUnion, mem_Iio, exists_prop] at hx hy
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    have hx := lev_mono (V := V) (le_max_left a b) hx
    have hy := lev_mono (V := V) (le_max_right a b) hy
    obtain ⟨s, hs, e⟩ := lev_cut (V := V) (a := max a b) (or' (eq' 2 0) (mem' 2 1) : F 3) ![⟨x, hx⟩, ⟨y, hy⟩]
    have : s = insert x y := by
      ext z
      rw [e, ZFSet.mem_insert_iff]
      constructor
      · rintro ⟨h, k⟩
        rw [In', tr_or] at k
        exact k.imp (congrArg Subtype.val) id
      · intro h
        have hz : z ∈ Lev V (max a b) := h.elim (fun e => e ▸ hx) fun h => lev_transitive (V := V) _ _ hy _ h
        refine ⟨hz, ?_⟩; rw [In', tr_or]
        exact h.imp (fun e => Subtype.ext e) id
    rw [← this]
    exact lev_mono (l.succ_lt (max_lt ha hb)).le hs

end Iterates

/-! ### The three formulas -/

/-- The programs with value i at 0. -/
def Kv (i n : ℕ) : Prop := i ∈ (Denumerable.ofNat Nat.Partrec.Code n).eval 0

theorem kv_re (i : ℕ) : REPred (Kv i) := by
  have h1 : Partrec fun n : ℕ => (Denumerable.ofNat Nat.Partrec.Code n).eval 0 :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)
  have h2 : Computable fun m : ℕ => if m = i then some () else none :=
    (Primrec.ite (Primrec.eq.comp .id (.const i)) (.const _) (.const _)).to_comp
  have h3 : Partrec₂ fun (_ : ℕ) (m : ℕ) => ((if m = i then some () else none : Option Unit) : _root_.Part Unit) := (h2.comp Computable.snd).ofOption
  refine (h1.bind h3).dom_re.of_eq fun n => ?_
  rw [Part.dom_iff_mem]
  simp only [Part.mem_bind_iff, Part.mem_ofOption]
  constructor
  · rintro ⟨_, m, hm, k⟩
    split_ifs at k with e
    · exact e ▸ hm
    · exact absurd k (by simp)
  · exact fun h => ⟨(), i, h, by simp⟩

/-- The pattern q(n): 0, 1, …, n are the numerals, and χ holds of n, n+1, n+2. -/
def qp (n : ℕ) : List (TFact 3) := (List.range n).map (fun k => (1, k, k+1, 0)) ++ [(0, 0, 0, 0), (2, n, n+1, n+2)]

theorem qp_comp : Computable qp := by
  have s : Primrec fun k : ℕ => k + 1 := Primrec.succ
  refine Primrec.to_comp (Primrec.list_append.comp (Primrec.list_map .list_range ?_) ?_)
  · exact ((Primrec.const 1).pair (Primrec.snd.pair ((s.comp Primrec.snd).pair (.const 0)))).to₂
  · exact Primrec.list_cons.comp (.const _) (Primrec.list_cons.comp
      ((Primrec.const 2).pair (Primrec.id.pair (s.pair (s.comp s)))) (.const _))

/-- What the three formulas say about sets. -/
structure Says (R : Fin 3 → Fm 3) : Prop where
  sound : ∀ (V : Set ZFSet.{u}) (n : ℕ) (x : ℕ → ZFSet.{u}), Holds (ZV V) R (qp n) x → (x (n+2) = num 0 ∧ Kv 0 n) ∨ (x (n+2) = num 1 ∧ Kv 1 n)
  full : ∀ (i : Fin 2) (n : ℕ), Kv i n → ∃ x : ℕ → ZFSet.{u}, (∀ k, Hf (x k)) ∧ ∀ V, Holds (ZV V) R (qp n) x

theorem exists_good : ∃ R : Fin 3 → Fm 3, Says.{u} R := by
  obtain ⟨φ, hφ⟩ := exists_fm.{u} (kv_re 0)
  obtain ⟨ψ, hψ⟩ := exists_fm.{u} (kv_re 1)
  have v (i : Fin 3) : Vr.{u+1} 3 fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  have sb (φ : Fm 2) : Bd.{u+1} 3 fun S x => φ.Sat S ![x 0, x 1] :=
    (Bd.sub (Q := fun S x => φ.Sat S x) ⟨φ, fun _ _ => Iff.rfl⟩ (f := ![fun _ x => x 0, fun _ x => x 1]) (Fin.cases (v 0) (Fin.cases (v 1) fun i => i.elim0))).congr
      fun S x => iff_of_eq (congrArg _ (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  obtain ⟨R0, h0⟩ := bd_emp (v 0)
  obtain ⟨R1, h1⟩ := bd_suc (v 0) (v 1)
  obtain ⟨R2, h2⟩ := ((bd_emp (v 2)).and (sb φ)).or
    ((Bd.ex (Q := fun S x z => S.Emp z ∧ S.Suc z (x 2)) (v 2) ((bd_emp .last).and (bd_suc .last (v 2).up))).and (sb ψ))
  have e1 {V : Set ZFSet.{u}} {y : ZFSet.{u}} : (∃ z, (ZV V).E z y ∧ ((ZV V).Emp z ∧ (ZV V).Suc z y)) ↔ y = num 1 := by
    constructor
    · rintro ⟨z, -, h, k⟩; rw [sucZ.mp k, empZ.mp h]; rfl
    · rintro rfl; exact ⟨num 0, mem_num.mpr ⟨0, one_pos, rfl⟩, empZ.mpr rfl, sucZ.mpr rfl⟩
  have key (V : Set ZFSet.{u}) (n : ℕ) (x : ℕ → ZFSet.{u}) : Holds (ZV V) ![R0, R1, R2] (qp n) x ↔ (∀ k < n, x (k+1) = insert (x k) (x k)) ∧ x 0 = num 0 ∧
      ((x (n+2) = num 0 ∧ φ.Sat (ZV V) ![x n, x (n+1)]) ∨ (x (n+2) = num 1 ∧ ψ.Sat (ZV V) ![x n, x (n+1)])) := by
    have a0 : R0.Sat (ZV V) ![x 0, x 0, x 0] ↔ x 0 = num 0 := (h0 _ _).symm.trans empZ
    have a1 (k : ℕ) : R1.Sat (ZV V) ![x k, x (k+1), x 0] ↔ x (k+1) = insert (x k) (x k) := (h1 _ _).symm.trans sucZ
    have a2 : R2.Sat (ZV V) ![x n, x (n+1), x (n+2)] ↔ ((x (n+2) = num 0 ∧ φ.Sat (ZV V) ![x n, x (n+1)]) ∨ (x (n+2) = num 1 ∧ ψ.Sat (ZV V) ![x n, x (n+1)])) :=
      (h2 _ _).symm.trans (or_congr (and_congr_left' empZ) (and_congr_left' e1))
    rw [← a0, ← a2]
    constructor
    · intro h
      exact ⟨fun k hk => (a1 k).mp (h (1, k, k+1, 0) (by simp [qp, hk])), h (0, 0, 0, 0) (by simp [qp]), h (2, n, n+1, n+2) (by simp [qp])⟩
    · rintro ⟨k1, k2, k3⟩ f hf
      simp only [qp, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with ⟨k, hk, rfl⟩ | rfl | rfl
      · exact (a1 k).mpr (k1 k hk)
      · exact k2
      · exact k3
  refine ⟨![R0, R1, R2], ⟨fun V n x h => ?_, fun i n h => ?_⟩⟩
  · obtain ⟨k1, k2, k3⟩ := (key V n x).mp h
    have nm (k : ℕ) (hk : k ≤ n) : x k = num k := by
      induction k with
      | zero => exact k2
      | succ k ih => rw [k1 k hk, ih (by omega)]; rfl
    rw [nm n le_rfl] at k3
    exact k3.imp (fun h => ⟨h.1, (hφ n).1 V _ h.2⟩) fun h => ⟨h.1, (hψ n).1 V _ h.2⟩
  · have mk (d : ZFSet.{u}) (hd : Hf d) (j : ℕ) (hj : ∀ V, (j = 0 ∧ φ.Sat (ZV V) ![num n, d]) ∨ (j = 1 ∧ ψ.Sat (ZV V) ![num n, d])) :
        ∃ x : ℕ → ZFSet.{u}, (∀ k, Hf (x k)) ∧ ∀ V, Holds (ZV V) ![R0, R1, R2] (qp n) x := by
      refine ⟨fun k => if k ≤ n then num k else if k = n+1 then d else num j, fun k => ?_, fun V => (key V n _).mpr ⟨fun k hk => ?_, ?_, ?_⟩⟩
      · dsimp only; split_ifs
        exacts [hf_num _, hd, hf_num _]
      · rw [if_pos (by omega), if_pos (by omega)]; rfl
      · rw [if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), if_pos le_rfl, if_neg (by omega), if_pos rfl]
        exact (hj V).imp (fun h => ⟨by rw [h.1], h.2⟩) fun h => ⟨by rw [h.1], h.2⟩
    fin_cases i
    · obtain ⟨d, hd, k⟩ := (hφ n).2 h
      exact mk d hd 0 fun V => .inl ⟨rfl, k V⟩
    · obtain ⟨d, hd, k⟩ := (hψ n).2 h
      exact mk d hd 1 fun V => .inr ⟨rfl, k V⟩

/-! ### No program -/

theorem kv_unique {n : ℕ} (h : Kv 0 n) (k : Kv 1 n) : False := absurd (Part.mem_unique h k) (by decide)

/-- No program decides which of these programs have value 0 or 1. -/
theorem kv_no_dom {t : ℕ → Bool} (ht : Computable t) (h : ∀ n, t n = true ↔ Kv 0 n ∨ Kv 1 n) : False := by
  have p : Partrec₂ fun (c : Nat.Partrec.Code) (_ : ℕ) => cond (t (Encodable.encode c)) Part.none (Part.some 0) :=
    Partrec.cond (ht.comp (Computable.encode.comp Computable.fst)) Partrec.none (Computable.const 0)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ p
  have e (i : ℕ) : Kv i (Encodable.encode c) ↔ i ∈ (cond (t (Encodable.encode c)) Part.none (Part.some 0) : _root_.Part ℕ) := by
    rw [Kv, Denumerable.ofNat_encode, hc]
  have := h (Encodable.encode c)
  rw [e, e] at this
  cases k : t (Encodable.encode c) <;> simp [k] at this

/-- No program separates value 0 from value 1. -/
theorem kv_no_sep {t : ℕ → Bool} (ht : Computable t) (h0 : ∀ n, Kv 0 n → t n = true) (h1 : ∀ n, Kv 1 n → t n = false) : False := by
  have p : Partrec₂ fun (c : Nat.Partrec.Code) (_ : ℕ) => (Part.some (cond (t (Encodable.encode c)) 1 0) : _root_.Part ℕ) :=
    (Computable.cond (ht.comp (Computable.encode.comp Computable.fst)) (Computable.const 1) (Computable.const 0) :
      Computable fun x : Nat.Partrec.Code × ℕ => cond (t (Encodable.encode x.1)) 1 0)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ p
  have e (i : ℕ) : Kv i (Encodable.encode c) ↔ i ∈ (Part.some (cond (t (Encodable.encode c)) 1 0) : _root_.Part ℕ) := by
    rw [Kv, Denumerable.ofNat_encode, hc]
  cases k : t (Encodable.encode c)
  · have := h0 _ ((e 0).mpr (by simp [k])); rw [k] at this; exact absurd this (by decide)
  · have := h1 _ ((e 1).mpr (by simp [k])); rw [k] at this; exact absurd this (by decide)

/-! ### The limit from above -/

section Limit
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

/-- The class of the numeral n. -/
noncomputable def numI (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] (n : ℕ) : SIter hE H I :=
  SIter.cst hE H I ⟨num n, hf_lev hE c (hf_num n)⟩

/-- **The limit from above**: with three fixed bounded formulas as facts, occurrence is undecidable in every iterate, and so is the value
of names: the point n+2 of q(n) has the value 0 or 1, the same in all copies, and no program finds it for all q(n) that occur. -/
theorem undecidable : ∃ R : Fin 3 → Fm 3, ∀ {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I],
    (¬ ComputablePred fun p => OccF (siterS hE H I) R p) ∧ (¬ ComputablePred fun n => OccF (siterS hE H I) R (qp n)) ∧
    (∀ n x, Holds (siterS hE H I) R (qp n) x → x (n+2) = numI hE H I 0 ∨ x (n+2) = numI hE H I 1) ∧
    (∀ n x y, Holds (siterS hE H I) R (qp n) x → Holds (siterS hE H I) R (qp n) y → x (n+2) = y (n+2)) ∧
    ¬ ∃ t : ℕ → Bool, Computable t ∧ ∀ n x, Holds (siterS hE H I) R (qp n) x → (t n = true ↔ x (n+2) = numI hE H I 0) := by
  obtain ⟨R, g⟩ := exists_good.{u}
  refine ⟨R, fun {A} _ _ {c V} hE H I _ => ?_⟩
  have ne : numI hE H I 0 ≠ numI hE H I 1 := fun e => absurd (num_inj ((lg_const hE H I (num 0 = num 1)).mp ((cl_eq hE H).mp e))) (by decide)
  have full (i : Fin 2) (n : ℕ) (h : Kv i n) : OccF (siterS hE H I) R (qp n) := by
    obtain ⟨x, hx, k⟩ := g.full i n h
    exact (occ_iter hE H R _).mpr ⟨fun k => ⟨x k, hf_lev hE c (hx k)⟩, k V⟩
  have sound (n : ℕ) (x : ℕ → SIter hE H I) (h : Holds (siterS hE H I) R (qp n) x) :
      (x (n+2) = numI hE H I 0 ∧ Kv 0 n) ∨ (x (n+2) = numI hE H I 1 ∧ Kv 1 n) := by
    choose F e using fun k => exists_cl hE H (x k)
    obtain rfl : (fun k => SIter.cl hE H (F k)) = x := funext e
    have l := (los_holds hE H R _ F).mp h
    obtain ⟨s, hs⟩ := (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae_ne l
    rcases g.sound V n (fun k => (F k).1 s) hs with ⟨-, k⟩ | ⟨-, k⟩
    · refine .inl ⟨(cl_eq hE H).mpr (AE.mono l fun s hs => ?_), k⟩
      exact (g.sound V n (fun k => (F k).1 s) hs).elim (fun h => h.1) fun h => (kv_unique k h.2).elim
    · refine .inr ⟨(cl_eq hE H).mpr (AE.mono l fun s hs => ?_), k⟩
      exact (g.sound V n (fun k => (F k).1 s) hs).elim (fun h => (kv_unique h.2 k).elim) fun h => h.1
  have q : ¬ ComputablePred fun n => OccF (siterS hE H I) R (qp n) := fun h => by
    obtain ⟨t, ht, e⟩ := ComputablePred.computable_iff.mp h
    refine kv_no_dom ht fun n => (iff_of_eq (congrFun e n)).symm.trans ⟨fun ⟨x, hx⟩ => (sound n x hx).imp And.right And.right, ?_⟩
    rintro (k | k)
    · exact full 0 n k
    · exact full 1 n k
  refine ⟨fun h => q ?_, q, fun n x h => (sound n x h).imp And.left And.left, fun n x y h k => ?_, ?_⟩
  · obtain ⟨t, ht, e⟩ := ComputablePred.computable_iff.mp h
    exact ComputablePred.computable_iff.mpr ⟨_, ht.comp qp_comp, funext fun n => congrFun e (qp n)⟩
  · rcases sound n x h with ⟨e, a⟩ | ⟨e, a⟩ <;> rcases sound n y k with ⟨e', a'⟩ | ⟨e', a'⟩
    · rw [e, e']
    · exact (kv_unique a a').elim
    · exact (kv_unique a' a).elim
    · rw [e, e']
  · rintro ⟨t, ht, h⟩
    refine kv_no_sep ht (fun n k => ?_) fun n k => ?_
    · obtain ⟨x, hx⟩ := full 0 n k
      exact (h n x hx).mpr ((sound n x hx).elim And.left fun h => (kv_unique k h.2).elim)
    · obtain ⟨x, hx⟩ := full 1 n k
      refine Bool.eq_false_iff.mpr fun e => ne ?_
      rw [← (h n x hx).mp e]
      exact (sound n x hx).elim (fun h => (kv_unique h.2 k).elim) And.left

end Limit

/-- **No level decides occurrence** if the patterns q(n) translate into it by a program that keeps occurrence. -/
theorem no_occ (L : MainBench.Level.{a, b}) (w : L.World) {P : ℕ → Prop} (hP : ¬ ComputablePred P) {f : ℕ → L.Pat} (hf : Computable f)
    (h : ∀ n, L.Occurs (f n) w ↔ P n) : ¬ L.Occ w := fun k => by
  obtain ⟨t, ht, e⟩ := ComputablePred.computable_iff.mp k
  exact hP (ComputablePred.computable_iff.mpr ⟨_, ht.comp hf, funext fun n => (propext (h n)).symm.trans (congrFun e (f n))⟩)

/-- **No level compares names** if the patterns q(n) translate into it by a program that keeps occurrence, such that a point i(n) of the
least copy of f(n) is below the point j(n) iff the value of q(n) is 0. -/
theorem no_compare (L : MainBench.Level.{a, b}) (w : L.World) {f : ℕ → L.Pat} (hf : Computable f) {i j : ℕ → ℕ} (hi : Computable i) (hj : Computable j)
    (l : ∀ n, i n < L.size (f n) ∧ j n < L.size (f n)) (occ : ∀ n, Kv 0 n ∨ Kv 1 n → L.Occurs (f n) w)
    (h : ∀ n c, L.LeastCopy (f n) w c → (c ⟨i n, (l n).1⟩ ≤ c ⟨j n, (l n).2⟩ ↔ Kv 0 n)) : ¬ L.Compare w := by
  rintro ⟨t, ht, k⟩
  have key (n : ℕ) (o : Kv 0 n ∨ Kv 1 n) : t ((f n, i n), (f n, j n)) = true ↔ Kv 0 n := by
    obtain ⟨c, d, hc, hd, e⟩ := k (f n) (f n) (occ n o) (occ n o)
    obtain rfl := MainBench.Level.least_unique hc hd
    exact (e ⟨i n, (l n).1⟩ ⟨j n, (l n).2⟩).trans (h n c hc)
  refine kv_no_sep (ht.comp ((hf.pair hi).pair (hf.pair hj))) (fun n o => (key n (.inl o)).mpr o) fun n o => ?_
  exact Bool.eq_false_iff.mpr fun e => kv_unique ((key n (.inr o)).mp e) o

end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.undecidable
#print axioms LogicUnity.CrossRepo.MainCoitPart.occ_iter
