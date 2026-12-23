import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import Mathlib.Order.Fin.Tuple
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic

/-!
# For each part of the test a calculus that fails it

These calculi are artificial. Each has finite patterns and passes the parts that do not depend on the one it fails.

| calculus | fails | passes |
|---|---|---|
| `halting` | `Occ` | `Least`, `Compare`, `Agree`, `Recover` |
| `fork` | `Least` (so `Compare`, `Agree`) | `Occ`, `Front`, `Recover` |
| `hidden` | `Compare`, `Front` | `Occ`, `Least`, `Agree`, `Recover` |
| `swap` | `Agree` | `Occ`, `Least`, `Compare`, `Recover` |
| `bare` | `Recover` | `Occ`, `Least`, `Compare`, `Agree` |
| `spread` | `Front` (infinitely many minimal copies) | `Occ` |
| `apart` | `Common` | all five parts |

`point_passes`: a calculus with one point passes. So the test does not measure strength.
-/

namespace LogicUnity.CrossRepo.MainBench

set_option autoImplicit false

open Nat.Partrec (Code)

/-- The code halts on 0. -/
def Halts (c : Code) : Prop := (c.eval 0).Dom

theorem halts_not : ¬ ComputablePred Halts := ComputablePred.halting_problem 0

theorem halts_zero : Halts Code.zero := trivial

/-! ### Part 1 -/

/-- One point; the pattern c occurs iff the program c halts. -/
abbrev halting : Level.{0, 0} where
  Pat := Code
  size _ := 1
  size_comp := Computable.const 1
  World := Unit
  Pt _ := Unit
  Copy c _ _ := Halts c
  Emb _ _ _ := True

theorem halting_guard : ¬ halting.Occ () ∧ halting.Least () ∧ halting.Compare () ∧ halting.Agree () () ∧
    halting.Recover () () := by
  have l : halting.Least () := fun p ⟨c, hc⟩ => ⟨c, hc, fun _ _ _ => le_rfl⟩
  refine ⟨fun h => halts_not (h.of_eq fun c => ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => (), h⟩⟩), l, ?_,
    (Level.agree_self _).mpr l, fun g => ⟨fun _ => trivial, fun _ _ _ h => h⟩⟩
  refine ⟨fun _ => true, Computable.const true, fun p q hp hq => ?_⟩
  obtain ⟨c, hc⟩ := l p hp
  obtain ⟨d, hd⟩ := l q hq
  exact ⟨c, d, hc, hd, fun _ _ => iff_of_true rfl (le_refl ())⟩

/-! ### Part 2 -/

/-- One pattern with two points and the copies (0, 2) and (1, 1). -/
abbrev fork : Level.{0, 0} where
  Pat := Unit
  size _ := 2
  size_comp := Computable.const 2
  World := Unit
  Pt _ := ℕ
  Copy _ _ c := (c 0 = 0 ∧ c 1 = 2) ∨ (c 0 = 1 ∧ c 1 = 1)
  Emb _ _ g := g 1 = 1 ∧ g 0 = 0 ∧ g 2 = 2 ∨ g 1 = 1 ∧ g 0 = 1 ∧ g 2 = 1

theorem fork_minimal (c : Fin 2 → ℕ) : Minimal (fork.Copy () ()) c ↔ c = ![0, 2] ∨ c = ![1, 1] := by
  have two (c : Fin 2 → ℕ) : fork.Copy () () c ↔ c = ![0, 2] ∨ c = ![1, 1] := by
    refine or_congr ?_ ?_ <;>
    · constructor
      · rintro ⟨h, k⟩
        funext i
        fin_cases i
        · exact h
        · exact k
      · rintro rfl
        exact ⟨rfl, rfl⟩
  constructor
  · exact fun m => (two c).mp m.prop
  · intro h
    refine ⟨(two c).mpr h, fun d hd l => ?_⟩
    have l0 := l 0
    have l1 := l 1
    rcases h with rfl | rfl <;> rcases (two d).mp hd with rfl | rfl
    · exact le_rfl
    · exact absurd l0 (by decide)
    · exact absurd l1 (by decide)
    · exact le_rfl

theorem fork_guard : ¬ fork.Least () ∧ fork.Occ () ∧ fork.Front () ∧ fork.Recover () () := by
  have front : fork.Front () := by
    have nm (c : Fin 2 → ℕ) : Level.Names (L := fork) (w := ()) some (List.ofFn c) c := rfl
    refine ⟨ℕ, inferInstance, some, fun n => decide (n.1 ≤ n.2), fun _ => [[0, 2], [1, 1]],
      Primrec.nat_le.decide.to_comp, Computable.const _, ?_, fun p => ⟨fun v hv => ?_, fun d hd => ?_⟩⟩
    · rintro a b _ _ ⟨⟩ ⟨⟩
      exact decide_eq_true_iff
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨![0, 2], (fork_minimal _).mpr (.inl rfl), nm ![0, 2]⟩
      · obtain rfl := List.mem_singleton.mp hv
        exact ⟨![1, 1], (fork_minimal _).mpr (.inr rfl), nm ![1, 1]⟩
    · obtain ⟨c, l, m⟩ := exists_minimal_le_of_wellFoundedLT (α := Fin 2 → ℕ) (fork.Copy () ()) d hd
      refine ⟨c, l, m, ?_⟩
      rcases (fork_minimal c).mp m with rfl | rfl
      · exact ⟨[0, 2], by simp, nm ![0, 2]⟩
      · exact ⟨[1, 1], by simp, nm ![1, 1]⟩
  refine ⟨?_, front.occ, front, fun g => ?_⟩
  · intro h
    obtain ⟨c, hc⟩ := h () ⟨![0, 2], .inl ⟨rfl, rfl⟩⟩
    have a := hc.minimal_iff.mp ((fork_minimal ![0, 2]).mpr (.inl rfl))
    have b := hc.minimal_iff.mp ((fork_minimal ![1, 1]).mpr (.inr rfl))
    exact absurd (congrFun (a.trans b.symm) 0) (by decide)
  · constructor
    · intro H
      have a : (g 0 = 0 ∧ g 2 = 2) ∨ (g 0 = 1 ∧ g 2 = 1) := H () ![0, 2] (.inl ⟨rfl, rfl⟩)
      have b : (g 1 = 0 ∧ g 1 = 2) ∨ (g 1 = 1 ∧ g 1 = 1) := H () ![1, 1] (.inr ⟨rfl, rfl⟩)
      have b : g 1 = 1 := b.elim (fun h => absurd (h.1.symm.trans h.2) (by decide)) fun h => h.1
      exact a.imp (fun h => ⟨b, h⟩) fun h => ⟨b, h⟩
    · rintro H p c (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · change (g (c 0) = 0 ∧ g (c 1) = 2) ∨ (g (c 0) = 1 ∧ g (c 1) = 1)
        rw [h0, h1]
        rcases H with h | h
        · exact .inl h.2
        · exact .inr h.2
      · change (g (c 0) = 0 ∧ g (c 1) = 2) ∨ (g (c 0) = 1 ∧ g (c 1) = 1)
        rw [h0, h1]
        rcases H with h | h <;> exact .inr ⟨h.1, h.1⟩

/-! ### Part 3 -/

open Classical in
/-- The value of the pattern c: 0 if the program c halts, 1 if not. -/
noncomputable def hval (c : Code) : ℕ := if Halts c then 0 else 1

/-- Every pattern has one point and one copy, the point `hval c`. -/
noncomputable abbrev hidden : Level.{0, 0} where
  Pat := Code
  size _ := 1
  size_comp := Computable.const 1
  World := Unit
  Pt _ := ℕ
  Copy c _ d := d 0 = hval c
  Emb _ _ g := g 0 = 0 ∧ g 1 = 1

theorem hidden_least (c : Code) : hidden.LeastCopy c () fun _ => hval c := by
  refine ⟨rfl, fun d hd i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  exact (show d 0 = hval c from hd).ge

theorem hval_le (c : Code) : hval c ≤ hval Code.zero ↔ Halts c := by
  rw [hval, hval, if_pos halts_zero]
  split <;> simp_all

theorem exists_not_halts : ∃ c, ¬ Halts c := by
  by_contra h
  push Not at h
  exact halts_not (computablePred_of (Computable.const true) fun c => iff_of_true rfl (h c))

theorem hidden_guard : ¬ hidden.Compare () ∧ ¬ hidden.Front () ∧ hidden.Occ () ∧ hidden.Least () ∧
    hidden.Agree () () ∧ hidden.Recover () () := by
  have l : hidden.Least () := fun c _ => ⟨_, hidden_least c⟩
  have o (c : Code) : hidden.Occurs c () := ⟨_, (hidden_least c).1⟩
  refine ⟨?_, ?_, computablePred_of (Computable.const true) fun c => iff_of_true rfl (o c), l,
    (Level.agree_self _).mpr l, fun g => ?_⟩
  · rintro ⟨t, ht, H⟩
    have k : Computable fun c : Code => t ((c, 0), (Code.zero, 0)) :=
      ht.comp ((Computable.id.pair (Computable.const 0)).pair (Computable.const _))
    refine halts_not (computablePred_of k fun c => ?_)
    obtain ⟨a, b, ha, hb, e⟩ := H c Code.zero (o _) (o _)
    obtain rfl := Level.least_unique ha (hidden_least c)
    obtain rfl := Level.least_unique hb (hidden_least _)
    exact (e 0 0).trans (hval_le c)
  · rintro ⟨N, _, ν, le, F, hle, hF, hν, H⟩
    have key (c : Code) : ∃ n, ν n = some (hval c) ∧ (F c).head? = some [n] := by
      obtain ⟨-, -, -, v, hv, -⟩ := (H c).2 _ (hidden_least c).1
      obtain ⟨u, r, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hv)
      obtain ⟨d, m, hd⟩ := (H c).1 u (e ▸ List.mem_cons_self)
      obtain rfl := (hidden_least c).minimal_iff.mp m
      have hd : u.map ν = [some (hval c)] := hd
      obtain ⟨n, rfl, hn⟩ := List.map_eq_singleton_iff.mp hd
      exact ⟨n, hn, by rw [e]; rfl⟩
    obtain ⟨n₀, h₀, -⟩ := key Code.zero
    let f (c : Code) : N := (((F c).head?.getD []).head?).getD n₀
    have hf : Computable f := by
      have p : Primrec fun l : List (List N) => ((l.head?.getD []).head?).getD n₀ :=
        Primrec.option_getD.comp (Primrec.list_head?.comp
          (Primrec.option_getD.comp Primrec.list_head? (Primrec.const []))) (Primrec.const n₀)
      exact p.to_comp.comp hF
    refine halts_not (computablePred_of (hle.comp (hf.pair (Computable.const n₀))) fun c => ?_)
    obtain ⟨n, hn, e⟩ := key c
    have : f c = n := by simp [f, e]
    rw [this]
    exact (hν n n₀ _ _ hn h₀).trans (hval_le c)
  · constructor
    · intro H
      obtain ⟨c, hc⟩ := exists_not_halts
      have a : g (hval Code.zero) = hval Code.zero := H _ _ (hidden_least _).1
      have b : g (hval c) = hval c := H _ _ (hidden_least c).1
      rw [hval, if_pos halts_zero] at a
      rw [hval, if_neg hc] at b
      exact ⟨a, b⟩
    · rintro ⟨h0, h1⟩ c d hd
      have hd : d 0 = hval c := hd
      change g (d 0) = hval c
      rw [hd, hval]
      split
      · exact h0
      · exact h1

/-! ### Part 4 -/

/-- Two patterns with one point each; the two worlds put them in opposite order. -/
abbrev swap : Level.{0, 0} where
  Pat := Bool
  size _ := 1
  size_comp := Computable.const 1
  World := Bool
  Pt _ := ℕ
  Copy p w d := d 0 = if p = w then 1 else 0
  Emb w w' g := if w = w' then g 0 = 0 ∧ g 1 = 1 else g 0 = 1 ∧ g 1 = 0

theorem swap_least (p w : Bool) : swap.LeastCopy p w fun _ => if p = w then 1 else 0 := by
  refine ⟨rfl, fun d hd i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  exact (show d 0 = if p = w then 1 else 0 from hd).ge

theorem swap_guard : ¬ swap.Agree true false ∧ (∀ w, swap.Occ w) ∧ (∀ w, swap.Least w) ∧ (∀ w, swap.Compare w) ∧
    ∀ w w', swap.Recover w w' := by
  have o (p w : Bool) : swap.Occurs p w := ⟨_, (swap_least p w).1⟩
  refine ⟨fun h => ?_, fun w => computablePred_of (Computable.const true) fun p => iff_of_true rfl (o p w),
    fun w p _ => ⟨_, swap_least p w⟩, fun w => ?_, fun w w' g => ?_⟩
  · obtain ⟨c, d, c', d', hc, hd, hc', hd', e⟩ := h true false (o _ _) (o _ _) (o _ _) (o _ _)
    obtain rfl := Level.least_unique hc (swap_least _ _)
    obtain rfl := Level.least_unique hd (swap_least _ _)
    obtain rfl := Level.least_unique hc' (swap_least _ _)
    obtain rfl := Level.least_unique hd' (swap_least _ _)
    exact absurd (e 0 0) (by change ¬ ((1:ℕ) ≤ 0 ↔ (0:ℕ) ≤ 1); decide)
  · refine ⟨fun n => decide ((if n.1.1 = w then 1 else 0) ≤ (if n.2.1 = w then 1 else 0)), ?_, fun p q _ _ =>
      ⟨_, _, swap_least p w, swap_least q w, fun _ _ => decide_eq_true_iff⟩⟩
    have a : Primrec fun p : Bool => if p = w then 1 else 0 := Primrec.dom_finite _
    exact (Primrec.nat_le.comp (a.comp (Primrec.fst.comp Primrec.fst)) (a.comp (Primrec.fst.comp Primrec.snd))).decide.to_comp
  · have e : swap.Carries w w' g ↔ ∀ p : Bool, g (if p = w then 1 else 0) = if p = w' then 1 else 0 := by
      constructor
      · exact fun H p => H p _ (swap_least p w).1
      · intro H p d hd
        have hd : d 0 = if p = w then 1 else 0 := hd
        change g (d 0) = _
        rw [hd]; exact H p
    rw [e]
    change _ ↔ if w = w' then g 0 = 0 ∧ g 1 = 1 else g 0 = 1 ∧ g 1 = 0
    cases w <;> cases w' <;> simp [and_comm]

/-! ### Part 5 -/

/-- The patterns record only the order of n points; the embeddings are the shifts by a constant. -/
abbrev bare : Level.{0, 0} where
  Pat := ℕ
  size n := n
  size_comp := Computable.id
  World := Unit
  Pt _ := ℕ
  Copy _ _ c := StrictMono c
  Emb _ _ g := ∃ k, ∀ n, g n = n + k

theorem bare_least (n : ℕ) : bare.LeastCopy n () fun i : Fin n => i.val := by
  refine ⟨Fin.val_strictMono, fun d hd => ?_⟩
  have hd : StrictMono (d : Fin n → ℕ) := hd
  rintro ⟨i, hi⟩
  change i ≤ d ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact (ih (by omega)).trans_lt (hd (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))

theorem bare_guard : ¬ bare.Recover () () ∧ bare.Occ () ∧ bare.Least () ∧ bare.Compare () ∧ bare.Agree () () := by
  have l : bare.Least () := fun n _ => ⟨_, bare_least n⟩
  refine ⟨fun h => ?_, computablePred_of (Computable.const true) fun n => iff_of_true rfl ⟨_, (bare_least n).1⟩, l,
    ⟨fun n => decide (n.1.2 ≤ n.2.2), ?_, fun p q _ _ => ⟨_, _, bare_least p, bare_least q, fun _ _ => decide_eq_true_iff⟩⟩,
    (Level.agree_self _).mpr l⟩
  · obtain ⟨k, hk⟩ := (h fun n => 2 * n).mp fun n c hc i j l =>
      Nat.mul_lt_mul_of_pos_left ((show StrictMono (c : Fin n → ℕ) from hc) l) (by decide)
    have h0 : 2 * 0 = 0 + k := hk 0
    have h1 : 2 * 1 = 1 + k := hk 1
    omega
  · exact (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).decide.to_comp

/-! ### The second score -/

/-- One pattern with two points; the copies are the pairs (x, -x) of integers. -/
abbrev spread : Level.{0, 0} where
  Pat := Unit
  size _ := 2
  size_comp := Computable.const 2
  World := Unit
  Pt _ := ℤ
  Copy _ _ c := c 0 + c 1 = (0 : ℤ)
  Emb _ _ _ := True

theorem spread_guard : ¬ spread.Front () ∧ spread.Occ () := by
  refine ⟨?_, computablePred_of (Computable.const true) fun _ => iff_of_true rfl ⟨fun _ => (0 : ℤ), by
    change (0 : ℤ) + 0 = 0; rfl⟩⟩
  rintro ⟨N, _, ν, le, F, -, -, -, H⟩
  let c (x : ℤ) : Fin 2 → ℤ := ![x, -x]
  have hc (x : ℤ) : spread.Copy () () (c x) := by change x + -x = 0; omega
  have m (x : ℤ) : Minimal (spread.Copy () ()) (c x) := by
    refine ⟨hc x, fun d hd l => ?_⟩
    have hd : (d 0 : ℤ) + d 1 = 0 := hd
    have l0 : (d 0 : ℤ) ≤ x := l 0
    have l1 : (d 1 : ℤ) ≤ -x := l 1
    have k0 : x ≤ d 0 := by linarith
    have k1 : -x ≤ d 1 := by linarith
    intro i
    fin_cases i
    · exact k0
    · exact k1
  have ex (x : ℤ) : ∃ v ∈ F (), v.map ν = [some x, some (-x)] := by
    obtain ⟨d, l, k, v, hv, e⟩ := (H ()).2 _ (hc x)
    obtain rfl := le_antisymm l ((m x).le_of_le k.prop l)
    exact ⟨v, hv, e⟩
  choose f hf e using ex
  have inj : Function.Injective f := fun x y h => by
    have := (e x).symm.trans ((congrArg (List.map ν) h).trans (e y))
    exact Option.some.inj (List.cons.inj this).1
  exact Set.infinite_of_injective_forall_mem (s := {v | v ∈ F ()}) inj hf (List.finite_toSet _)

/-! ### Embedding two worlds in one, and a calculus that passes for no good reason -/

/-- One pattern with one point, which occurs in every world; the worlds are the elements of W. -/
abbrev points (W : Type) : Level.{0, 0} where
  Pat := Unit
  size _ := 1
  size_comp := Computable.const 1
  World := W
  Pt _ := Unit
  Copy _ _ _ := True
  Emb _ _ _ := True

theorem points_passes (W : Type) : (points W).Passes := by
  refine Level.passes_of (fun w => computablePred_of (Computable.const true) fun _ => iff_of_true rfl ⟨fun _ => (), trivial⟩)
    ⟨fun _ => true, Computable.const true, fun w p q _ _ => ⟨fun _ => (), fun _ => (), ⟨trivial, fun _ _ _ => le_rfl⟩,
      ⟨trivial, fun _ _ _ => le_rfl⟩, fun _ _ => iff_of_true rfl le_rfl⟩⟩
    fun w w' g => ⟨fun _ => trivial, fun _ _ _ _ => trivial⟩

/-- **A calculus with one point passes the test.** -/
theorem point_passes : (points Unit).Passes := points_passes Unit

/-- Two worlds; the pattern `some b` occurs only in the world b, and there is no map that carries copies from one world to
the other. -/
abbrev apart : Level.{0, 0} where
  Pat := Bool
  size _ := 1
  size_comp := Computable.const 1
  World := Bool
  Pt _ := Unit
  Copy p w _ := p = w
  Emb w w' _ := w = w'

theorem apart_guard : ¬ apart.Common ∧ apart.Passes := by
  constructor
  · intro h
    obtain ⟨v, g, g', a, b⟩ := h true false
    exact absurd ((show true = v from a).trans (show false = v from b).symm) (by decide)
  · refine Level.passes_of (fun w => ?_) ⟨fun _ => true, Computable.const true, fun w p q hp hq => ?_⟩ fun w w' g => ?_
    · have : Computable fun p : Bool => decide (p = w) := (Primrec.dom_finite _).to_comp
      exact computablePred_of this fun p => decide_eq_true_iff.trans
        ⟨fun h => ⟨fun _ => (), h⟩, fun ⟨_, h⟩ => h⟩
    · obtain ⟨c, hc⟩ := hp
      obtain ⟨d, hd⟩ := hq
      exact ⟨c, d, ⟨hc, fun _ _ _ => le_rfl⟩, ⟨hd, fun _ _ _ => le_rfl⟩, fun _ _ => iff_of_true rfl le_rfl⟩
    · exact ⟨fun H => H w (fun _ => ()) rfl, fun e p c hc => (show p = w from hc).trans e⟩

end LogicUnity.CrossRepo.MainBench
