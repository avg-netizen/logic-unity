import Mathlib.Computability.Halting
import Mathlib.Order.WellFounded
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic

/-!
# Foothills B: which systems have a computable certificate of termination

A system is a function `s`: from a state `x ≠ 0` one may go to `s x n` for any `n`; `0` is the end. A certificate is a
relation `r` with a good pair in each sequence, such that `r x y` never holds when a run goes from `x` to `y`.
* `no_enumerable_cert`: a computable system, runs of length at most two, without an enumerable certificate.
* `wqo_not_linear`: the same kind of system with a computable well-quasi-order as certificate, but no computable linear one.
* `monotone_wqo_not_linear`: the same with steps that are monotone for the well-quasi-order.
* `computable_wellorder` (known, Kierstead and Rosenstein), `linear_of_decidable_reach`: if reachability is decidable, there
  is a computable well-order.
General statements about arbitrary systems; nothing here is about tapes.
-/

namespace LogicUnity.CrossRepo.RoadFootCertificates
open Nat.Partrec

/-- One step of the system `s`: from `x ≠ 0` to `s x n`, for some `n`. The state `0` is the end. -/
def Step (s : ℕ → ℕ → ℕ) (y x : ℕ) : Prop := x ≠ 0 ∧ ∃ n, s x n = y
/-- `y` is reached from `x` in one or more steps. -/
def Reach (s : ℕ → ℕ → ℕ) : ℕ → ℕ → Prop := Relation.TransGen (Step s)
/-- Each sequence has a good pair. -/
def Good (r : ℕ → ℕ → Prop) : Prop := ∀ f : ℕ → ℕ, ∃ i j, i < j ∧ r (f i) (f j)
/-- No run goes from `x` to a `y` with `x ≤ y`. -/
def Cert (s : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Prop) : Prop := ∀ x y, Reach s y x → ¬ r x y
/-- All runs end after at most two steps. -/
def Two (s : ℕ → ℕ → ℕ) : Prop := ∀ n, s 0 n = 0 ∧ ∀ x m, s (s x n) m = 0

/-- With a certificate all runs end. -/
theorem wf_of_cert {s r} (h : Cert s r) (g : Good r) : WellFounded (Step s) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨i, j, hij, hr⟩ := g f
  refine h _ _ ?_ hr
  clear hr
  induction j, hij using Nat.le_induction with
  | base => exact .single (hf i)
  | succ j _ ih => exact .head (hf j) ih

/-- For a system whose runs end, "`y` is not reached from `x`" has a good pair in each sequence. It is a certificate
in all but transitivity. -/
theorem good_not_reach {s} (h : WellFounded (Step s)) : Good fun x y => ¬ Reach s y x := by
  intro f
  by_contra c
  push Not at c
  have := h.transGen
  rw [wellFounded_iff_isEmpty_descending_chain] at this
  exact this.false ⟨f, fun n => c n (n + 1) (Nat.lt_succ_self n)⟩

/-! ### No certificate that can be enumerated -/
def st (e i : ℕ) : ℕ := Nat.pair e i + 1
/-- `u` codes `((i, j), k)` with `i < j`, and program `e` stops on `(st e i, st e j)` within `k`. -/
def hit (e u : ℕ) : Bool :=
  decide (u.unpair.1.unpair.1 < u.unpair.1.unpair.2) &&
    (Code.evaln u.unpair.2 (Denumerable.ofNat Code e)
      (Nat.pair (st e u.unpair.1.unpair.1) (st e u.unpair.1.unpair.2))).isSome
def fir (e t : ℕ) : Bool := decide ((List.range (t + 1)).findIdx (hit e) = t)
def sA (x t : ℕ) : ℕ :=
  if x ≠ 0 ∧ fir (x - 1).unpair.1 t = true ∧ t.unpair.1.unpair.1 = (x - 1).unpair.2
  then st (x - 1).unpair.1 t.unpair.1.unpair.2 else 0

theorem fir_iff (e t : ℕ) : fir e t = true ↔ hit e t = true ∧ ∀ u < t, hit e u = false := by
  simp only [fir, decide_eq_true_eq]
  rw [List.findIdx_eq (by simp)]
  simp

theorem st_prim : Primrec₂ st := Primrec.succ.comp (Primrec₂.natPair.comp .fst .snd)

theorem hit_prim : Primrec₂ hit := by
  have a : Primrec fun p : ℕ × ℕ => p.2.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp .snd)))
  have b : Primrec fun p : ℕ × ℕ => p.2.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp .snd)))
  have k : Primrec fun p : ℕ × ℕ => p.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp .snd)
  refine Primrec.and.comp (Primrec.nat_lt.comp a b).decide (Primrec.option_isSome.comp ?_)
  exact Code.primrec_evaln.comp (((k.pair ((Primrec.ofNat Code).comp .fst))).pair
    (Primrec₂.natPair.comp (st_prim.comp .fst a) (st_prim.comp .fst b)))

theorem fir_prim : Primrec₂ fir := by
  have h : Primrec fun p : ℕ × ℕ => (List.range (p.2 + 1)).findIdx (hit p.1) :=
    Primrec.list_findIdx (Primrec.list_range.comp (Primrec.succ.comp .snd))
      (hit_prim.comp (Primrec.fst.comp .fst) .snd)
  exact (Primrec.eq.comp h .snd).decide

theorem sA_prim : Primrec₂ sA := by
  have e : Primrec fun p : ℕ × ℕ => (p.1 - 1).unpair.1 := Primrec.fst.comp (Primrec.unpair.comp (Primrec.pred.comp .fst))
  have i : Primrec fun p : ℕ × ℕ => (p.1 - 1).unpair.2 := Primrec.snd.comp (Primrec.unpair.comp (Primrec.pred.comp .fst))
  have a : Primrec fun p : ℕ × ℕ => p.2.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp .snd)))
  have b : Primrec fun p : ℕ × ℕ => p.2.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp .snd)))
  refine Primrec.ite ?_ (st_prim.comp e b) (Primrec.const 0)
  refine PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp .fst (Primrec.const 0))) (PrimrecPred.and ?_ (Primrec.eq.comp a i))
  exact Primrec.eq.comp (fir_prim.comp e .snd) (Primrec.const true)

theorem sA_st (e i t : ℕ) : sA (st e i) t =
    if fir e t = true ∧ t.unpair.1.unpair.1 = i then st e t.unpair.1.unpair.2 else 0 := by
  simp [sA, st]

theorem sA_two : Two sA := by
  refine fun n => ⟨by simp [sA], fun x m => ?_⟩
  by_cases h : x ≠ 0 ∧ fir (x - 1).unpair.1 n = true ∧ n.unpair.1.unpair.1 = (x - 1).unpair.2
  · rw [show sA x n = _ from if_pos h, sA_st, if_neg]
    rintro ⟨h1, h2⟩
    obtain ⟨-, hf, -⟩ := h
    have hn := (fir_iff _ _).1 hf
    have hm := (fir_iff _ _).1 h1
    have : n = m := by
      rcases lt_trichotomy n m with q | q | q
      · exact absurd hn.1 (by simp [hm.2 _ q])
      · exact q
      · exact absurd hm.1 (by simp [hn.2 _ q])
    subst this
    have := hn.1
    simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  · rw [show sA x n = 0 from if_neg h]; simp [sA]

/-- **There is a computable system, all runs of length at most two, for which no enumerable relation with a good pair in
each sequence is a certificate.** So no computable well-quasi-order is one. -/
theorem no_enumerable_cert : ∃ s : ℕ → ℕ → ℕ, Primrec₂ s ∧ Two s ∧
    ∀ r : ℕ → ℕ → Prop, REPred (fun p : ℕ × ℕ => r p.1 p.2) → Good r → ¬ Cert s r := by
  refine ⟨sA, sA_prim, sA_two, fun r hr hg hc => ?_⟩
  obtain ⟨c, hcode⟩ := Code.exists_code.1 hr
  set e := Encodable.encode c with he
  have hof : Denumerable.ofNat Code e = c := Denumerable.ofNat_encode c
  have dom : ∀ x y, (∃ k, (Code.evaln k c (Nat.pair x y)).isSome) ↔ r x y := by
    intro x y
    have h1 : (Code.eval c (Nat.pair x y)).Dom ↔ r x y := by
      rw [hcode]
      simp [Part.assert]
    rw [← h1, Part.dom_iff_mem]
    simp only [Option.isSome_iff_exists]
    constructor
    · rintro ⟨k, v, hv⟩; exact ⟨v, Code.evaln_sound hv⟩
    · rintro ⟨v, hv⟩; obtain ⟨k, hk⟩ := Code.evaln_complete.1 hv; exact ⟨k, v, hk⟩
  have hex : ∃ u, hit e u = true := by
    obtain ⟨i, j, hij, h⟩ := hg (st e)
    obtain ⟨k, hk⟩ := (dom _ _).2 h
    exact ⟨Nat.pair (Nat.pair i j) k, by simp [hit, hij, hof, hk]⟩
  classical
  let u := Nat.find hex
  have hu : hit e u = true := Nat.find_spec hex
  have hf : fir e u = true := (fir_iff _ _).2 ⟨hu, fun v hv => by simpa using Nat.find_min hex hv⟩
  have hs : sA (st e u.unpair.1.unpair.1) u = st e u.unpair.1.unpair.2 := by rw [sA_st, if_pos ⟨hf, rfl⟩]
  refine hc _ _ (.single ⟨by simp [st], u, hs⟩) ((dom _ _).1 ⟨u.unpair.2, ?_⟩)
  simp only [hit, Bool.and_eq_true, hof] at hu
  exact hu.2

/-! ### A computable well-quasi-order, but no computable linear order -/
def ans (x t : ℕ) : Option ℕ :=
  Code.evaln t (Denumerable.ofNat Code ((x - 1) / 2)) (Nat.pair (2 * ((x - 1) / 2) + 1) (2 * ((x - 1) / 2) + 2))
def sB (x t : ℕ) : ℕ :=
  if x % 2 = 1 ∧ ans x t = some 1 then x + 1 else if (x ≠ 0 ∧ x % 2 = 0) ∧ ans x t = some 0 then x - 1 else 0
def rB (x y : ℕ) : Prop := x % 2 = y % 2 ∧ x ≤ y ∧ (y = 0 ∨ x ≠ 0)

theorem sB_prim : Primrec₂ sB := by
  have q : Primrec fun p : ℕ × ℕ => (p.1 - 1) / 2 := Primrec.nat_div.comp (Primrec.pred.comp .fst) (.const 2)
  have d : Primrec fun p : ℕ × ℕ => 2 * ((p.1 - 1) / 2) := Primrec.nat_mul.comp (.const 2) q
  have a : Primrec fun p : ℕ × ℕ => ans p.1 p.2 :=
    Code.primrec_evaln.comp (((Primrec.snd.pair ((Primrec.ofNat Code).comp q))).pair
      (Primrec₂.natPair.comp (Primrec.nat_add.comp d (.const 1)) (Primrec.nat_add.comp d (.const 2))))
  have m : Primrec fun p : ℕ × ℕ => p.1 % 2 := Primrec.nat_mod.comp .fst (.const 2)
  refine Primrec.ite ((Primrec.eq.comp m (.const 1)).and (Primrec.eq.comp a (.const (some 1)))) (Primrec.succ.comp .fst) ?_
  exact Primrec.ite (((Primrec.eq.comp .fst (.const 0)).not.and (Primrec.eq.comp m (.const 0))).and
    (Primrec.eq.comp a (.const (some 0)))) (Primrec.pred.comp .fst) (.const 0)

theorem ans_uniq {x y t u v w} (h : (x - 1) / 2 = (y - 1) / 2) (h1 : ans x t = some v) (h2 : ans y u = some w) : v = w := by
  unfold ans at h1 h2
  rw [h] at h1
  exact Part.mem_unique (Code.evaln_sound h1) (Code.evaln_sound h2)

theorem sB_cases (x t : ℕ) : sB x t = 0 ∨ (x % 2 = 1 ∧ ans x t = some 1 ∧ sB x t = x + 1) ∨
    ((x ≠ 0 ∧ x % 2 = 0) ∧ ans x t = some 0 ∧ sB x t = x - 1) := by
  unfold sB; split_ifs with h1 h2 <;> tauto

theorem sB_two : Two sB := by
  refine fun n => ⟨by simp [sB], fun x m => ?_⟩
  rcases sB_cases x n with h | ⟨a, b, h⟩ | ⟨a, b, h⟩
  · rw [h]; simp [sB]
  · rcases sB_cases (sB x n) m with q | ⟨a', b', q⟩ | ⟨a', b', q⟩
    · exact q
    · omega
    · exact absurd (ans_uniq (by omega) b b') (by simp)
  · rcases sB_cases (sB x n) m with q | ⟨a', b', q⟩ | ⟨a', b', q⟩
    · exact q
    · exact absurd (ans_uniq (by omega) b b') (by simp)
    · omega

theorem rB_good : Good rB := by
  intro f
  rcases exists_increasing_or_nonincreasing_subseq (· ≤ ·) f with ⟨g, h | h⟩
  · have a := h 0 1 (by omega)
    have b := h 1 2 (by omega)
    have c := h 2 3 (by omega)
    have g1 := g.strictMono (show 0 < 1 by omega)
    have g2 := g.strictMono (show 1 < 2 by omega)
    have g3 := g.strictMono (show 2 < 3 by omega)
    by_contra k
    push Not at k
    have k1 := k _ _ g1
    have k2 := k _ _ g2
    have k3 := k _ _ g3
    have k4 := k _ _ (g1.trans g2)
    have k5 := k _ _ (g2.trans g3)
    have k6 := k _ _ (g1.trans (g2.trans g3))
    simp only [rB] at k1 k2 k3 k4 k5 k6
    omega
  · exfalso
    have : WellFounded ((· < ·) : ℕ → ℕ → Prop) := wellFounded_lt
    rw [wellFounded_iff_isEmpty_descending_chain] at this
    exact this.false ⟨f ∘ g, fun n => by simpa using h n (n + 1) (by omega)⟩

theorem reach_two {s} (h : Two s) {x y} (r : Reach s y x) : x ≠ 0 ∧ (y = 0 ∨ ∃ n, s x n = y) := by
  induction r using Relation.TransGen.head_induction_on with
  | single a => exact ⟨a.1, .inr a.2⟩
  | @head a b hs _ ih =>
    refine ⟨ih.1, ?_⟩
    obtain ⟨h0, n, rfl⟩ := hs
    rcases ih.2 with rfl | ⟨m, rfl⟩
    · exact absurd rfl h0
    · exact .inl ((h m).2 x n)

/-- No computable total relation is a certificate for `sB`. -/
theorem sB_no (l : ℕ → ℕ → Bool) (hl : Computable₂ l) (tot : ∀ x y, l x y = true ∨ l y x = true) :
    ¬ Cert sB fun x y => l x y = true := by
  intro hc
  obtain ⟨c, hcode⟩ := Code.exists_code.1 hl
  set e := Encodable.encode c with he
  have hof : Denumerable.ofNat Code e = c := Denumerable.ofNat_encode c
  have ev : ∀ x y, Encodable.encode (l x y) ∈ Code.eval c (Nat.pair x y) := by
    intro x y; rw [hcode]; simp
  obtain ⟨k, hk⟩ := Code.evaln_complete.1 (ev (2 * e + 1) (2 * e + 2))
  have a1 : ans (2 * e + 1) k = some (Encodable.encode (l (2 * e + 1) (2 * e + 2))) := by
    have : (2 * e + 1 - 1) / 2 = e := by omega
    simp only [ans, this, hof]; exact hk
  have a2 : ans (2 * e + 2) k = some (Encodable.encode (l (2 * e + 1) (2 * e + 2))) := by
    have : (2 * e + 2 - 1) / 2 = e := by omega
    simp only [ans, this, hof]; exact hk
  cases hv : l (2 * e + 1) (2 * e + 2)
  · rw [hv] at a2
    refine hc (2 * e + 2) (2 * e + 1) (.single ⟨by omega, k, ?_⟩) ((tot _ _).resolve_left (by simp [hv]))
    unfold sB
    rw [if_neg (by omega), if_pos ⟨⟨by omega, by omega⟩, by simpa using a2⟩]; omega
  · rw [hv] at a1
    refine hc (2 * e + 1) (2 * e + 2) (.single ⟨by omega, k, ?_⟩) hv
    unfold sB
    rw [if_pos ⟨by omega, by simpa using a1⟩]

/-- **There is a computable system, all runs of length at most two, with a computable well-quasi-order as certificate, but
no computable total relation, so no computable linear order, is a certificate.** -/
theorem wqo_not_linear : ∃ s : ℕ → ℕ → ℕ, Primrec₂ s ∧ Two s ∧
    (∃ r : ℕ → ℕ → Prop, PrimrecRel r ∧ (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ Good r ∧ Cert s r) ∧
    ∀ l : ℕ → ℕ → Bool, Computable₂ l → (∀ x y, l x y = true ∨ l y x = true) → ¬ Cert s fun x y => l x y = true := by
  refine ⟨sB, sB_prim, sB_two, ⟨rB, ?_, ?_, ?_, rB_good, ?_⟩, ?_⟩
  · refine PrimrecPred.and (Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const 2)) (Primrec.nat_mod.comp .snd (.const 2))) ?_
    exact PrimrecPred.and (Primrec.nat_le.comp .fst .snd)
      (PrimrecPred.or (Primrec.eq.comp .snd (.const 0)) (Primrec.eq.comp .fst (.const 0)).not)
  · intro x; unfold rB; omega
  · intro x y z; simp only [rB]; omega
  · intro x y h
    obtain ⟨h0, h | ⟨n, h⟩⟩ := reach_two sB_two h
    · simp only [rB]; omega
    · rcases sB_cases x n with q | ⟨_, _, q⟩ | ⟨_, _, q⟩ <;> simp only [rB] <;> omega
  · exact fun l hl tot => sB_no l hl tot

/-! ### The same with monotone steps -/
/-- As `sB`, and each state also goes to every state of a lower level; the level of `x` is `(x + 1) / 2`. -/
def sC (x t : ℕ) : ℕ :=
  if t % 2 = 0 then (if (t / 2 + 1) / 2 < (x + 1) / 2 then t / 2 else 0) else sB x (t / 2)
def rC (x y : ℕ) : Prop := x = y ∨ (x + 1) / 2 < (y + 1) / 2

theorem sC_prim : Primrec₂ sC := by
  have h : Primrec fun p : ℕ × ℕ => p.2 / 2 := Primrec.nat_div.comp .snd (.const 2)
  have m : Primrec fun p : ℕ × ℕ => p.2 % 2 := Primrec.nat_mod.comp .snd (.const 2)
  exact Primrec.ite (Primrec.eq.comp m (.const 0))
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_div.comp (Primrec.succ.comp h) (.const 2))
      (Primrec.nat_div.comp (Primrec.succ.comp .fst) (.const 2))) h (.const 0)) (sB_prim.comp .fst h)

theorem stepC {x y : ℕ} (h : Step sC y x) :
    (y + 1) / 2 < (x + 1) / 2 ∨ ((y + 1) / 2 = (x + 1) / 2 ∧ ∃ n, sB x n = y) := by
  obtain ⟨h0, n, rfl⟩ := h
  by_cases c : n % 2 = 0
  · left; simp only [sC, c, if_true]; split_ifs <;> omega
  · have e : sC x n = sB x (n / 2) := by simp [sC, c]
    rw [e]
    rcases sB_cases x (n / 2) with q | ⟨_, _, q⟩ | ⟨_, _, q⟩
    · left; omega
    · right; exact ⟨by omega, _, rfl⟩
    · right; exact ⟨by omega, _, rfl⟩

theorem reachC {x y : ℕ} (h : Reach sC y x) : ¬ rC x y := by
  have : (y + 1) / 2 < (x + 1) / 2 ∨ ((y + 1) / 2 = (x + 1) / 2 ∧ y ≠ x ∧ ∃ n, sB x n = y) := by
    induction h using Relation.TransGen.head_induction_on with
    | single a =>
      rcases stepC a with q | ⟨q, n, rfl⟩
      · exact .inl q
      · refine .inr ⟨q, ?_, n, rfl⟩
        have := a.1
        rcases sB_cases x n with q | ⟨_, _, q⟩ | ⟨_, _, q⟩ <;> omega
    | @head a b hs _ ih =>
      rcases stepC hs with q | ⟨q, n, hn⟩
      · left; omega
      · rcases ih with k | ⟨k, k1, m, hm⟩
        · left; omega
        · have := hs.1
          have z : sB b n = 0 := hm ▸ (sB_two m).2 x n
          omega
  unfold rC; omega

theorem rC_good : Good rC := by
  intro f
  by_contra k
  push Not at k
  simp only [rC, not_or, not_lt] at k
  have d : ∀ n, (f (2 * n) + 1) / 2 + n ≤ (f 0 + 1) / 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have a := k (2 * n) (2 * n + 1) (by omega)
      have b := k (2 * n + 1) (2 * n + 2) (by omega)
      have c := k (2 * n) (2 * n + 2) (by omega)
      rw [show 2 * (n + 1) = 2 * n + 2 by ring]; omega
  have := d ((f 0 + 1) / 2 + 1); omega

/-- **Monotone steps do not help.** There is a computable system whose runs end, with a computable well-quasi-order `r` such
that `r x y` implies that each step from `x` is also a step from `y`; `r` is a certificate, but no computable linear order is. -/
theorem monotone_wqo_not_linear : ∃ s : ℕ → ℕ → ℕ, Primrec₂ s ∧ WellFounded (Step s) ∧
    (∃ r : ℕ → ℕ → Prop, PrimrecRel r ∧ (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ Good r ∧ Cert s r ∧
      ∀ x y x', r x y → Step s x' x → Step s x' y) ∧
    ∀ l : ℕ → ℕ → Bool, Computable₂ l → (∀ x y, l x y = true ∨ l y x = true) → ¬ Cert s fun x y => l x y = true := by
  have hc : Cert sC rC := fun _ _ => reachC
  refine ⟨sC, sC_prim, wf_of_cert hc rC_good, ⟨rC, ?_, fun _ => .inl rfl, ?_, rC_good, hc, ?_⟩, ?_⟩
  · have lv : ∀ {f : ℕ × ℕ → ℕ}, Primrec f → Primrec fun p => (f p + 1) / 2 :=
      fun h => Primrec.nat_div.comp (Primrec.succ.comp h) (.const 2)
    exact PrimrecPred.or (Primrec.eq.comp .fst .snd) (Primrec.nat_lt.comp (lv .fst) (lv .snd))
  · intro x y z; unfold rC; omega
  · rintro x y x' (rfl | h) hs
    · exact hs
    · have := stepC hs
      refine ⟨by omega, 2 * x', ?_⟩
      have a : 2 * x' % 2 = 0 := by omega
      have b : 2 * x' / 2 = x' := by omega
      simp only [sC, a, b, if_true]; rw [if_pos (by omega)]
  · intro l hl tot h
    refine sB_no l hl tot fun x y r => h x y ?_
    refine Relation.TransGen.mono (fun a b hs => ?_) r
    obtain ⟨h0, n, hn⟩ := hs
    refine ⟨h0, 2 * n + 1, ?_⟩
    have a : (2 * n + 1) % 2 ≠ 0 := by omega
    have b : (2 * n + 1) / 2 = n := by omega
    simp only [sC, a, b, if_false]; exact hn

/-! ### Reachability decidable: a computable well-order -/
section
variable (lt : ℕ → ℕ → Bool)

/-- Insert `n` just below the lowest entry that is above it, or on top. -/
def ins (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | a :: t => if lt n a then n :: a :: t else a :: ins n t
def bld : ℕ → List ℕ
  | 0 => []
  | n + 1 => ins lt n (bld n)
def bf : List ℕ → ℕ → ℕ → Prop
  | [], _, _ => False
  | a :: t, x, y => (x = a ∧ y ∈ t) ∨ bf t x y

variable {lt}
theorem mem_ins {n x l} : x ∈ ins lt n l ↔ x = n ∨ x ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons a t ih => unfold ins; split_ifs <;> simp [ih]; tauto
theorem mem_bld {n x} : x ∈ bld lt n ↔ x < n := by
  induction n with
  | zero => simp [bld]
  | succ n ih => simp [bld, mem_ins, ih]; omega
theorem bf_mem {l x y} (h : bf l x y) : x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => exact h.elim
  | cons a t ih => rcases h with ⟨rfl, h⟩ | h <;> simp_all
theorem nd_ins {n l} (h : l.Nodup) (hn : n ∉ l) : (ins lt n l).Nodup := by
  induction l with
  | nil => simp [ins]
  | cons a t ih =>
    unfold ins
    simp only [List.nodup_cons, List.mem_cons, not_or] at h hn
    split_ifs
    · simp [h, hn]
    · simp only [List.nodup_cons, mem_ins, not_or]; exact ⟨⟨fun q => hn.1 q.symm, h.1⟩, ih h.2 hn.2⟩
theorem nd_bld (n) : (bld lt n).Nodup := by
  induction n with
  | zero => simp [bld]
  | succ n ih => exact nd_ins ih (by simp [mem_bld])
theorem bf_idx {l x y} (h : l.Nodup) (hx : x ∈ l) (hy : y ∈ l) : bf l x y ↔ l.idxOf x < l.idxOf y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.nodup_cons, List.mem_cons] at h hx hy
    by_cases xa : x = a
    · subst xa
      by_cases ya : y = x
      · subst ya; simp only [bf, h.1, and_false, false_or, lt_irrefl, iff_false]; exact fun q => h.1 (bf_mem q).1
      · have := hy.resolve_left ya
        simp [bf, this, Ne.symm ya]
    · by_cases ya : y = a
      · subst ya
        simp only [bf, xa, false_and, false_or, List.idxOf_cons_self, not_lt_zero, iff_false]
        exact fun q => h.1 (bf_mem q).2
      · simp [bf, xa, Ne.symm ya, Ne.symm xa, ih h.2 (hx.resolve_left xa) (hy.resolve_left ya)]
/-- Old entries keep their places. -/
theorem bf_old {n l x y} (hx : x ≠ n) (hy : y ≠ n) : bf (ins lt n l) x y ↔ bf l x y := by
  induction l with
  | nil => simp [ins, bf]
  | cons a t ih =>
    unfold ins; split_ifs
    · simp [bf, hx]
    · simp [bf, ih, mem_ins, hy]
/-- The place of the new entry: just below an entry `u` with `lt n u`. -/
theorem bf_new {n l} (h : l.Nodup) (hn : n ∉ l) (hu : ∃ a ∈ l, lt n a = true) : ∃ u ∈ l, lt n u = true ∧
    (∀ x ∈ l, bf (ins lt n l) x n ↔ bf l x u) ∧ (∀ a ∈ l, lt n a = true → a = u ∨ bf l u a) := by
  induction l with
  | nil => simp at hu
  | cons a t ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at h hn
    by_cases c : lt n a = true
    · refine ⟨a, by simp, c, fun x hx => ?_, fun b hb _ => ?_⟩
      · have hxn : x ≠ n := by rintro rfl; simp at hx; tauto
        simp only [ins, c, if_true, bf, hxn, false_and, false_or, h.1, and_false]
        constructor
        · rintro (⟨-, q⟩ | q)
          · exact absurd q hn.2
          · exact absurd (bf_mem q).2 hn.2
        · intro q; exact absurd (bf_mem q).2 h.1
      · simp only [List.mem_cons] at hb; rcases hb with rfl | hb
        · exact .inl rfl
        · exact .inr (.inl ⟨rfl, hb⟩)
    · obtain ⟨u, ut, l1, k, m⟩ := ih h.2 hn.2 (by
        obtain ⟨b, hb, q⟩ := hu; simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact absurd q c
        · exact ⟨b, hb, q⟩)
      refine ⟨u, by simp [ut], l1, fun x hx => ?_, fun b hb q => ?_⟩
      · simp only [ins, c, bf, ut, and_true]
        simp only [List.mem_cons] at hx
        by_cases xa : x = a
        · simp [xa, bf, mem_ins]
        · simp [xa, bf, k x (hx.resolve_left xa)]
      · simp only [List.mem_cons] at hb; rcases hb with rfl | hb
        · exact absurd q c
        · exact (m b hb q).imp id .inr

/-- The order: `x` stands before `y` in the list of the first `x + y + 1` numbers. -/
def Lo (lt : ℕ → ℕ → Bool) (x y : ℕ) : Bool :=
  decide ((bld lt (x + y + 1)).idxOf x < (bld lt (x + y + 1)).idxOf y)

theorem bf_stable {x y n m} (hx : x < n) (hy : y < n) (h : n ≤ m) : bf (bld lt m) x y ↔ bf (bld lt n) x y := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [← ih]; exact bf_old (by omega) (by omega)
theorem Lo_iff {x y n} (hx : x < n) (hy : y < n) : Lo lt x y = true ↔ bf (bld lt n) x y := by
  have : bf (bld lt (x + y + 1)) x y ↔ bf (bld lt n) x y := by
    rw [← bf_stable (m := max n (x + y + 1)) (by omega) (by omega) (le_max_right _ _),
      bf_stable (n := n) hx hy (le_max_left _ _)]
  rw [← this, bf_idx (nd_bld _) (mem_bld.2 (by omega)) (mem_bld.2 (by omega))]
  simp [Lo]
theorem Lo_idx {x y n} (hx : x < n) (hy : y < n) :
    Lo lt x y = true ↔ (bld lt n).idxOf x < (bld lt n).idxOf y := by
  rw [Lo_iff hx hy, bf_idx (nd_bld _) (mem_bld.2 hx) (mem_bld.2 hy)]
theorem Lo_irr (x) : ¬ Lo lt x x = true := by simp [Lo]
theorem Lo_trans {x y z} (h : Lo lt x y = true) (k : Lo lt y z = true) : Lo lt x z = true := by
  have hx : x < x + y + z + 1 := by omega
  have hy : y < x + y + z + 1 := by omega
  have hz : z < x + y + z + 1 := by omega
  rw [Lo_idx hx hy] at h; rw [Lo_idx hy hz] at k; rw [Lo_idx hx hz]; exact h.trans k
theorem Lo_tri (x y) : Lo lt x y = true ∨ x = y ∨ Lo lt y x = true := by
  have hx : x < x + y + 1 := by omega
  have hy : y < x + y + 1 := by omega
  rw [Lo_idx hx hy, Lo_idx hy hx]
  rcases lt_trichotomy ((bld lt (x + y + 1)).idxOf x) ((bld lt (x + y + 1)).idxOf y) with h | h | h
  · exact .inl h
  · exact .inr (.inl ((List.idxOf_inj (mem_bld.2 hx)).1 h))
  · exact .inr (.inr h)

/-- With a top element `0`, each other `y` has a parent `u`: older, above `y`, and `y` stands just below `u` among the
older ones. -/
theorem par (top : ∀ n, n ≠ 0 → lt n 0 = true) (y : ℕ) (hy : y ≠ 0) : ∃ u < y, lt y u = true ∧
    (∀ x < y, Lo lt x y = true ↔ Lo lt x u = true) ∧ (∀ a < y, lt y a = true → a = u ∨ Lo lt u a = true) := by
  obtain ⟨u, hu, h1, h2, h3⟩ := bf_new (nd_bld y) (by simp [mem_bld]) (⟨0, mem_bld.2 (by omega), top y hy⟩ :
    ∃ a ∈ bld lt y, lt y a = true)
  rw [mem_bld] at hu
  refine ⟨u, hu, h1, fun x hx => ?_, fun a ha q => ?_⟩
  · rw [Lo_iff (n := y + 1) (by omega) (by omega), Lo_iff (n := y) hx hu]; exact h2 x (mem_bld.2 hx)
  · rw [Lo_iff (n := y) hu ha]; exact h3 a (mem_bld.2 ha) q

theorem Lo_ext_top (top : ∀ n, n ≠ 0 → lt n 0 = true) (wf : WellFounded fun x y => lt x y = true)
    (tr : ∀ x y z, lt x y = true → lt y z = true → lt x z = true) :
    (∀ x y, lt x y = true → Lo lt x y = true) ∧ WellFounded fun x y => Lo lt x y = true := by
  classical
  have irr : ∀ x, ¬ lt x x = true := fun x h => wf.irrefl.irrefl x h
  choose! u hu h1 h2 h3 using par top
  have below : ∀ y, y ≠ 0 → Lo lt y (u y) = true := fun y hy => by
    rcases Lo_tri (lt := lt) y (u y) with h | h | h
    · exact h
    · have := hu y hy; omega
    · exact absurd ((h2 y hy _ (hu y hy)).1 h) (Lo_irr _)
  have ext : ∀ n x y, x + y < n → lt x y = true → Lo lt x y = true := by
    intro n; induction n with
    | zero => intro x y h; omega
    | succ n ih =>
      intro x y h q
      have hx : x ≠ 0 := by
        rintro rfl
        by_cases y0 : y = 0
        · subst y0; exact irr _ q
        · exact irr _ (tr _ _ _ q (top y y0))
      rcases lt_trichotomy x y with c | c | c
      · have hy : y ≠ 0 := by omega
        exact (h2 y hy x c).2 (ih _ _ (by have := hu y hy; omega) (tr _ _ _ q (h1 y hy)))
      · subst c; exact absurd q (irr _)
      · rcases h3 x hx y c q with rfl | k
        · exact below x hx
        · exact Lo_trans (below x hx) k
  refine ⟨fun x y => ext _ x y (Nat.lt_succ_self _), ?_⟩
  -- `Sub r y`: the chain of parents from `y` meets `r`
  let P : ℕ → ℕ → Prop := fun a b => b ≠ 0 ∧ u b = a
  let Sub : ℕ → ℕ → Prop := Relation.ReflTransGen P
  have sub_le : ∀ {r y}, Sub r y → y = r ∨ (r < y ∧ Lo lt y r = true) := by
    intro r y h
    induction h with
    | refl => exact .inl rfl
    | tail _ q ih =>
      obtain ⟨q0, rfl⟩ := q
      rcases ih with e | ⟨a, b⟩
      · exact .inr ⟨e ▸ hu _ q0, e ▸ below _ q0⟩
      · exact .inr ⟨a.trans (hu _ q0), Lo_trans (below _ q0) b⟩
  -- a later child lies, with its whole subtree, above an earlier one
  have later : ∀ {c d}, c ≠ 0 → d ≠ 0 → u c = u d → c < d → ∀ {z}, Sub d z → Lo lt c z = true := by
    intro c d hc hd e cd z h
    induction h with
    | refl => exact (h2 d hd c cd).2 (e ▸ below c hc)
    | @tail b z hb q ih =>
      obtain ⟨q0, rfl⟩ := q
      refine (h2 z q0 c ?_).2 ih
      have := hu z q0
      rcases sub_le hb with e | ⟨a, -⟩ <;> omega
  have main : ∀ r, (∀ z, ¬ Sub r z → Lo lt z r = true → Acc (fun x y => Lo lt x y = true) z) →
      ∀ y, Sub r y → Acc (fun x y => Lo lt x y = true) y := by
    intro r
    induction r using wf.induction with
    | _ r ihr =>
      intro H
      have child : ∀ c, c ≠ 0 → u c = r → ∀ y, Sub c y → Acc (fun x y => Lo lt x y = true) y := by
        intro c
        induction c using Nat.strong_induction_on with
        | _ c ihc =>
          intro hc e
          refine ihr c (e ▸ h1 c hc) fun z hz hzc => ?_
          by_cases k : Sub r z
          · rcases Relation.ReflTransGen.cases_head k with rfl | ⟨d, ⟨hd, hde⟩, hdz⟩
            · exact absurd (Lo_trans hzc (e ▸ below c hc)) (Lo_irr _)
            · rcases lt_trichotomy d c with g | g | g
              · exact ihc d g hd hde z hdz
              · subst g; exact absurd hdz hz
              · exact absurd (Lo_trans hzc (later hc hd (e.trans hde.symm) g hdz)) (Lo_irr _)
          · exact H z k (Lo_trans hzc (e ▸ below c hc))
      have hr : Acc (fun x y => Lo lt x y = true) r := by
        refine ⟨_, fun z hz => ?_⟩
        by_cases k : Sub r z
        · rcases Relation.ReflTransGen.cases_head k with rfl | ⟨d, ⟨hd, hde⟩, hdz⟩
          · exact absurd hz (Lo_irr _)
          · exact child d hd hde z hdz
        · exact H z k hz
      intro y hy
      rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨d, ⟨hd, hde⟩, hdz⟩
      · exact hr
      · exact child d hd hde y hdz
  have all : ∀ n y, y < n → Sub 0 y := by
    intro n; induction n with
    | zero => intro y h; omega
    | succ n ih =>
      intro y h
      by_cases y0 : y = 0
      · subst y0; exact .refl
      · exact (ih (u y) (by have := hu y y0; omega)).tail ⟨y0, rfl⟩
  exact ⟨fun y => main 0 (fun z hz _ => absurd (all _ z (Nat.lt_succ_self z)) hz) y (all _ y (Nat.lt_succ_self y))⟩
end

/-! Computability of the order -/
theorem ins_eq (lt : ℕ → ℕ → Bool) (n l) : ins lt n l = l.take (l.findIdx (lt n)) ++ n :: l.drop (l.findIdx (lt n)) := by
  induction l with
  | nil => simp [ins]
  | cons a t ih => by_cases h : lt n a = true <;> simp [ins, h, List.findIdx_cons, ih]

/-- Place of the first entry with `p`, by recursion on the length. -/
def fi (p : ℕ → Bool) (l : List ℕ) (k : ℕ) : ℕ :=
  Nat.rec 0 (fun j v => if v = j ∧ p (l.getD j 0) = false then j + 1 else v) k
theorem fi_eq (p l) : fi p l l.length = l.findIdx p := by
  have : ∀ k ≤ l.length, fi p l k = min k (l.findIdx p) := by
    intro k; induction k with
    | zero => simp [fi]
    | succ j ih =>
      intro h
      have ih := ih (by omega)
      change (if fi p l j = j ∧ p (l.getD j 0) = false then j + 1 else fi p l j) = _
      rw [ih]
      have hj : l.getD j 0 = l[j]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rcases lt_trichotomy (l.findIdx p) j with c | c | c
      · rw [if_neg (by omega)]; omega
      · have : p (l.getD j 0) = true := by rw [hj]; subst c; exact List.findIdx_getElem
        rw [if_neg (by rw [this]; simp)]; omega
      · have : p (l.getD j 0) = false := by rw [hj]; exact Bool.eq_false_iff.2 (fun q => by have := List.not_of_lt_findIdx c; exact absurd q (by first | exact this | exact Bool.eq_false_iff.1 this))
        rw [if_pos ⟨by omega, this⟩]; omega
  rw [this _ le_rfl]; exact min_eq_right List.findIdx_le_length

theorem bld_comp {lt : ℕ → ℕ → Bool} (h : Computable₂ lt) : Computable (bld lt) := by
  have f1 : Computable fun p : ℕ × List ℕ => fi (lt p.1) p.2 p.2.length := by
    refine Computable.nat_rec (f := fun p : ℕ × List ℕ => p.2.length) (g := fun _ => 0)
      (h := fun p q => if q.2 = q.1 ∧ lt p.1 (p.2.getD q.1 0) = false then q.1 + 1 else q.2)
      (Computable.list_length.comp .snd) (Computable.const 0) ?_
    have ge : Computable fun q : (ℕ × List ℕ) × (ℕ × ℕ) => lt q.1.1 (q.1.2.getD q.2.1 0) :=
      h.comp (Computable.fst.comp .fst) ((Primrec.list_getD 0).to_comp.comp (Computable.snd.comp .fst) (Computable.fst.comp .snd))
    have eq : Computable fun q : (ℕ × List ℕ) × (ℕ × ℕ) => decide (q.2.2 = q.2.1) :=
      (Primrec.eq.comp (Primrec.snd.comp .snd) (Primrec.fst.comp .snd)).decide.to_comp
    refine (Computable.cond (Primrec.and.to_comp.comp eq (Primrec.not.to_comp.comp ge))
      (Computable.succ.comp (Computable.fst.comp .snd)) (Computable.snd.comp .snd)).of_eq fun q => ?_
    by_cases a : q.2.2 = q.2.1 <;> cases b : lt q.1.1 (q.1.2.getD q.2.1 0) <;> simp [-List.getD_eq_getElem?_getD, a, b]
  have f2 : Computable fun p : ℕ × List ℕ => ins lt p.1 p.2 := by
    have t : Computable fun p : ℕ × List ℕ => p.2.take (fi (lt p.1) p.2 p.2.length) :=
      Primrec.list_take.to_comp.comp f1 .snd
    have d : Computable fun p : ℕ × List ℕ => p.2.drop (fi (lt p.1) p.2 p.2.length) :=
      Primrec.list_drop.to_comp.comp f1 .snd
    refine (Computable.list_append.comp t (Computable.list_cons.comp .fst d)).of_eq fun p => ?_
    rw [fi_eq, ins_eq]
  refine (Computable.nat_rec (f := fun n : ℕ => n) (g := fun _ => ([] : List ℕ))
    (h := fun _ (p : ℕ × List ℕ) => ins lt p.1 p.2) Computable.id (.const []) (f2.comp .snd)).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (ins lt n) ih

theorem Lo_comp {lt : ℕ → ℕ → Bool} (h : Computable₂ lt) : Computable₂ (Lo lt) := by
  have b : Computable fun p : ℕ × ℕ => bld lt (p.1 + p.2 + 1) :=
    (bld_comp h).comp (Computable.succ.comp (Primrec.nat_add.to_comp.comp .fst .snd))
  exact (Primrec.nat_lt.decide.to_comp.comp (Primrec.list_idxOf.to_comp.comp .fst b)
    (Primrec.list_idxOf.to_comp.comp .snd b))

/-- **A computable, transitive, well-founded relation on ℕ has a computable extension to a well-order** (known:
Kierstead and Rosenstein). -/
theorem computable_wellorder (lt : ℕ → ℕ → Bool) (hc : Computable₂ lt) (wf : WellFounded fun x y => lt x y = true)
    (tr : ∀ x y z, lt x y = true → lt y z = true → lt x z = true) :
    ∃ L : ℕ → ℕ → Bool, Computable₂ L ∧ (∀ x y, lt x y = true → L x y = true) ∧
      (∀ x, ¬ L x x = true) ∧ (∀ x y z, L x y = true → L y z = true → L x z = true) ∧
      (∀ x y, L x y = true ∨ x = y ∨ L y x = true) ∧ WellFounded fun x y => L x y = true := by
  -- shift by one and put `0` on top
  let lt' : ℕ → ℕ → Bool := fun x y => decide (x ≠ 0) && (decide (y = 0) || lt (x - 1) (y - 1))
  have hc' : Computable₂ lt' := by
    refine Primrec.and.to_comp.comp ((Primrec.eq.comp .fst (.const 0)).not.decide.to_comp) (Primrec.or.to_comp.comp
      ((Primrec.eq.comp .snd (.const 0)).decide.to_comp) (hc.comp (Computable.pred.comp .fst) (Computable.pred.comp .snd)))
  have ss : ∀ x y, lt' (x + 1) (y + 1) = lt x y := by intro x y; simp [lt']
  have acc : ∀ x, Acc (fun x y => lt' x y = true) (x + 1) := by
    intro x
    induction x using wf.induction with
    | _ x ih =>
      refine ⟨_, fun y hy => ?_⟩
      cases y with
      | zero => simp [lt'] at hy
      | succ y => exact ih y (by rwa [ss] at hy)
  have wf' : WellFounded fun x y => lt' x y = true := by
    refine ⟨fun x => ?_⟩
    cases x with
    | succ x => exact acc x
    | zero =>
      refine ⟨_, fun y hy => ?_⟩
      cases y with
      | zero => simp [lt'] at hy
      | succ y => exact acc y
  obtain ⟨e, w⟩ := Lo_ext_top (lt := lt') (by intro n hn; simp [lt', hn]) wf' (by
    intro x y z a b
    cases x <;> cases y <;> cases z <;> simp_all [lt']
    exact tr _ _ _ a b)
  refine ⟨fun x y => Lo lt' (x + 1) (y + 1), (Lo_comp hc').comp (Computable.succ.comp .fst) (Computable.succ.comp .snd),
    fun x y h => e _ _ (by rwa [ss]), fun x => Lo_irr _, fun x y z => Lo_trans, fun x y => ?_, ?_⟩
  · have := Lo_tri (lt := lt') (x + 1) (y + 1); simpa using this
  · exact InvImage.wf Nat.succ w


/-- If it is decidable which states are reached from which, then a system whose runs end has a computable well-order as
certificate. By `no_enumerable_cert` this fails without the hypothesis. -/
theorem linear_of_decidable_reach (s : ℕ → ℕ → ℕ) (R : ℕ → ℕ → Bool) (hc : Computable₂ R)
    (hR : ∀ x y, R y x = true ↔ Reach s y x) (wf : WellFounded (Step s)) :
    ∃ L : ℕ → ℕ → Bool, Computable₂ L ∧ (∀ x y z, L x y = true → L y z = true → L x z = true) ∧
      (∀ x y, L x y = true ∨ x = y ∨ L y x = true) ∧ (WellFounded fun x y => L x y = true) ∧
      Good (fun x y => x = y ∨ L x y = true) ∧ Cert s fun x y => x = y ∨ L x y = true := by
  have e : (fun x y => R x y = true) = Reach s := by funext x y; exact propext (hR y x)
  obtain ⟨L, c, ext, irr, tr, tri, w⟩ := computable_wellorder R hc (by rw [e]; exact wf.transGen)
    (fun x y z a b => (hR _ _).2 (((hR _ _).1 a).trans ((hR _ _).1 b)))
  refine ⟨L, c, tr, tri, w, fun f => ?_, fun x y h => ?_⟩
  · by_contra k
    push Not at k
    have w' := w
    rw [wellFounded_iff_isEmpty_descending_chain] at w'
    refine w'.false ⟨f, fun n => ?_⟩
    have := k n (n + 1) (Nat.lt_succ_self n)
    exact ((tri (f (n + 1)) (f n)).resolve_right (by rintro (q | q); exacts [this.1 q.symm, this.2 q]))
  · have := ext _ _ ((hR _ _).2 h)
    rintro (rfl | q)
    · exact irr _ this
    · exact irr _ (tr _ _ _ q this)

end LogicUnity.CrossRepo.RoadFootCertificates

