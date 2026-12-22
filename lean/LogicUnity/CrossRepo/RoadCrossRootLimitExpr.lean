import LogicUnity.CrossRepo.RoadCrossRootLimitInner

/-!
# CROSS-ROOT: segment expressions, their increment, and one rank theorem

* `SegE`: segment expressions over a family of atoms: atom, concatenation, repetition, closing.
* `SegE.den`: the segment; `SegE.inc`: the increment (concatenation adds, `m+1` copies
  multiply by `m+1`, closing multiplies by ω).
* `SegE.spec`: if every atom is a segment acting on one normal function `F` with a positive
  increment, every expression is a segment acting on `F` with increment `inc`.
* `SegE.close`: the closing row over the segment of an expression, over a base of rank `F a`,
  has rank `F (a + inc e * ω)`.
* `advAtoms`, `adv_spec`: for an advancing step, the step and its index steps are atoms.
* `jump_expr_close`: over a jumping step of `G` and an epsilon base of rank z, rank
  `G (offset G z + inc e * ω)`.
* `parseSeg`, `parseSeg_sound`, `parsed_eps_close`: a parser by enumeration and its soundness.
* `capE`, `den_capE`, `inc_capE`: the iterated closing of round 5 as an expression.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {ι : Type} {S S' : ℕ → Pat} {F : O → O} {β β' : O} {U : Pat}

/-! ## Concatenation and repetition act additively -/

theorem two_acts (act : Acts S F β) (act' : Acts S' F β') : Acts (two S S') F (β + β') := by
  intro U a h l
  rw [two_at,← add_assoc]
  exact act' (act h l) (by rw [List.length_append]; omega)

theorem many_acts (act : Acts S F β) : ∀ m : ℕ, Acts (many S m) F (β * ((m+1 : ℕ) : O))
  | 0 => by
    rw [Nat.zero_add,Nat.cast_one,mul_one]
    exact act
  | m+1 => by
    rw [Nat.cast_succ (m+1),mul_add_one]
    exact two_acts (many_acts act m) act

/-! ## The grammar -/

/-- Segment expressions over atoms indexed by `ι`. `rep a m` is `m+1` copies. -/
inductive SegE (ι : Type) : Type
  | atom (i : ι) : SegE ι
  | cat (a b : SegE ι) : SegE ι
  | rep (a : SegE ι) (m : ℕ) : SegE ι
  | cap (a : SegE ι) : SegE ι

/-- The segment of an expression. -/
def SegE.den (A : ι → ℕ → Pat) : SegE ι → ℕ → Pat
  | .atom i => A i
  | .cat a b => two (SegE.den A a) (SegE.den A b)
  | .rep a m => many (SegE.den A a) m
  | .cap a => capStep (SegE.den A a)

/-- The increment of an expression. -/
noncomputable def SegE.inc (w : ι → O) : SegE ι → O
  | .atom i => w i
  | .cat a b => SegE.inc w a + SegE.inc w b
  | .rep a m => SegE.inc w a * ((m+1 : ℕ) : O)
  | .cap a => SegE.inc w a * ω

/-- **The increment theorem.** -/
theorem SegE.spec {A : ι → ℕ → Pat} {w : ι → O} (nF : IsNormal F)
    (hA : ∀ i, Segment (A i) ∧ Acts (A i) F (w i) ∧ 0 < w i) :
    ∀ e : SegE ι, Segment (e.den A) ∧ Acts (e.den A) F (e.inc w) ∧ 0 < e.inc w
  | .atom i => hA i
  | .cat a b => by
    obtain ⟨sa,aa,pa⟩ := SegE.spec nF hA a
    obtain ⟨sb,ab,_⟩ := SegE.spec nF hA b
    exact ⟨segment_two sa sb,two_acts aa ab,pa.trans_le le_self_add⟩
  | .rep a m => by
    obtain ⟨sa,aa,pa⟩ := SegE.spec nF hA a
    exact ⟨segment_many sa m,many_acts aa m,
      mul_pos pa (by exact_mod_cast Nat.succ_pos m : (0:O) < ((m+1 : ℕ) : O))⟩
  | .cap a => by
    obtain ⟨sa,aa,pa⟩ := SegE.spec nF hA a
    exact ⟨sa.cap,cap_acts sa nF aa pa,mul_pos pa omega0_pos⟩

/-- **The rank theorem**: one law for every expression. -/
theorem SegE.close {A : ι → ℕ → Pat} {w : ι → O} (nF : IsNormal F)
    (hA : ∀ i, Segment (A i) ∧ Acts (A i) F (w i) ∧ 0 < w i) (e : SegE ι) {a : O}
    (h : Block U (F a)) (l : 0 < U.length) :
    Block (closeAt U (e.den A (slot U))) (F (a + e.inc w * ω)) := by
  obtain ⟨s,act,p⟩ := SegE.spec nF hA e
  exact acts_close s nF act p h l

/-! ## Atoms of an advancing step: the step and its index steps -/

/-- `none` is the step; `some i` is the index step by the letter `X i`. -/
def advAtoms (L : ℕ → Pat) (X : ι → Pat) : Option ι → ℕ → Pat
  | none => L
  | some i => Product.placed L (X i)

noncomputable def advWeights (r : ι → O) : Option ι → O
  | none => 1
  | some i => r i

theorem adv_spec {L : ℕ → Pat} {X : ι → Pat} {r : ι → O} (adv : Advances L F)
    (hX : ∀ i, Block (X i) (r i) ∧ 0 < r i) :
    ∀ o, Segment (advAtoms L X o) ∧ Acts (advAtoms L X o) F (advWeights r o) ∧
      0 < advWeights r o
  | none => ⟨adv.toSegment,adv.step,zero_lt_one⟩
  | some i => ⟨adv.toSegment.placed (X i),adv.index (hX i).1,(hX i).2⟩

/-- **Over a jumping step and any epsilon base.** -/
theorem jump_expr_close {L : ℕ → Pat} {G : O → O} {X : ι → Pat} {r : ι → O} {z : O}
    (j : Jumps L G) (hX : ∀ i, Block (X i) (r i) ∧ 0 < r i) (e : SegE (Option ι))
    (hU : Block U z) (ez : (ω:O)^z = z) (l : 0 < U.length) :
    Block (closeAt U (e.den (advAtoms L X) (slot U)))
      (G (offset G z + e.inc (advWeights r) * ω)) := by
  have adv := tail_advances j ez (offset_next j.normal z).symm
  have hU0 : Block U (pre z (fun ξ => G (offset G z + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  have c := SegE.close adv.normal (adv_spec adv hX) e hU0 l
  have p := (SegE.spec adv.normal (adv_spec adv hX) e).2.2
  rw [zero_add,pre_absorb _ _ (absorb_mul p)] at c
  exact c

/-- **Over the base step and a base of rank `ε_ α`.** -/
theorem eps_expr_close {X : ι → Pat} {r : ι → O} {α : O}
    (hX : ∀ i, Block (X i) (r i) ∧ 0 < r i) (e : SegE (Option ι))
    (hU : Block U (ε_ α)) (l : 0 < U.length) :
    Block (closeAt U (e.den (advAtoms epsStep X) (slot U)))
      (ε_ (α + e.inc (advWeights r) * ω)) :=
  SegE.close base_step.normal (adv_spec base_step hX) e hU l

/-! ## The iterated closing as an expression -/

def capE (i : ι) : ℕ → SegE ι
  | 0 => .atom i
  | n+1 => .cap (capE i n)

theorem den_capE (A : ι → ℕ → Pat) (i : ι) : ∀ n, (capE i n).den A = capN (A i) n
  | 0 => rfl
  | n+1 => by rw [capE,SegE.den,den_capE A i n,capN_succ]

theorem inc_capE (w : ι → O) (i : ι) : ∀ n : ℕ, (capE i n).inc w = w i * (ω:O)^n
  | 0 => by rw [capE,SegE.inc,pow_zero,mul_one]
  | n+1 => by rw [capE,SegE.inc,inc_capE w i n,pow_succ,mul_assoc]

/-! ## Parsing by enumeration -/

/-- Decode an expression from a number, with a decoder for atoms. -/
def SegE.ofNat (dec : ℕ → ι) : ℕ → ℕ → SegE ι
  | 0, c => .atom (dec c)
  | f+1, c =>
    match c % 4 with
    | 0 => .atom (dec (c / 4))
    | 1 => .cat (SegE.ofNat dec f (c / 4).unpair.1) (SegE.ofNat dec f (c / 4).unpair.2)
    | 2 => .rep (SegE.ofNat dec f (c / 4).unpair.1) (c / 4).unpair.2
    | _ => .cap (SegE.ofNat dec f (c / 4))

/-- The first expression, among the codes below `n`, whose segment at the slot of the base
is the given list of rows. -/
def parseSeg (A : ι → ℕ → Pat) (dec : ℕ → ι) (U S : Pat) (n : ℕ) : Option (SegE ι) :=
  firstSome (fun c => if (SegE.ofNat dec c c).den A (slot U) = S then
    some (SegE.ofNat dec c c) else none) n

theorem parseSeg_sound {A : ι → ℕ → Pat} {dec : ℕ → ι} {U S : Pat} {n : ℕ} {e : SegE ι}
    (h : parseSeg A dec U S n = some e) : e.den A (slot U) = S := by
  obtain ⟨c,hc⟩ := firstSome_some h
  by_cases k : (SegE.ofNat dec c c).den A (slot U) = S
  · rw [if_pos k] at hc
    exact Option.some.inj hc ▸ k
  · rw [if_neg k] at hc
    cases hc

/-- **A parsed closing row has the rank given by its expression** (base-step atoms). -/
theorem parsed_eps_close {X : ι → Pat} {r : ι → O} {α : O} {dec : ℕ → Option ι} {S : Pat}
    {n : ℕ} {e : SegE (Option ι)} (hX : ∀ i, Block (X i) (r i) ∧ 0 < r i)
    (h : parseSeg (advAtoms epsStep X) dec U S n = some e)
    (hU : Block U (ε_ α)) (l : 0 < U.length) :
    Block (closeAt U S) (ε_ (α + e.inc (advWeights r) * ω)) := by
  rw [← parseSeg_sound h]
  exact eps_expr_close hX e hU l

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.SegE.spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.SegE.close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jump_expr_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.eps_expr_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.den_capE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inc_capE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.parseSeg_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.parsed_eps_close
