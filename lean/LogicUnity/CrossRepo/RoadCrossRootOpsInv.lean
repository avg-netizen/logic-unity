import LogicUnity.CrossRepo.RoadCrossRootOpsCoef

/-!
# CROSS-ROOT: from names and tapes below ε₀ to notations

* `eps0N`: the canonical name of ε₀, from a literal tape. **`below0 u`**: the test `u < eps0N`; `below0_iff`: it is true exactly for `u.ord < ε₀`.
* `expN p`: the exponent of a name `p` of a power of ω, read from the first digit block of the name. **`noteN u`**: the sum of the powers for the list `parts u`;
  `none` if `u` is not below ε₀. **`noteN_iff`**: `noteN u = some f` exactly if `f` has the ordinal of `u`. **`noteN_ofN`, `ofN_noteN`**: inverse to `ofN`.
* **`noteK P`** for a tape of `OrdK`, and the test **`smallK P`**: `noteK_iff`, `smallK_iff`, `noteK_none`.

`Calc.toNote` (older module `CantorCut`) does the same for the names `ℕ × ℕ` by a search through all pure tapes; here the notation is read off.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Tm
variable {P Q : Pat} {a b x y : O} {k n m : ℕ}

theorem eps0_term : Nf (.ep 0 .z) ∧ val (.ep 0 .z) = ε₀ ∧ val (.ep 0 .z) < powerLimit := by
  have e : val (.ep 0 .z) = ε₀ := by rw [val_atom,zero_repr]
  refine ⟨nf_atom 0,e,?_⟩
  rw [e]; exact epsilon_jump.normal.strictMono (opow_pos _ omega0_pos)

/-- The literal tape of rank ε₀. -/
def eps0T : Pat := stem++pTape (.ep 0 .z)
theorem eps0T_ok : Reaches (family epsStep 0) eps0T ∧ HasRankRaw eps0T ε₀ := by
  obtain ⟨h,e,l⟩ := eps0_term
  refine ⟨least_reached epsilon_jump 0 h l,?_⟩
  have := (pTape_block h l).rank
  rwa [val_atom,eps_fix,zero_repr] at this

namespace CNam
variable {u v p : CNam}

/-- **The name of ε₀.** -/
def eps0N : CNam := ofTape eps0T (.path eps0T_ok.1)
theorem ord_eps0 : eps0N.ord = ε₀ := ord_ofTape _ eps0T_ok.2

/-- **The test "below ε₀"**: one comparison of names. -/
def below0 (u : CNam) : Bool := decide (u < eps0N)
theorem below0_iff : below0 u = true ↔ u.ord < ε₀ := by rw [below0,decide_eq_true_iff,lt_ord,ord_eps0]

/-! ## The exponent of a power -/

/-- The reader of the exponent, with a budget. -/
def readE (f : ℕ) (p : CNam) : Option NONote := (readName epsStep f p.1).bind toNote

theorem readE_sound (h : p.ord = ω^x) {f : ℕ} {o : NONote} (e : readE f p = some o) : o.repr = x := by
  obtain ⟨A,hA,q⟩ := Option.bind_eq_some_iff.mp e
  have d := p.ord_spec
  rw [h] at d
  rw [← toNote_repr q,(readName_sound epsilon_jump d hA).2]

theorem readE_halts (i : Indec p) (l : p.ord < ε₀) : ∃ f, (readE f p).isSome = true := by
  obtain ⟨x,h⟩ := indec_pow.mp i
  have hx : x < ε₀ := eps0_of_pow (by rw [← h]; exact l)
  have d := p.ord_spec
  rw [h] at d
  obtain ⟨A,N,hA⟩ := readName_settles epsilon_jump d (low0 hx)
  have e := hA N le_rfl
  obtain ⟨nA,vA⟩ := readName_sound epsilon_jump d e
  refine ⟨N,?_⟩
  rw [readE]
  have e' : readName epsStep N p.1 = some A := e
  rw [e',Option.bind_some]
  exact toNote_some nA (by rw [vA]; exact hx)

/-- **The exponent of a power of ω below ε₀.** -/
def expN (p : CNam) (h : ∃ f, (readE f p).isSome = true) : NONote := (readE (Nat.find h) p).get (Nat.find_spec h)
theorem expN_spec (h : ∃ f, (readE f p).isSome = true) (e : p.ord = ω^x) : (expN p h).repr = x := readE_sound e (Option.some_get _).symm

/-! ## The notation -/

theorem part_small (h : u.ord < ε₀) (m : p ∈ u.parts) : ∃ f, (readE f p).isSome = true :=
  readE_halts ((parts_is u).2 p m) ((le_ord.mp ((le_head m).trans (headP_le u))).trans_lt h)

/-- The sum of `ω^(expN p)` over a list. -/
def sumE : (l : List CNam) → (∀ p ∈ l, ∃ f, (readE f p).isSome = true) → NONote
  | [], _ => 0
  | p::l, h => powN (expN p (h p List.mem_cons_self)) + sumE l fun q m => h q (List.mem_cons_of_mem _ m)

theorem sumE_ord : ∀ (l : List CNam) (h), (∀ p ∈ l, Indec p) → (sumE l h).repr = l.sum.ord
  | [], _, _ => by rw [List.sum_nil,ord_zero]; exact zero_repr
  | p::l, h, i => by
    obtain ⟨x,e⟩ := indec_pow.mp (i p List.mem_cons_self)
    rw [sumE,NONote.repr_add,powN_repr,expN_spec _ e,sumE_ord l _ fun q m => i q (List.mem_cons_of_mem _ m),List.sum_cons,ord_add,e]

/-- **The notation of a name below ε₀.** -/
def noteU (u : CNam) (h : below0 u = true) : NONote := sumE u.parts fun _ m => part_small (below0_iff.mp h) m
theorem noteU_ord (h : below0 u = true) : (noteU u h).repr = u.ord := by rw [noteU,sumE_ord _ _ (parts_is u).2,parts_sum]

/-- **From names to notations**; `none` from ε₀ on. -/
def noteN (u : CNam) : Option NONote := if h : below0 u = true then some (noteU u h) else none

theorem note_repr_inj {f g : NONote} (h : f.repr = g.repr) : f = g := le_antisymm h.le h.ge

/-- **The answer is `f` exactly if `f` has the ordinal of the name.** -/
theorem noteN_iff {f : NONote} : noteN u = some f ↔ f.repr = u.ord := by
  unfold noteN
  split
  next h =>
    rw [Option.some_inj]
    constructor
    · rintro rfl; exact noteU_ord h
    · intro e; exact note_repr_inj ((noteU_ord h).trans e.symm)
  next h =>
    refine ⟨fun e => (Option.some_ne_none _ e.symm).elim,fun e => absurd (below0_iff.mpr ?_) h⟩
    rw [← e]; exact note_lt f
theorem noteN_none : noteN u = none ↔ ε₀ ≤ u.ord := by
  rw [← not_lt,← below0_iff,noteN]; split <;> simp_all

/-- **`noteN` is inverse to the program `ofN`.** -/
theorem noteN_ofN (f : NONote) : noteN (ofN f.1) = some f := noteN_iff.mpr (ord_ofN f.2).symm
theorem ofN_noteN {f : NONote} (h : noteN u = some f) : ofN f.1 = u := ord_inj ((ord_ofN f.2).trans (noteN_iff.mp h))

/-- The inverse of the isomorphism `noteIso` is this program. -/
theorem noteIso_symm (u : {u : CNam // u.ord < ε₀}) : noteIso.symm u = noteU u.1 (below0_iff.mpr u.2) := by
  rw [OrderIso.symm_apply_eq]
  refine Subtype.ext (ord_inj ?_)
  rw [(noteIso_ord _).2,noteU_ord]
end CNam

/-! ## Tapes -/
open CNam

/-- **The test "rank below ε₀" on tapes of `OrdK`.** -/
def smallK (P : Pat) (p : OrdK P) : Bool := below0 (ofTape P p)
theorem smallK_iff (p : OrdK P) (r : HasRankRaw P x) : smallK P p = true ↔ x < ε₀ := by rw [smallK,below0_iff,ord_ofTape p r]

/-- **From tapes to notations.** -/
def noteK (P : Pat) (p : OrdK P) : Option NONote := noteN (ofTape P p)
/-- **`noteK P = some f` exactly if `f` is the rank of `P`.** -/
theorem noteK_iff (p : OrdK P) {f : NONote} : noteK P p = some f ↔ HasRankRaw P f.repr := by
  obtain ⟨x,r,-⟩ := nameOf_spec p
  rw [noteK,noteN_iff,ord_ofTape p r]
  exact ⟨fun e => e ▸ r,fun q => hasRankRaw_unique q r⟩
theorem noteK_none (p : OrdK P) (r : HasRankRaw P x) : noteK P p = none ↔ ε₀ ≤ x := by rw [noteK,noteN_none,ord_ofTape p r]
/-- The literal tape of `ω^o` gives `ω^o`. -/
theorem noteK_tape (f : NONote) : noteK (tapeP f.1) (tapeW_in f.2) = some (powN f) :=
  (noteK_iff _).mpr (by rw [powN_repr]; exact (tapeW_ok f.2).2)

/-- **Coefficients, height and terms read off by the program are bounded by the rows**, for tapes of a chain cone. -/
theorem noteK_rows (w : Reaches (family epsStep n) P) {f : NONote} (h : noteK P (.path w) = some f) :
    mc f.1+2 ≤ P.length ∧ hgt f.1+2 ≤ P.length ∧ mc f.1+hgt f.1+1 ≤ P.length ∧ terms f.1+2 ≤ P.length :=
  coef_rows epsilon_jump f.2 w ((noteK_iff _).mp h)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.noteN_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.noteIso_symm
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.noteK_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.noteK_rows
