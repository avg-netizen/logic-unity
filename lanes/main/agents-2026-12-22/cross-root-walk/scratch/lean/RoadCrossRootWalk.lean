import LogicUnity.CrossRepo.RoadCrossRootCalcChain

/-!
# CROSS-ROOT: addresses as walks

An address of the chain is a pair (root number, path code); the path code is `number xs` for a
walk `xs` (a list of child indices), and `pathOf (number xs) = xs`. This module presents the
same names with the walk itself as the second component.

* `nameWalk`, `acceptsW`, `denotesW`, `ltWalk`, `cmpWalk`: the named tape, acceptance,
  denotation and comparison on walk addresses. None of them forms `number xs`.
* `nameChild_code`, `accepts_code`, `denotes_code`, `ltName_code`, `cmpName_code` and the
  converse forms `…_ofCode`: equality with the path-code versions under
  `WalkAddr.code (n,xs) = (n,number xs)` and `walkOfCode (n,c) = (n,pathOf c)`.
* `domainW`, `comparisonW`, `cmpWalk_spec`, `spectrumW`, `nameWalk_sound`: the laws of the
  chain names, on walks.
* `through`: a walk from a root to a tape that does not keep a given prefix of the root
  passes through that prefix. `zero_least`: among all walks from a root to one of its
  prefixes, the walk of calls with index zero is a shortest one. So a plain walk has no
  freedom to be short.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number number_path)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open CheckedRawCallOrder (needs)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U B R : Pat} {xs ys : List ℕ} {a b : O}

/-- A walk address: the root number and the list of child indices. -/
abbrev WalkAddr := ℕ × List ℕ

/-- The path-code address of a walk address. -/
def WalkAddr.code (i : WalkAddr) : ℕ × ℕ := (i.1,number i.2)

/-- The walk address of a path-code address. -/
def walkOfCode (i : ℕ × ℕ) : WalkAddr := (i.1,pathOf i.2)

@[simp] theorem walkOfCode_code (i : WalkAddr) : walkOfCode i.code = i := by
  simp [walkOfCode,WalkAddr.code]

@[simp] theorem code_walkOfCode (i : ℕ × ℕ) : (walkOfCode i).code = i := by
  simp [walkOfCode,WalkAddr.code]

/-- The tape named by a walk address: follow the walk from the chain root; the last tape must
be a successor call, and its child is the named tape. -/
def nameWalk (T : ℕ → Pat) (i : WalkAddr) : Option Pat := childAt (family T i.1) i.2

/-- Acceptance of a walk address: the walk exists and ends at a successor call. -/
def acceptsW (T : ℕ → Pat) (i : WalkAddr) : Bool :=
  decide (lastTag (walk rawStep (family T i.1) i.2) = 2)

/-- Denotation of a walk address. -/
def denotesW (T : ℕ → Pat) (i : WalkAddr) (a : O) : Prop := Names (family T i.1) i.2 a

/-- Comparison of two walk addresses: the two cursor tapes are advanced along the two walks,
the longer tape first. The number of calls is at most the sum of the two lengths. -/
def ltWalk (T : ℕ → Pat) (i j : WalkAddr) : Bool :=
  scan (i.2.length + j.2.length) (family T i.1) (family T j.1) i.2 j.2

def cmpWalk (T : ℕ → Pat) (i j : WalkAddr) : Ordering :=
  if ltWalk T i j then .lt else if ltWalk T j i then .gt else .eq

/-! ## Equality with the path-code versions -/

theorem nameChild_code (T : ℕ → Pat) (i : WalkAddr) : nameChild T i.code = nameWalk T i := by
  simp [nameChild,nameWalk,WalkAddr.code]

theorem accepts_code (T : ℕ → Pat) (i : WalkAddr) : accepts T i.code = acceptsW T i := by
  simp [accepts,acceptsW,live,WalkAddr.code]

theorem denotes_code (T : ℕ → Pat) (i : WalkAddr) (a : O) :
    denotes T i.code a ↔ denotesW T i a := by
  simp [denotes,denotesW,names,WalkAddr.code]

theorem ltName_code (T : ℕ → Pat) (i j : WalkAddr) : ltName T i.code j.code = ltWalk T i j := by
  simp [ltName,ltWalk,WalkAddr.code]

theorem cmpName_code (T : ℕ → Pat) (i j : WalkAddr) :
    cmpName T i.code j.code = cmpWalk T i j := by
  simp [cmpName,cmpWalk,ltName_code]

theorem nameWalk_ofCode (T : ℕ → Pat) (i : ℕ × ℕ) : nameWalk T (walkOfCode i) = nameChild T i :=
  rfl

theorem acceptsW_ofCode (T : ℕ → Pat) (i : ℕ × ℕ) : acceptsW T (walkOfCode i) = accepts T i :=
  rfl

theorem denotesW_ofCode (T : ℕ → Pat) (i : ℕ × ℕ) (a : O) :
    denotesW T (walkOfCode i) a ↔ denotes T i a := Iff.rfl

theorem ltWalk_ofCode (T : ℕ → Pat) (i j : ℕ × ℕ) :
    ltWalk T (walkOfCode i) (walkOfCode j) = ltName T i j := rfl

theorem cmpWalk_ofCode (T : ℕ → Pat) (i j : ℕ × ℕ) :
    cmpWalk T (walkOfCode i) (walkOfCode j) = cmpName T i j := rfl

/-! ## The laws of the names, on walks -/

theorem domainW (g : Jumps T F) (i : WalkAddr) : acceptsW T i = true ↔ ∃ a, denotesW T i a := by
  rw [← accepts_code,domain g]
  exact exists_congr fun a => denotes_code T i a

theorem comparisonW (g : Jumps T F) {i j : WalkAddr} (p : denotesW T i a) (q : denotesW T j b) :
    ltWalk T i j = true ↔ a < b := by
  rw [← ltName_code]
  exact comparison g ((denotes_code T i a).mpr p) ((denotes_code T j b).mpr q)

theorem cmpWalk_spec (g : Jumps T F) {i j : WalkAddr} (p : denotesW T i a)
    (q : denotesW T j b) : (cmpWalk T i j).Compares a b := by
  rw [← cmpName_code]
  exact cmpName_spec g ((denotes_code T j b).mpr q) i.code a ((denotes_code T i a).mpr p)

theorem spectrumW (g : Jumps T F) (a : O) : (∃ i, denotesW T i a) ↔ a < height F := by
  rw [← spectrum g]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i.code,(denotes_code T i a).mpr h⟩
  · rintro ⟨i,h⟩
    exact ⟨walkOfCode i,h⟩

theorem nameWalk_sound (g : Jumps T F) {i : WalkAddr} (e : nameWalk T i = some P) :
    acceptsW T i = true ∧ Root P ∧ ∃ a, HasRankRaw P a ∧ denotesW T i a ∧ a < height F := by
  rw [← nameChild_code] at e
  obtain ⟨acc,r,a,ra,d,lt⟩ := nameChild_sound g e
  exact ⟨(accepts_code T i) ▸ acc,r,a,ra,(denotes_code T i a).mp d,lt⟩

theorem nameWalk_iff {i : WalkAddr} : nameWalk T i = some U ↔
    ∃ Q, walk rawStep (family T i.1) i.2 = some Q ∧ Raw.case Q = .successor ∧ Q.dropLast = U :=
  childAt_iff

/-! ## A plain walk has no freedom to be short -/

/-- Two calls of one node: the child with the smaller index is a prefix of the other. -/
theorem child_prefix {i j : ℕ} {A C : Pat} (ea : rawStep N i = some A)
    (eb : rawStep N j = some C) (le : i ≤ j) : A <+: C := by
  cases c : Raw.case N with
  | zero => simp [rawStep,c] at ea
  | limit =>
    have ha : E N (i+1) = some A := by simpa [rawStep,c] using ea
    have hb : E N (j+1) = some C := by simpa [rawStep,c] using eb
    exact DotConeDescent.E_prefix_at (Nat.succ_le_succ le) ha hb
  | del | successor | M =>
    have h : i = j := by
      by_cases u : i = 0 <;> by_cases v : j = 0 <;> simp_all [rawStep]
    subst h
    rw [Option.some.inj (ea.symm.trans eb)]

/-- The first child exists as soon as any child does. -/
theorem first_child (h : Root N) {i : ℕ} (e : rawStep N i = some R) :
    ∃ R0, rawStep N 0 = some R0 := by
  have nonzero : Raw.case N ≠ .zero := by
    intro c
    simp [rawStep,c] at e
  have need : needs N 0 := by cases c : Raw.case N <;> simp_all [needs]
  obtain ⟨R0,e0,_⟩ := required_valid_call h.valid need
  exact ⟨R0,e0⟩

/-- A walk from a root that ends at a tape not keeping the prefix `B` passes through `B`. -/
theorem through (h : Root N) (pre : B <+: N) (w : walk rawStep N xs = some Q)
    (out : ¬ B <+: Q) :
    ∃ zs ys, xs = zs ++ ys ∧ walk rawStep N zs = some B ∧ walk rawStep B ys = some Q := by
  induction xs generalizing N with
  | nil => exact (out (Option.some.inj w ▸ pre)).elim
  | cons i xs ih =>
    by_cases eq : B = N
    · subst eq
      exact ⟨[],i::xs,rfl,rfl,w⟩
    obtain ⟨R,e,f⟩ := Option.bind_eq_some_iff.mp w
    have lt : B.length < N.length := by
      rcases Nat.lt_or_ge B.length N.length with x|x
      · exact x
      · exact (eq (pre.eq_of_length_le x)).elim
    have p2 : B <+: R :=
      (List.prefix_of_prefix_length_le pre (List.dropLast_prefix N)
        (by rw [List.length_dropLast]; omega)).trans
        (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨i,e⟩)
    obtain ⟨zs,ys,rfl,u,v⟩ := ih (h.child e) p2 f
    exact ⟨i::zs,ys,rfl,by simp [walk,e,u],v⟩

/-- **The walk of zero calls is a shortest walk to a prefix.** Every walk from a root to one of
its prefixes is at least as long as the walk that always takes the first child, and that walk
arrives. -/
theorem zero_least : ∀ (n : ℕ) {N : Pat} {xs : List ℕ}, xs.length ≤ n → Root N → Q <+: N →
    walk rawStep N xs = some Q →
    ∃ L, L ≤ xs.length ∧ walk rawStep N (List.replicate L 0) = some Q
  | 0,N,xs,hl,_,_,w => by
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨0,le_rfl,w⟩
  | n+1,N,xs,hl,h,pre,w => by
    by_cases eq : N = Q
    · subst eq
      exact ⟨0,Nat.zero_le _,rfl⟩
    cases xs with
    | nil => exact (eq (Option.some.inj w)).elim
    | cons i rest =>
      obtain ⟨R,e,f⟩ := Option.bind_eq_some_iff.mp w
      obtain ⟨R0,e0⟩ := first_child h e
      have pr : R0 <+: R := child_prefix e0 e (Nat.zero_le i)
      have lt : Q.length < N.length := by
        rcases Nat.lt_or_ge Q.length N.length with x|x
        · exact x
        · exact (eq (pre.eq_of_length_le x).symm).elim
      have q0 : Q <+: R0 :=
        (List.prefix_of_prefix_length_le pre (List.dropLast_prefix N)
          (by rw [List.length_dropLast]; omega)).trans
          (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨0,e0⟩)
      by_cases c : R0 <+: Q
      · obtain rfl : R0 = Q := c.eq_of_length_le q0.length_le
        exact ⟨1,by simp,by simp [List.replicate,walk,e0]⟩
      · obtain ⟨zs,ys,rfl,_,v⟩ := through (h.child e) pr f c
        obtain ⟨L,hL,wL⟩ := zero_least n (by simp at hl ⊢; omega) (h.child e0) q0 v
        exact ⟨L+1,by simp; omega,by simp [List.replicate_succ,walk,e0,wL]⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameChild_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.accepts_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.denotes_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.ltName_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cmpName_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.domainW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.comparisonW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cmpWalk_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.spectrumW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameWalk_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.through
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.zero_least
