import LogicUnity.CrossRepo.PointerCoverPeak
import LogicUnity.CrossRepo.BOPathSuccessorSearch
import LogicUnity.CrossRepo.BOPathProjectionDichotomy
import LogicUnity.CrossRepo.RawStablePrefixAccess

/-!
# CROSS-ROOT: translation of a tape alone into the linked-root chain, by literal occurrence

The chain `family T n` and its names (level, successor address) are those of
`lanes/astra/R-roadmap-2/Cross.lean`, restated here so that this module is self-contained.

New here.

* `prefix_named`: in a valid stable deletion-free ranked tape, every proper prefix of
  length at least two is literally the child of a successor call in the cone.
* `literal`: a fuel-indexed search taking a tape alone. Whatever it returns is an accepted
  pair denoting the rank of the input (`literal_sound`), with no promise on the input.
  It halts exactly on the children of successor calls in the cones of the chain
  (`literal_halts_iff`), which include every proper prefix of every cone node
  (`literal_complete`).
* `frozen`: a prefix of a root is kept by every cone node until the walk passes through
  that prefix itself.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U B : Pat} {xs ys : List ℕ} {a b : O}

/-! ## The chain (as in `Cross.lean`) -/

def family (T : ℕ → Pat) (n : ℕ) : Pat :=
  stem ++ (factorRows ++ largeRows (lifted T n) (slot factorRows))

theorem lifted_succ (T : ℕ → Pat) (n : ℕ) : lifted T (n+1) = largeRows (lifted T n) :=
  Function.iterate_succ_apply' _ _ _

theorem grow (T : ℕ → Pat) (n : ℕ) : family T n <+: family T (n+1) := by
  unfold family
  rw [lifted_succ]
  generalize largeRows (lifted T n) = S
  unfold largeRows capStep movePosition BOPath.Above.Product.attach
  simp only [List.append_assoc]
  exact ⟨_,by simp only [List.append_assoc]; rfl⟩

theorem ordered {n m : ℕ} (h : n ≤ m) : family T n <+: family T m := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (grow _ _)

theorem nested (n m : ℕ) : Nested (family T n) (family T m) :=
  (le_total n m).imp ordered ordered

theorem rootAt (g : Jumps T F) (n : ℕ) :
    Root (family T n) ∧ HasRankRaw (family T n) (ceilingAt (stage F n)) := by
  have h := (support g n).large.step factor_block core_power (by decide)
  exact ⟨h.root,h.rank⟩

theorem dataAt (g : Jumps T F) (n : ℕ) :
    Ready (family T n) ∧ HasRankRaw (family T n) (ceilingAt (stage F n)) :=
  ⟨⟨(rootAt g n).1.valid,(rootAt g n).1.stable,(rootAt g n).1.ranked⟩,(rootAt g n).2⟩

def accepts (T : ℕ → Pat) (i : ℕ × ℕ) : Bool := live (family T i.1) i.2
def ltName (T : ℕ → Pat) (i j : ℕ × ℕ) : Bool :=
  let x := pathOf i.2
  let y := pathOf j.2
  scan (x.length + y.length) (family T i.1) (family T j.1) x y
def denotes (T : ℕ → Pat) (i : ℕ × ℕ) (a : O) := names (family T i.1) i.2 a

theorem domain (g : Jumps T F) (i : ℕ × ℕ) : accepts T i = true ↔ ∃ a, denotes T i a :=
  (dataAt g i.1).1.live_iff

theorem comparison (g : Jumps T F) {i j : ℕ × ℕ} (p : denotes T i a) (q : denotes T j b) :
    ltName T i j = true ↔ a < b :=
  Successor.scan_iff (dataAt g i.1).1 (dataAt g j.1).1 (nested _ _) p q le_rfl

theorem spectrum (g : Jumps T F) (a : O) : (∃ i, denotes T i a) ↔ a < height F := by
  rw [PointerCover.Stack.height,Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨⟨n,k⟩,v⟩
    exact ⟨n,(named (dataAt g n).2).mp ⟨k,v⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨k,w⟩ := (named (dataAt g n).2).mpr h
    exact ⟨(n,k),w⟩

/-! ## Walks and the child of a successor call -/

theorem walk_append (P : Pat) (xs ys : List ℕ) :
    walk rawStep P (xs ++ ys) = (walk rawStep P xs).bind fun Q => walk rawStep Q ys := by
  induction xs generalizing P with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.cons_append,walk]
    cases rawStep P i with
    | none => rfl
    | some Q => simpa using ih Q

theorem root_walk (h : Root P) (w : walk rawStep P xs = some Q) : Root Q := by
  induction xs generalizing P with
  | nil => exact Option.some.inj w ▸ h
  | cons i xs ih =>
    obtain ⟨R,e,f⟩ := Option.bind_eq_some_iff.mp w
    exact ih (h.child e) f

/-- The tape named by a successor address: the immediate child of the successor call. -/
def childAt (P : Pat) (xs : List ℕ) : Option Pat :=
  (walk rawStep P xs).bind fun Q => if Raw.case Q = .successor then some Q.dropLast else none

theorem childAt_iff : childAt P xs = some U ↔
    ∃ Q, walk rawStep P xs = some Q ∧ Raw.case Q = .successor ∧ Q.dropLast = U := by
  unfold childAt
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨Q,w,h⟩
    by_cases c : Raw.case Q = .successor
    · rw [if_pos c] at h
      exact ⟨Q,w,c,Option.some.inj h⟩
    · rw [if_neg c] at h
      cases h
  · rintro ⟨Q,w,c,e⟩
    exact ⟨Q,w,by rw [if_pos c,e]⟩

theorem childAt_cons {i : ℕ} (e : rawStep P i = some Q) : childAt P (i::xs) = childAt Q xs := by
  simp [childAt,walk,e]

theorem childAt_append (w : walk rawStep P xs = some Q) :
    childAt P (xs ++ ys) = childAt Q ys := by
  simp [childAt,walk_append,w]

theorem childAt_names (e : childAt P xs = some U) (r : HasRankRaw U a) : Names P xs a := by
  obtain ⟨Q,w,c,d⟩ := childAt_iff.mp e
  exact ⟨Q,w,c,d ▸ r⟩

theorem names_child (t : Names P xs a) : ∃ U, childAt P xs = some U ∧ HasRankRaw U a := by
  obtain ⟨Q,w,c,r⟩ := t
  exact ⟨_,childAt_iff.mpr ⟨Q,w,c,rfl⟩,r⟩

/-! ## Every proper prefix is literally named -/

theorem prefix_named (r : HasRankRaw N a) (h : Root N) (u : HasRankRaw U b)
    (pre : U <+: N) (two : 2 ≤ U.length) (lt : U.length < N.length) :
    ∃ xs, childAt N xs = some U := by
  induction r with
  | zero c =>
    have k := prefix_gap h.valid h.stable h.free (.zero c) u pre two lt
    exact absurd k (by simp)
  | del c _ _ => exact (h.free.here c).elim
  | @succ N a c r ih =>
    by_cases e : N.dropLast = U
    · exact ⟨[],childAt_iff.mpr ⟨N,rfl,c,e⟩⟩
    have st : rawStep N 0 = some N.dropLast := by simp [rawStep,c]
    have p2 : U <+: N.dropLast := List.prefix_of_prefix_length_le pre (List.dropLast_prefix N)
      (by rw [List.length_dropLast]; omega)
    have l2 : U.length < N.dropLast.length := by
      rcases Nat.lt_or_ge U.length N.dropLast.length with x|x
      · exact x
      · exact (e (p2.eq_of_length_le x).symm).elim
    obtain ⟨xs,k⟩ := ih (h.child st) p2 l2
    exact ⟨0::xs,by rw [childAt_cons st]; exact k⟩
  | @lim N f q c e rr ih =>
    have k := prefix_gap h.valid h.stable h.free (.lim f q c e rr) u pre two lt
    obtain ⟨m,d⟩ := Ordinal.lt_iSup_iff.mp ((lt_add_one b).trans_le k)
    have st : rawStep N m = some (q m) := by simpa [rawStep,c] using e m
    have p2 : U <+: q m :=
      (List.prefix_of_prefix_length_le pre (List.dropLast_prefix N)
        (by rw [List.length_dropLast]; omega)).trans
        (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨m,st⟩)
    have l2 : U.length < (q m).length := by
      rcases Nat.lt_or_ge U.length (q m).length with x|x
      · exact x
      · have eq := p2.eq_of_length_le x
        subst eq
        exact (d.ne (hasRankRaw_unique u (rr m))).elim
    obtain ⟨xs,k⟩ := ih m (h.child st) p2 l2
    exact ⟨m::xs,by rw [childAt_cons st]; exact k⟩
  | @trans N Q a c e r ih =>
    have k := prefix_gap h.valid h.stable h.free (.trans c e r) u pre two lt
    have st : rawStep N 0 = some Q := by simp [rawStep,c,e]
    have p2 : U <+: Q :=
      (List.prefix_of_prefix_length_le pre (List.dropLast_prefix N)
        (by rw [List.length_dropLast]; omega)).trans
        (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨0,st⟩)
    have l2 : U.length < Q.length := by
      rcases Nat.lt_or_ge U.length Q.length with x|x
      · exact x
      · have eq := p2.eq_of_length_le x
        subst eq
        exact (((lt_add_one b).trans_le k).ne (hasRankRaw_unique u r)).elim
    obtain ⟨xs,k⟩ := ih (h.child st) p2 l2
    exact ⟨0::xs,by rw [childAt_cons st]; exact k⟩

/-- A prefix of a root survives in every cone node until the walk passes through it. -/
theorem frozen (h : Root N) (pre : B <+: N) (w : walk rawStep N xs = some Q) :
    B <+: Q ∨ ∃ ys, walk rawStep B ys = some Q := by
  induction xs generalizing N with
  | nil => exact .inl (Option.some.inj w ▸ pre)
  | cons i xs ih =>
    by_cases eq : B = N
    · subst eq
      exact .inr ⟨_,w⟩
    obtain ⟨R,e,f⟩ := Option.bind_eq_some_iff.mp w
    have lt : B.length < N.length := by
      rcases Nat.lt_or_ge B.length N.length with x|x
      · exact x
      · exact (eq (pre.eq_of_length_le x)).elim
    have p2 : B <+: R :=
      (List.prefix_of_prefix_length_le pre (List.dropLast_prefix N)
        (by rw [List.length_dropLast]; omega)).trans
        (RawStablePrefixAccess.stable_step_prefix h.valid h.stable ⟨i,e⟩)
    exact ih (h.child e) p2 f

/-! ## Search with fuel -/

/-- First pair, in the order of `Nat.unpair`, among the first `fuel` codes that passes `p`. -/
def search (p : ℕ × ℕ → Bool) (fuel : ℕ) : Option (ℕ × ℕ) :=
  ((List.range fuel).find? fun c => p c.unpair).map Nat.unpair

variable {p : ℕ × ℕ → Bool} {i : ℕ × ℕ} {fuel fuel' : ℕ}

theorem search_some (h : search p fuel = some i) : p i = true := by
  obtain ⟨c,f,rfl⟩ := Option.map_eq_some_iff.mp h
  exact List.find?_some (p := fun c : ℕ => p c.unpair) f

theorem search_mono (l : fuel ≤ fuel') (h : search p fuel = some i) :
    search p fuel' = some i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨c,f,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [search,List.range_add,List.find?_append,f]
  rfl

theorem search_halts (h : p i = true) : ∃ fuel j, search p fuel = some j := by
  have s : ((List.range (Nat.pair i.1 i.2+1)).find? fun c => p c.unpair).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨Nat.pair i.1 i.2,List.mem_range.mpr (Nat.lt_succ_self _),by simpa using h⟩
  obtain ⟨c,f⟩ := Option.isSome_iff_exists.mp s
  exact ⟨_,c.unpair,by rw [search,f]; rfl⟩

theorem search_halts_iff : (∃ fuel j, search p fuel = some j) ↔ ∃ i, p i = true :=
  ⟨fun ⟨_,_,h⟩ => ⟨_,search_some h⟩,fun ⟨_,h⟩ => search_halts h⟩

/-! ## The literal translation -/

def nameChild (T : ℕ → Pat) (i : ℕ × ℕ) : Option Pat := childAt (family T i.1) (pathOf i.2)

/-- Input: a tape alone. Output: a chain name whose successor call has that tape as child. -/
def literal (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  search (fun i => decide (nameChild T i = some P)) fuel

theorem nameChild_sound (g : Jumps T F) (e : nameChild T i = some P) :
    accepts T i = true ∧ Root P ∧ ∃ a, HasRankRaw P a ∧ denotes T i a ∧ a < height F := by
  obtain ⟨Q,w,c,d⟩ := childAt_iff.mp e
  have hQ := root_walk (rootAt g i.1).1 w
  have hP : Root P := d ▸ hQ.child (show rawStep Q 0 = some Q.dropLast by simp [rawStep,c])
  obtain ⟨a,r⟩ := hP.ranked
  have n : denotes T i a := childAt_names e r
  exact ⟨(domain g i).mpr ⟨a,n⟩,hP,a,r,n,(spectrum g a).mp ⟨i,n⟩⟩

/-- Soundness on every input: no promise, no rank witness, no source. -/
theorem literal_sound (g : Jumps T F) (h : literal T fuel P = some i) :
    accepts T i = true ∧ Root P ∧ ∃ a, HasRankRaw P a ∧ denotes T i a ∧ a < height F :=
  nameChild_sound g (of_decide_eq_true (search_some h))

theorem literal_mono (l : fuel ≤ fuel') (h : literal T fuel P = some i) :
    literal T fuel' P = some i := search_mono l h

theorem literal_halts_iff :
    (∃ fuel i, literal T fuel P = some i) ↔ ∃ i, nameChild T i = some P := by
  unfold literal
  rw [search_halts_iff]
  simp

/-- Every proper prefix (of length at least two) of every node in the cone of a chain root
is the child of an accepted name. -/
theorem prefix_located (g : Jumps T F) {n k : ℕ} (w : walk rawStep (family T n) xs = some N)
    (two : 2 ≤ k) (lt : k < N.length) : ∃ i, nameChild T i = some (N.take k) := by
  have hN := root_walk (rootAt g n).1 w
  have hU := hN.reached
    (RawStablePrefixAccess.complete_prefix_reached hN.valid hN.stable hN.ranked two lt.le)
  obtain ⟨a,ra⟩ := hN.ranked
  obtain ⟨b,rb⟩ := hU.ranked
  obtain ⟨ys,e⟩ := prefix_named ra hN rb (List.take_prefix k N)
    (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
  refine ⟨(n,number (xs++ys)),?_⟩
  rw [nameChild]
  dsimp only
  rw [path_number,childAt_append w]
  exact e

theorem literal_complete (g : Jumps T F) {n k : ℕ} (w : walk rawStep (family T n) xs = some N)
    (two : 2 ≤ k) (lt : k < N.length) : ∃ fuel i, literal T fuel (N.take k) = some i :=
  literal_halts_iff.mpr (prefix_located g w two lt)

/-- Two inputs on which the search halts are compared by the chain comparison alone. -/
theorem literal_compare (g : Jumps T F) {i j : ℕ × ℕ} {fuel fuel' : ℕ}
    (h : literal T fuel P = some i) (k : literal T fuel' Q = some j)
    (r : HasRankRaw P a) (t : HasRankRaw Q b) : ltName T i j = true ↔ a < b := by
  obtain ⟨_,_,x,rx,nx,_⟩ := literal_sound g h
  obtain ⟨_,_,y,ry,ny,_⟩ := literal_sound g k
  rw [hasRankRaw_unique r rx,hasRankRaw_unique t ry]
  exact comparison g nx ny

end LogicUnity.CrossRepo.RoadCrossRoot

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.comparison
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.spectrum
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.prefix_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.frozen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.literal_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.literal_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.literal_halts_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.prefix_located
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.literal_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.literal_compare
