import LogicUnity.CrossRepo.RoadCrossRootMainCompType
import LogicUnity.CrossRepo.RawCallOrder
import Mathlib.Computability.Halting
/-!
# CROSS-ROOT: what a program can find from the calls alone

A system of calls (`Calls`): each element has one of the five kinds of the rules for tapes, and calls to other elements; kind and calls are computable. `Rank` is the rank by the five rules.

* `halt`: one fixed system, all of whose elements have a rank ≤ ω·2, with strictly increasing sequences at the limits (`halt_strict`), each entry of a sequence reached by calls from the next one (`halt_nested`).
* **`no_program`**: no partial recursive function gives a name of the rank for every element of `halt`, for any names for which a program tells the names of ω from those of ω·2.
* `halt_entry`: the ranks of the entries are finite or ω + n, found by a program; and from some place on they follow one of the two patterns m and ω + m. So this alone does not suffice.
* **`names_of_step`**: conversely, one program for the step at the limits suffices: from the limit element and a name of the rank of ONE entry, at a computable place, it finds a name of the rank.
* `names_of_patterns`: this holds if from a computable place on the names of the entries follow one of countably many patterns, and patterns that agree at this place have the same supremum.
* `names_below`: below ω·2 such a program exists for every system whose limits have limit ranks. So ω·2 is the least bound in `no_program`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.CallsOnly
open Ordinal LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Nat.Partrec (Code)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {α ι : Type} [Primcodable α] [Primcodable ι] {x y : α} {a b r B : O}

/-! ## Systems of calls -/

/-- A computable system of calls. `next x m` is call m; at a kind other than `limit` only call 0 counts, at `zero` none. -/
structure Calls (α : Type) [Primcodable α] where
  kind : α → Case
  next : α → ℕ → α
  kind_comp : Computable kind
  next_comp : Computable₂ next

variable {S : Calls α}

/-- The rank, by the five rules for tapes (`HasRankRaw`). -/
inductive Calls.Rank (S : Calls α) : α → O → Prop
  | zero {x : α} : S.kind x = .zero → S.Rank x 0
  | del {x : α} {a : O} : S.kind x = .del → S.Rank (S.next x 0) a → S.Rank x a
  | succ {x : α} {a : O} : S.kind x = .successor → S.Rank (S.next x 0) a → S.Rank x (a+1)
  | lim {x : α} (f : ℕ → O) : S.kind x = .limit → (∀ m, S.Rank (S.next x m) (f m)) → S.Rank x (⨆ m, f m)
  | trans {x : α} {a : O} : S.kind x = .M → S.Rank (S.next x 0) a → S.Rank x a

theorem Calls.Rank.unique (h : S.Rank x a) (k : S.Rank x b) : a = b := by
  induction h generalizing b with
  | zero c => cases k <;> first | rfl | (rename_i d _; rw [c] at d; cases d)
  | del c _ ih => cases k <;> first | exact ih ‹_› | (rename_i d; rw [c] at d; cases d) | (rename_i d _; rw [c] at d; cases d)
  | succ c _ ih => cases k <;> first | exact congrArg (·+1) (ih ‹_›) | (rename_i d; rw [c] at d; cases d) | (rename_i d _; rw [c] at d; cases d)
  | trans c _ ih => cases k <;> first | exact ih ‹_› | (rename_i d; rw [c] at d; cases d) | (rename_i d _; rw [c] at d; cases d)
  | lim f c _ ih =>
    cases k with
    | lim g _ q => exact congrArg _ (funext fun m => ih m (q m))
    | zero d => rw [c] at d; cases d
    | del d _ => rw [c] at d; cases d
    | succ d _ => rw [c] at d; cases d
    | trans d _ => rw [c] at d; cases d

/-- One call. -/
def Calls.Call (S : Calls α) (x y : α) : Prop := if S.kind x = .limit then ∃ m, y = S.next x m else S.kind x ≠ .zero ∧ y = S.next x 0
/-- At every limit the ranks of the entries increase strictly. -/
def Calls.Strict (S : Calls α) : Prop := ∀ x (f : ℕ → O), S.kind x = .limit → (∀ m, S.Rank (S.next x m) (f m)) → StrictMono f
/-- At every limit calls lead from each entry to the one before. -/
def Calls.Nested (S : Calls α) : Prop := ∀ x, S.kind x = .limit → ∀ m, Relation.ReflTransGen S.Call (S.next x (m+1)) (S.next x m)

/-! ## The system -/

/-- The program with number e, started at 0, has ended within m steps. -/
def ended (e m : ℕ) : Bool := (Code.evaln m (Denumerable.ofNat Code e) 0).isSome
theorem ended_comp : Computable fun p : ℕ × ℕ => ended p.1 p.2 := by
  have h : Primrec fun p : ℕ × ℕ => Code.evaln p.2 (Denumerable.ofNat Code p.1) 0 :=
    Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd ((Primrec.ofNat Code).comp Primrec.fst)) (Primrec.const 0))
  exact (Primrec.option_isSome.comp h).to_comp
theorem ended_mono {e m n : ℕ} (l : m ≤ n) (h : ended e m = true) : ended e n = true := by
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨v,Code.evaln_mono l h⟩
theorem ended_iff {e : ℕ} : (∃ m, ended e m = true) ↔ ((Denumerable.ofNat Code e).eval 0).Dom := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp h
    exact Part.dom_iff_mem.mpr ⟨v,Code.evaln_sound h⟩
  · intro h
    obtain ⟨v,h⟩ := Part.dom_iff_mem.mp h
    obtain ⟨m,h⟩ := Code.evaln_complete.mp h
    exact ⟨m,Option.isSome_iff_exists.mpr ⟨v,h⟩⟩

attribute [irreducible] ended

/-- (0,n) has rank n, (1,n) has rank ω+n. The entries of (e+2,k) are (0,m) as long as program e runs, and (1,m) after it has ended. -/
def kindH (p : ℕ × ℕ) : Case := if p.1 = 0 ∧ p.2 = 0 then .zero else if p.1 ≤ 1 ∧ 0 < p.2 then .successor else .limit
def nextH (p : ℕ × ℕ) (m : ℕ) : ℕ × ℕ := if p.1 ≤ 1 ∧ 0 < p.2 then (p.1,p.2-1) else if 2 ≤ p.1 ∧ ended (p.1-2) m = true then (1,m) else (0,m)

/-- **The system.** -/
def halt : Calls (ℕ × ℕ) where
  kind := kindH
  next := nextH
  kind_comp := by
    have a : PrimrecPred fun p : ℕ × ℕ => p.1 = 0 ∧ p.2 = 0 := (Primrec.eq.comp Primrec.fst (Primrec.const 0)).and (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    have b : PrimrecPred fun p : ℕ × ℕ => p.1 ≤ 1 ∧ 0 < p.2 := (Primrec.nat_le.comp Primrec.fst (Primrec.const 1)).and (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd)
    exact (Primrec.ite a (Primrec.const _) (Primrec.ite b (Primrec.const _) (Primrec.const _))).to_comp
  next_comp := by
    have b : PrimrecPred fun q : (ℕ × ℕ) × ℕ => q.1.1 ≤ 1 ∧ 0 < q.1.2 :=
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)).and (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.fst))
    have c : PrimrecPred fun q : (ℕ × ℕ) × ℕ => 2 ≤ q.1.1 := Primrec.nat_le.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)
    have d : Computable fun q : (ℕ × ℕ) × ℕ => decide (2 ≤ q.1.1) && ended (q.1.1-2) q.2 :=
      Primrec.and.to_comp.comp c.decide.to_comp (ended_comp.comp (Computable.pair ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2)).to_comp) Computable.snd))
    refine (Computable.cond b.decide.to_comp (Computable.pair (Computable.fst.comp .fst) ((Primrec.pred.comp (Primrec.snd.comp Primrec.fst)).to_comp))
      (Computable.cond d (Computable.pair (.const 1) .snd) (Computable.pair (.const 0) .snd))).of_eq fun q => ?_
    simp only [nextH,Bool.cond_eq_ite,decide_eq_true_eq,Bool.and_eq_true,Nat.pred_eq_sub_one]

theorem rank_fin (n : ℕ) : halt.Rank (0,n) n := by
  induction n with
  | zero => simpa using Calls.Rank.zero (S := halt) (x := (0,0)) (by simp [halt,kindH])
  | succ n ih =>
    rw [Nat.cast_succ]
    exact .succ (by simp [halt,kindH]) (by simpa [halt,nextH] using ih)
theorem sup_nat : ⨆ m : ℕ, (m : O) = ω := Ordinal.iSup_natCast
theorem rank_omega (n : ℕ) : halt.Rank (1,n) (ω+n) := by
  induction n with
  | zero =>
    have h : halt.Rank (1,0) (⨆ m : ℕ, (m : O)) := .lim _ (by simp [halt,kindH]) fun m => by simpa [halt,nextH] using rank_fin m
    simpa [sup_nat] using h
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact .succ (by simp [halt,kindH]) (by simpa [halt,nextH] using ih)

/-- The rank of entry m of the element of e: m or ω+m. -/
noncomputable def entry (e m : ℕ) : O := if ended e m = true then ω+m else m
theorem halt_entry (e k m : ℕ) : halt.Rank (halt.next (e+2,k) m) (entry e m) := by
  by_cases h : ended e m = true
  · simpa [halt,nextH,entry,h] using rank_omega m
  · simpa [halt,nextH,entry,h] using rank_fin m
theorem rank_code (e k : ℕ) : halt.Rank (e+2,k) (⨆ m, entry e m : O) := .lim _ (by simp [halt,kindH]) (halt_entry e k)

theorem entry_strict (e : ℕ) : StrictMono (entry e) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  unfold entry
  by_cases h : ended e m = true
  · rw [if_pos h,if_pos (ended_mono (Nat.le_succ m) h)]; exact add_lt_add_right (by exact_mod_cast Nat.lt_succ_self m) _
  · rw [if_neg h]
    split_ifs
    · exact (natCast_lt_omega0 m).trans_le le_self_add
    · exact_mod_cast Nat.lt_succ_self m
theorem sup_run {e : ℕ} (h : ¬ ∃ m, ended e m = true) : ⨆ m, entry e m = ω := by
  rw [← sup_nat]; exact congrArg _ (funext fun m => if_neg fun k => h ⟨m,k⟩)
theorem sup_ended {e : ℕ} (h : ∃ m, ended e m = true) : ⨆ m, entry e m = ω+ω := by
  obtain ⟨k,h⟩ := h
  apply le_antisymm
  · refine Ordinal.iSup_le fun m => ?_
    unfold entry
    split_ifs
    · exact add_le_add le_rfl (natCast_lt_omega0 m).le
    · exact (natCast_lt_omega0 m).le.trans le_self_add
  · refine (Ordinal.isNormal_add_right ω).le_iff_forall_le isSuccLimit_omega0 |>.mpr fun c hc => ?_
    obtain ⟨n,rfl⟩ := lt_omega0.mp hc
    have e' := Ordinal.le_iSup (entry e) (max n k)
    refine le_trans ?_ e'
    rw [entry,if_pos (ended_mono (le_max_right n k) h)]
    exact add_le_add le_rfl (by exact_mod_cast le_max_left n k)

/-- Every element has a rank ≤ ω·2. -/
theorem halt_ranked : ∀ p : ℕ × ℕ, ∃ r : O, r ≤ ω+ω ∧ halt.Rank p r
  | (0,n) => ⟨_,(natCast_lt_omega0 n).le.trans le_self_add,rank_fin n⟩
  | (1,n) => ⟨_,add_le_add le_rfl (natCast_lt_omega0 n).le,rank_omega n⟩
  | (e+2,k) => ⟨_,by
      by_cases h : ∃ m, ended e m = true
      · exact (sup_ended h).le
      · exact (sup_run h).le.trans le_self_add,rank_code e k⟩

theorem halt_strict : halt.Strict := by
  rintro ⟨i,n⟩ f c h
  match i with
  | 0 => cases n <;> simp [halt,kindH] at c
  | 1 =>
    cases n with
    | succ n => simp [halt,kindH] at c
    | zero =>
      have e : f = fun m : ℕ => (m : O) := funext fun m => (h m).unique (by simpa [halt,nextH] using rank_fin m)
      rw [e]; exact Nat.strictMono_cast
  | e+2 => rw [show f = entry e from funext fun m => (h m).unique (halt_entry e n m)]; exact entry_strict e

theorem step_down (i n : ℕ) (hi : i ≤ 1) : halt.Call (i,n+1) (i,n) := by
  have k : halt.kind (i,n+1) = .successor := by simp [halt,kindH,hi]
  have n : halt.next (i,n+1) 0 = (i,n) := by simp [halt,nextH,hi]
  rw [Calls.Call,k,n]; simp
theorem halt_nested : halt.Nested := by
  have fin (m : ℕ) : Relation.ReflTransGen halt.Call (0,m+1) (0,m) := .single (step_down 0 m (by omega))
  rintro ⟨i,n⟩ c m
  match i with
  | 0 => cases n <;> simp [halt,kindH] at c
  | 1 =>
    cases n with
    | succ n => simp [halt,kindH] at c
    | zero => simpa [halt,nextH] using fin m
  | e+2 =>
    by_cases h : ended e m = true
    · simpa [halt,nextH,h,ended_mono (Nat.le_succ m) h] using Relation.ReflTransGen.single (step_down 1 m le_rfl)
    by_cases k : ended e (m+1) = true
    · have down : ∀ j : ℕ, Relation.ReflTransGen halt.Call (1,j) (1,0) := fun j => by
        induction j with
        | zero => exact .refl
        | succ j ih => exact .head (step_down 1 j le_rfl) ih
      have last : halt.Call (1,0) (0,m) := by
        have k : halt.kind (1,0) = .limit := by simp [halt,kindH]
        simp only [Calls.Call,if_pos k]; exact ⟨m,by simp [halt,nextH]⟩
      simpa [halt,nextH,h,k] using (down (m+1)).tail last
    · simpa [halt,nextH,h,k] using fin m

/-! ## No program -/

/-- **From the calls alone the rank cannot be named**, not even for one fixed system with ranks ≤ ω·2. The names are arbitrary; it is only asked that a program tells the names of ω from those of ω·2. -/
theorem no_program (N : ι → O → Prop) {g : ι →. Bool} (hg : Partrec g) (h1 : ∀ i, N i ω → false ∈ g i) (h2 : ∀ i, N i (ω+ω) → true ∈ g i) :
    ¬ ∃ f : ℕ × ℕ →. ι, Partrec f ∧ ∀ p r, halt.Rank p r → ∃ i ∈ f p, N i r := by
  classical
  rintro ⟨f,cf,hf⟩
  have c : Partrec fun e : Code => (f (Encodable.encode e+2,0)).bind g := by
    have k : Computable fun e : Code => ((Encodable.encode e+2,0) : ℕ × ℕ) := Computable.pair ((Primrec.nat_add.comp Primrec.encode (Primrec.const 2)).to_comp) (.const 0)
    exact (cf.comp k).bind (hg.comp Computable.snd).to₂
  refine ComputablePred.halting_problem 0 ⟨fun e => Classical.dec _,Partrec.of_eq_tot c fun e => ?_⟩
  have out : (∃ m, ended (Encodable.encode e) m = true) ↔ (e.eval 0).Dom := by rw [ended_iff,Denumerable.ofNat_encode]
  obtain ⟨i,m,n⟩ := hf _ _ (rank_code (Encodable.encode e) 0)
  by_cases h : (e.eval 0).Dom
  · rw [decide_eq_true h]
    exact Part.mem_bind m (h2 i (sup_ended (out.mpr h) ▸ n))
  · rw [decide_eq_false h]
    exact Part.mem_bind m (h1 i (sup_run (fun k => h (out.mp k)) ▸ n))

/-- The names of all entries are found by a program, and from some place on they follow one of two patterns. So this is not enough for the supremum. -/
theorem halt_patterns (e : ℕ) : (∀ m, entry e m = m) ∨ ∃ n, ∀ m, n ≤ m → entry e m = ω+m := by
  by_cases h : ∃ m, ended e m = true
  · obtain ⟨n,h⟩ := h
    exact .inr ⟨n,fun m l => if_pos (ended_mono l h)⟩
  · exact .inl fun m => if_neg fun k => h ⟨m,k⟩

/-! ## What suffices: one step at the limits -/

variable {N : ι → O → Prop} {K : α → Prop}

/-- A set of elements that is closed under calls. -/
def Calls.Closed (S : Calls α) (K : α → Prop) : Prop := ∀ x y, K x → S.Call x y → K y
theorem Calls.closed_all (S : Calls α) : S.Closed fun _ => True := fun _ _ _ _ => trivial

/-- One program for the step at the limits in K with rank below B: from the element and a name of the rank of the entry at place `at' x` it finds a name of the rank. -/
def Step (S : Calls α) (K : α → Prop) (N : ι → O → Prop) (B : O) (at' : α → ℕ) (F : α × ι →. ι) : Prop :=
  ∀ x r a i, K x → S.kind x = .limit → S.Rank x r → r < B → S.Rank (S.next x (at' x)) a → N i a → ∃ j ∈ F (x,i), N j r

/-- The call that the program follows. -/
def Calls.down (S : Calls α) (at' : α → ℕ) (x : α) : α := S.next x (if S.kind x = .limit then at' x else 0)
theorem iter_comp {f : α → α} (h : Computable f) : Computable fun p : α × ℕ => f^[p.2] p.1 :=
  (Computable.nat_rec (f := fun p : α × ℕ => p.2) (g := fun p => p.1) (h := fun _ q => f q.2) .snd .fst (h.comp (Computable.snd.comp .snd)).to₂).of_eq fun p => by
    induction p.2 with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',← ih]
theorem down_comp {at' : α → ℕ} (h : Computable at') : Computable (S.down at') := by
  have k : Computable fun x => decide (S.kind x = .limit) := (Primrec.eq.comp Primrec.id (Primrec.const Case.limit)).decide.to_comp.comp S.kind_comp
  refine S.next_comp.comp .id ((Computable.cond k h (.const 0)).of_eq fun x => ?_)
  simp only [Bool.cond_eq_ite,decide_eq_true_eq]
theorem down_rank {at' : α → ℕ} (h : S.Rank x r) (l : r < B) (z : S.kind x ≠ .zero) : ∃ a < B, S.Rank (S.down at' x) a := by
  cases h with
  | zero c => exact absurd c z
  | del c h => exact ⟨_,l,by simpa [Calls.down,c] using h⟩
  | succ c h => exact ⟨_,(lt_add_one _).trans l,by simpa [Calls.down,c] using h⟩
  | trans c h => exact ⟨_,l,by simpa [Calls.down,c] using h⟩
  | lim f c h => exact ⟨_,(Ordinal.le_iSup f (at' x)).trans_lt l,by simpa [Calls.down,c] using h (at' x)⟩
theorem down_call {at' : α → ℕ} (z : S.kind x ≠ .zero) : S.Call x (S.down at' x) := by
  unfold Calls.Call Calls.down
  split_ifs with c
  · exact ⟨_,rfl⟩
  · exact ⟨z,rfl⟩
theorem down_ends {at' : α → ℕ} (h : S.Rank x r) : ∃ n, S.kind ((S.down at')^[n] x) = .zero := by
  have go : ∀ {x y : α}, S.down at' x = y → (∃ n, S.kind ((S.down at')^[n] y) = .zero) → ∃ n, S.kind ((S.down at')^[n] x) = .zero := fun e ⟨n,h⟩ => ⟨n+1,by rw [Function.iterate_succ_apply,e]; exact h⟩
  induction h with
  | zero c => exact ⟨0,c⟩
  | del c _ ih => exact go (by simp [Calls.down,c]) ih
  | succ c _ ih => exact go (by simp [Calls.down,c]) ih
  | trans c _ ih => exact go (by simp [Calls.down,c]) ih
  | @lim z f c _ ih => exact go (y := S.next z (at' z)) (by simp [Calls.down,c]) (ih _)

/-- **One program for the step at the limits is enough**: then one program names the ranks of all elements of K with a rank below B. -/
theorem names_of_step (cK : S.Closed K) {at' : α → ℕ} (ca : Computable at') {F : α × ι →. ι} (cF : Partrec F) {o : ι} (ho : N o 0) {s : ι → ι} (cs : Computable s) (hs : ∀ i a, N i a → N (s i) (a+1))
    (st : Step S K N B at' F) : ∃ f : α →. ι, Partrec f ∧ ∀ x r, K x → S.Rank x r → r < B → ∃ i ∈ f x, N i r := by
  -- one step back
  let one : α × ι →. ι := fun q => cond (decide (S.kind q.1 = .limit)) (F q) (Part.some (cond (decide (S.kind q.1 = .successor)) (s q.2) q.2))
  have dec (c : Case) : Computable fun q : α × ι => decide (S.kind q.1 = c) :=
    (Primrec.eq.comp Primrec.id (Primrec.const c)).decide.to_comp.comp (S.kind_comp.comp .fst)
  have c1 : Partrec one := Partrec.cond (dec _) cF (Computable.cond (dec _) (cs.comp .snd) .snd)
  have h1 : ∀ x r a i, K x → S.kind x ≠ .zero → S.Rank x r → r < B → S.Rank (S.down at' x) a → N i a → ∃ j ∈ one (x,i), N j r := by
    intro x r a i kx z h l d n
    cases h with
    | zero c => exact absurd c z
    | lim f c h =>
      have d' : S.Rank (S.next x (at' x)) a := by simpa [Calls.down,c] using d
      simpa [one,c] using st x _ a i kx c (.lim f c h) l d' n
    | del c h => simpa [one,c] using d.unique (by simpa [Calls.down,c] using h) ▸ n
    | trans c h => simpa [one,c] using d.unique (by simpa [Calls.down,c] using h) ▸ n
    | succ c h =>
      have e := d.unique (by simpa [Calls.down,c] using h)
      simpa [one,c] using hs i _ (e ▸ n)
  let it : α × ℕ → α := fun p => (S.down at')^[p.2] p.1
  have ci : Computable it := iter_comp (down_comp ca)
  let last : α →. ℕ := fun x => Nat.rfind fun n => Part.some (decide (S.kind (it (x,n)) = .zero))
  have cl : Partrec last := by
    have k : Computable fun p : α × ℕ => decide (S.kind (it p) = .zero) := (Primrec.eq.comp Primrec.id (Primrec.const Case.zero)).decide.to_comp.comp (S.kind_comp.comp ci)
    exact Partrec.rfind (p := fun x n => Part.some (decide (S.kind (it (x,n)) = .zero))) k.partrec
  let back : α × ℕ → ℕ → Part ι := fun p k => k.rec (Part.some o) fun k v => v.bind fun i => one (it (p.1,p.2-(k+1)),i)
  have cb : Partrec fun p : α × ℕ => back p p.2 := by
    refine Partrec.nat_rec (f := fun p : α × ℕ => p.2) (g := fun _ => Part.some o) (h := fun p q => one (it (p.1,p.2-(q.1+1)),q.2)) .snd (Computable.const o).partrec ?_
    have k : Computable fun q : (α × ℕ) × ℕ × ι => q.1.2-(q.2.1+1) := (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).to_comp
    exact c1.comp (Computable.pair (ci.comp (Computable.pair (Computable.fst.comp .fst) k)) (Computable.snd.comp .snd))
  refine ⟨fun x => (last x).bind fun n => back (x,n) n,cl.bind cb.to₂,fun x r kx h l => ?_⟩
  obtain ⟨n,hn⟩ : ∃ n, n ∈ last x := by
    refine Part.dom_iff_mem.mp (Nat.rfind_dom.mpr ?_)
    obtain ⟨n,hn⟩ := down_ends (at' := at') h
    exact ⟨n,by simpa [it] using hn,fun _ => trivial⟩
  have zn : S.kind (it (x,n)) = .zero := by simpa using Nat.rfind_spec hn
  have nz : ∀ m < n, S.kind (it (x,m)) ≠ .zero := fun m l => by simpa using Nat.rfind_min hn l
  have ranks : ∀ m ≤ n, ∃ a < B, K (it (x,m)) ∧ S.Rank (it (x,m)) a := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨r,l,kx,h⟩
    | succ m ih =>
      intro l
      obtain ⟨a,b,u,q⟩ := ih (by omega)
      have e : it (x,m+1) = S.down at' (it (x,m)) := Function.iterate_succ_apply' ..
      rw [e]
      obtain ⟨c,d,v⟩ := down_rank (at' := at') q b (nz m (by omega))
      exact ⟨c,d,cK _ _ u (down_call (nz m (by omega))),v⟩
  have main : ∀ k ≤ n, ∀ a, S.Rank (it (x,n-k)) a → ∃ i ∈ back (x,n) k, N i a := by
    intro k
    induction k with
    | zero =>
      intro _ a q
      exact ⟨o,Part.mem_some _,q.unique (.zero zn) ▸ ho⟩
    | succ k ih =>
      intro lk a q
      have e : it (x,n-k) = S.down at' (it (x,n-(k+1))) := by
        rw [show n-k = n-(k+1)+1 by omega]; exact Function.iterate_succ_apply' ..
      obtain ⟨a',b',u',q'⟩ := ranks (n-(k+1)) (by omega)
      obtain rfl := q'.unique q
      obtain ⟨b,_,_,p⟩ := ranks (n-k) (by omega)
      obtain ⟨i,mi,ni⟩ := ih (by omega) b p
      obtain ⟨j,mj,nj⟩ := h1 _ _ b i u' (nz _ (by omega)) q b' (e ▸ p) ni
      exact ⟨j,Part.mem_bind mi mj,nj⟩
  obtain ⟨i,m,k⟩ := main n le_rfl r (by simpa [it] using h)
  exact ⟨i,Part.mem_bind hn m,k⟩

/-- **Patterns.** `g p m` is the name of entry m in the pattern p, `s p` a name of its supremum. If from the computable place `at' x` on the entries of each limit x follow some pattern, and two patterns whose names at this place name the same ordinal
have the same supremum, one program names all ranks below B. `eqv` compares names. -/
theorem names_of_patterns (cK : S.Closed K) {at' : α → ℕ} (ca : Computable at') {g : ℕ × ℕ → ι} (cg : Computable g) {t : ℕ → ι} (ct : Computable t) {eqv : ι × ι → Bool} (ce : Computable eqv)
    (he : ∀ i j a b, N i a → N j b → (eqv (i,j) = true ↔ a = b)) {o : ι} (ho : N o 0) {s : ι → ι} (cs : Computable s) (hs : ∀ i a, N i a → N (s i) (a+1))
    (all : ∀ p m, ∃ a, N (g (p,m)) a)
    (pat : ∀ x r, K x → S.kind x = .limit → S.Rank x r → r < B → ∃ p, N (t p) r ∧ ∀ m, at' x ≤ m → ∀ a, S.Rank (S.next x m) a → N (g (p,m)) a)
    (sep : ∀ x r, K x → S.kind x = .limit → S.Rank x r → r < B → ∀ p q a, N (g (p,at' x)) a → N (g (q,at' x)) a → N (t p) r → N (t q) r) :
    ∃ f : α →. ι, Partrec f ∧ ∀ x r, K x → S.Rank x r → r < B → ∃ i ∈ f x, N i r := by
  let F : α × ι →. ι := fun q => (Nat.rfind fun p => Part.some (eqv (g (p,at' q.1),q.2))).map t
  have cF : Partrec F := by
    have k : Computable fun q : (α × ι) × ℕ => eqv (g (q.2,at' q.1.1),q.1.2) :=
      ce.comp (Computable.pair (cg.comp (Computable.pair .snd (ca.comp (Computable.fst.comp .fst)))) (Computable.snd.comp .fst))
    exact (Partrec.rfind (p := fun (q : α × ι) p => Part.some (eqv (g (p,at' q.1),q.2))) k.partrec).map (ct.comp .snd).to₂
  refine names_of_step cK (at' := at') ca cF ho cs hs fun x r a i kx c h l e n => ?_
  obtain ⟨p,tp,q⟩ := pat x r kx c h l
  have np := q _ le_rfl a e
  obtain ⟨k,hk⟩ : ∃ k, k ∈ Nat.rfind fun p => Part.some (eqv (g (p,at' x),i)) :=
    Part.dom_iff_mem.mp (Nat.rfind_dom.mpr ⟨p,by simpa using ((he _ _ _ _ np n).mpr rfl).symm,fun _ => trivial⟩)
  have ek : eqv (g (k,at' x),i) = true := by simpa using Nat.rfind_spec hk
  obtain ⟨b,nk⟩ := all k (at' x)
  obtain rfl := (he _ _ _ _ nk n).mp ek
  exact ⟨t k,Part.mem_map t hk,sep x r kx c h l p k _ np nk tp⟩

/-- **Below ω·2 a program exists**, for every system whose limits have limit ranks. -/
theorem names_below (cK : S.Closed K) (lim : ∀ x r, K x → S.kind x = .limit → S.Rank x r → Order.IsSuccLimit r) {o w : ι} (ho : N o 0) (hw : N w ω) {s : ι → ι} (cs : Computable s) (hs : ∀ i a, N i a → N (s i) (a+1)) :
    ∃ f : α →. ι, Partrec f ∧ ∀ x r, K x → S.Rank x r → r < ω+ω → ∃ i ∈ f x, N i r := by
  refine names_of_step cK (at' := fun _ => 0) (.const 0) (F := fun _ => Part.some w) (Computable.const w).partrec ho cs hs fun x r a i kx c h l _ _ => ⟨w,Part.mem_some _,?_⟩
  have k := lim x r kx c h
  have e : r = ω := by
    refine le_antisymm (not_lt.mp fun q => ?_) (omega0_le_of_isSuccLimit k)
    obtain ⟨d,rfl⟩ := exists_add_of_le q.le
    obtain ⟨n,rfl⟩ := lt_omega0.mp (lt_of_add_lt_add_left l)
    cases n with
    | zero => simp at q
    | succ n => rw [Nat.cast_succ,← add_assoc] at k; exact absurd k (Order.not_isSuccLimit_succ (ω+(n:O)))
  exact e ▸ hw

#print axioms no_program
#print axioms halt_ranked
#print axioms halt_strict
#print axioms halt_nested
#print axioms names_of_step
#print axioms names_of_patterns
#print axioms names_below
end LogicUnity.CrossRepo.RoadCrossRoot.CallsOnly
