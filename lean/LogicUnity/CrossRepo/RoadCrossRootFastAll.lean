import LogicUnity.CrossRepo.RoadCrossRootFastLeafs

/-!
# CROSS-ROOT: the reader with a memory in every part

`readD' U`: the program `readM` with leaf readers that keep a table for the exponent of a block (`leafE`, `blockE`). `readD'_eq`: it is `descT`.
`totalE U`: its calls and the calls of all its leaf readings, one for every tape in the two tables. `totalE_calls`: a polynomial bound.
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

/-! ## Tables as lists -/

section
variable {β κ ν : Type}
def Tri.all : Tri β → List β
  | .lf l => l
  | .nd a b => a.all ++ b.all

theorem Tri.all_new (x : β) : ∀ d c : ℕ, (Tri.new x d c).all = [x]
  | 0, _ => rfl
  | d+1, c => by
    rw [Tri.new]
    split
    · rw [Tri.all,Tri.all_new x d]; rfl
    · rw [Tri.all,Tri.all_new x d]; rfl

theorem Tri.all_put (x : β) : ∀ (t : Tri β) (d c : ℕ), (t.put x d c).all.Perm (x :: t.all)
  | .lf [], d, c => by rw [Tri.put,Tri.all_new]; exact .refl _
  | .lf (_::_), _, _ => .refl _
  | .nd a b, d, c => by
    rw [Tri.put]
    split
    · exact (Tri.all_put x a _ _).append_right _
    · exact ((Tri.all_put x b _ _).append_left _).trans List.perm_middle

/-- The cost of the places of a table. -/
def Tab.cost (f : κ → ℕ) (t : Tab κ ν) : ℕ := ((Tri.all t).map fun x => f x.1).sum
theorem Tab.cost_add [Code κ] (f : κ → ℕ) (t : Tab κ ν) (k : κ) (v : ν) : (t.add k v).cost f = f k + t.cost f := by
  unfold Tab.cost Tab.add
  rw [((Tri.all_put (k,v) t _ _).map fun x => f x.1).sum_eq,List.map_cons,List.sum_cons]
end

/-! ## What a program keeps -/

/-- `J` is kept by a call, by any change of the tables of words, and by an entry for a tape with at most `L` rows. -/
structure MemKeeps (L : ℕ) (J : Mem → Prop) : Prop where
  tick : ∀ {s : Mem}, J s → J {s with tk := s.tk+1}
  word : ∀ {s : Mem} (a b c), J s → J {s with wd := a, ra := b, rt := c}
  addS : ∀ {s : Mem} {X : Pat} (v), X.length ≤ L → J s → J {s with sm := s.sm.add X v, tk := s.tk+1}
  addR : ∀ {s : Mem} {X : Pat} (v), X.length ≤ L → J s → J {s with rd := s.rd.add X v, tk := s.tk+1}

variable {L : ℕ} {J : Mem → Prop} {α β ν : Type}

def Pres (J : Mem → Prop) (m : PM α) (P : α → Prop) : Prop := ∀ s, J s → P (m s).1 ∧ J (m s).2
/-- No statement on the value. -/
abbrev Any : α → Prop := fun _ => True

section
variable {P : α → Prop} {Q : β → Prop}
theorem Pres.ret {a : α} (h : P a) : Pres J (ret a) P := fun _ i => ⟨h,i⟩
theorem Pres.any {m : PM α} (h : Pres J m P) : Pres J m Any := fun s i => ⟨trivial,(h s i).2⟩
theorem Pres.next {m : PM α} {f : α → PM β} (h : Pres J m P) (k : ∀ a, P a → Pres J (f a) Q) : Pres J (m.next f) Q := fun s i =>
  k _ (h s i).1 _ (h s i).2
theorem Pres.bnd {m : PM (Option α)} {R : Option α → Prop} {f : α → PM (Option β)} {Q : Option β → Prop} (h : Pres J m R)
    (k : ∀ a, R (some a) → Pres J (f a) Q) (n : Q none) : Pres J (m.bnd f) Q := h.next fun r hr => by
  cases r with
  | none => exact .ret n
  | some a => exact k a hr
theorem Pres.els {m : PM (Option α)} {f : Unit → PM (Option α)} {R : Option α → Prop} (h : Pres J m R) (k : Pres J (f ()) R) :
    Pres J (m.els f) R := h.next fun r hr => by
  cases r with
  | none => exact k
  | some a => exact .ret hr
theorem Pres.sel {m : PM (Option α)} {f : α → PM (List β)} (h : Pres J m Any) (k : ∀ a, Pres J (f a) Any) : Pres J (m.sel f) Any := h.next fun r _ => by
  cases r with
  | none => exact .ret trivial
  | some a => exact k a
theorem Pres.fst1 {f : α → PM (Option β)} {R : Option β → Prop} (n : R none) : ∀ (l : List α), (∀ x ∈ l, Pres J (f x) R) → Pres J (fst1 f l) R
  | [], _ => .ret n
  | x::l, h => (h x List.mem_cons_self).els (Pres.fst1 n l fun y m => h y (List.mem_cons_of_mem _ m))
theorem Pres.allL {f : α → PM (List β)} {p : β → Prop} : ∀ (l : List α), (∀ x ∈ l, Pres J (f x) (∀ y ∈ ·, p y)) → Pres J (allL f l) (∀ y ∈ ·, p y)
  | [], _ => .ret (fun _ m => by cases m)
  | x::l, h => (h x List.mem_cons_self).next fun a ha => (Pres.allL l fun y m => h y (List.mem_cons_of_mem _ m)).next fun b hb =>
      .ret fun y m => (List.mem_append.mp m).elim (ha y) (hb y)
theorem Pres.allA {f : α → PM (List β)} (l : List α) (h : ∀ x ∈ l, Pres J (f x) Any) : Pres J (Gen.allL f l) Any :=
  (Pres.allL (p:=fun _ => True) l fun x m s i => ⟨fun _ _ => trivial,(h x m s i).2⟩).any
theorem Pres.ite {p : Prop} [Decidable p] {m m' : PM α} (h : p → Pres J m P) (h' : ¬ p → Pres J m' P) : Pres J (if p then m else m') P := by
  split
  · exact h ‹_›
  · exact h' ‹_›
end

section
variable (K : MemKeeps L J) {lf : Pat → Option Desc} {sm : Pat → Option NONote} {S X : Pat} {j : ℕ}
include K

theorem st_memo {look : Mem → Option ν} {add : ν → Mem → Mem} {m : Unit → PM ν} (h : Pres J (m ()) Any)
    (a : ∀ v s, J s → J (add v {s with tk := s.tk+1})) : Pres J (memo look add m) Any := fun s i => by
  unfold memo
  cases look s with
  | some v => exact ⟨trivial,K.tick i⟩
  | none => exact ⟨trivial,a _ _ (h s i).2⟩

theorem st_smM (h : X.length ≤ L) : Pres J (smM sm X) Any :=
  st_memo K (.ret trivial) fun v _ i => K.addS v h i

theorem st_fresh {m : PM ν} {P : ν → Prop} (h : Pres J m P) : Pres J (fresh m) P := fun s i =>
  have := h _ (K.word .nil .nil .nil i)
  ⟨this.1,K.word _ _ _ this.2⟩

variable {gM : Pat → PM (Option Desc)} (hg : ∀ X : Pat, X.length ≤ L → Pres J (gM X) Any)
include hg

/-- The parts of a step have at most `L` rows. -/
def Short (L : ℕ) (x : Cand) : Prop := x.2.2.2.1.length ≤ L ∧ x.2.2.2.2.length ≤ L

omit K in
theorem st_candM {R : Pat} (h : R.length ≤ L) : Pres J (candM gM j R) (fun r => ∀ x, r = some x → Short L x) := by
  have n : ∀ x : Cand, (none : Option Cand) = some x → Short L x := fun _ h => by cases h
  unfold candM
  refine .fst1 n _ fun i _ => .ite (fun _ => .fst1 n _ fun a _ => ?_) fun _ => .ret n
  cases e : stepAt j R i a with
  | none => exact .ret n
  | some y =>
    obtain ⟨P,Q⟩ := y
    unfold stepAt at e
    dsimp only at e
    split at e
    swap
    · cases e
    have e := Option.some.inj e
    simp only [Prod.mk.injEq] at e
    have lP : P.length ≤ L := by rw [← e.1,unl,List.length_map,List.length_take,List.length_drop]; omega
    have lQ : Q.length ≤ L := by rw [← e.2,unl,List.length_map,List.length_take,List.length_drop]; omega
    refine (hg P lP).bnd (fun E _ => (hg Q lQ).bnd (fun F _ => .ret ?_) n) n
    intro x hx
    obtain ⟨u,_,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨lP,lQ⟩

omit K in
theorem st_candsM (h : S.length ≤ L) : Pres J (candsM gM j S) (∀ x ∈ ·, Short L x) := by
  unfold candsM
  refine .allL _ fun t _ => (st_candM hg (by rw [List.length_drop]; omega)).next fun r hr => .ret fun x hx => hr x (Option.mem_toList.mp hx)

theorem st_atomM {D : Desc} {h : Option Pat} {k : SKey} {x : SCand} (hS : S.length ≤ L) : Pres J (atomM sm gM D h k x j S) Any := by
  have l : ∀ p d m, (unl p d (S.drop m)).length ≤ L := fun p d m => by rw [unl,List.length_map,List.length_drop]; omega
  unfold atomM
  dsimp only
  refine .ite (fun _ => .ret trivial) fun _ => .ite (fun _ => .els (.ite (fun _ => .bnd (hg _ (l _ _ _)) (fun _ _ => .ret trivial) trivial) fun _ => .ret trivial)
    (.ite (fun _ => .bnd (st_smM K (l _ _ _)) (fun _ _ => .ret trivial) trivial) fun _ => .ret trivial)) fun _ => .ret trivial
omit hg

variable {rc : Rec} (hr : ∀ (b : Bool) (h : Option Pat) (k : NKey) (j : ℕ) (S : Pat), S.length ≤ L → Pres J (rc b h k j S) Any)

omit K in
theorem st_spM {rc : Option Pat → ℕ → Pat → PM (Option Cnf)} (hr : ∀ h j (S : Pat), S.length ≤ L → Pres J (rc h j S) Any) :
    ∀ (l : List ℕ) (h : Option Pat) (j : ℕ) (R : Pat), R.length ≤ L → Pres J (spM rc l h j R) Any
  | [], _, _, _, _ => .ret trivial
  | [s], h, j, R, l => by
    rw [spM]; exact .ite (fun _ => hr _ _ _ l) fun _ => .ret trivial
  | s::s'::t, h, j, R, l => by
    rw [spM]
    refine .ite (fun _ => .fst1 trivial _ fun u _ => .bnd (hr _ _ _ (by rw [List.length_take]; omega))
      (fun _ _ => .bnd (st_spM hr (s'::t) _ _ _ (by rw [List.length_drop]; omega)) (fun _ _ => .ret trivial) trivial) trivial) fun _ => .ret trivial

variable {rec0 : Option Pat → NKey → ℕ → Pat → PM (Option Cnf)} (h0 : ∀ h k j (S : Pat), S.length ≤ L → Pres J (rec0 h k j S) Any)
  {cs : List NCand} {D : Desc}

include h0 in
theorem st_raM : ∀ (f : ℕ) (o : Option Bool) (h : Option Pat) (k : NKey) (j : ℕ) (S : Pat) (a : ℕ), S.length ≤ L → Pres J (raM rec0 cs D f o h k j S a) Any
  | 0, _, _, _, _, _, _, _ => .ret trivial
  | f+1, o, h, k, j, S, a, l => by
    have ih := st_raM f
    have t : ∀ m, (S.take m).length ≤ L := fun m => by rw [List.length_take]; omega
    have d : ∀ m, (S.drop m).length ≤ L := fun m => by rw [List.length_drop]; omega
    rw [raM]
    refine st_memo K ?_ fun v s i => K.word _ _ _ (K.tick i)
    refine Pres.next (P:=Any) (.ite (fun _ => .sel (.fst1 trivial _ fun u _ => .bnd (h0 _ _ _ _ (t _)) (fun _ _ => .bnd (h0 _ _ _ _ (d _))
      (fun _ _ => .ret trivial) trivial) trivial) fun _ => .ret trivial) fun _ => .ret trivial) fun _ _ => ?_
    refine Pres.next (P:=Any) (.allA _ fun m _ => .ite (fun _ => .ret trivial) fun _ => .allA _ fun u _ => .sel (h0 _ _ _ _ (d _)) fun _ =>
      .next (ih _ _ _ _ _ _ (t _)) fun _ _ => .ret trivial) fun _ _ => ?_
    refine Pres.next (P:=Any) (.ite (fun _ => .ret trivial) fun _ => .allA _ fun m _ => .ite (fun _ => .ret trivial) fun _ => .allA _ fun u _ =>
      .sel (h0 _ _ _ _ (t _)) fun _ => .next (ih _ _ _ _ _ _ (d _)) fun _ _ => .ret trivial) fun _ _ => ?_
    refine Pres.next (P:=Any) (.ite (fun _ => .allA _ fun x _ => .next (ih _ _ _ _ _ _ (by rw [List.length_dropLast]; omega)) fun _ _ => .ret trivial)
      fun _ => .ret trivial) fun _ _ => .ret trivial

include h0 in
theorem st_rtM : ∀ (f : ℕ) (h : Option Pat) (k : NKey) (j : ℕ) (S : Pat) (a : ℕ), S.length ≤ L → Pres J (rtM rec0 cs D f h k j S a) Any
  | 0, _, _, _, _, _, _ => .ret trivial
  | f+1, h, k, j, S, a, l => by
    have ih := st_rtM f
    have t : ∀ m, (S.take m).length ≤ L := fun m => by rw [List.length_take]; omega
    have d : ∀ m, (S.drop m).length ≤ L := fun m => by rw [List.length_drop]; omega
    have dl : S.dropLast.length ≤ L := by rw [List.length_dropLast]; omega
    rw [rtM]
    refine st_memo K ?_ fun v s i => K.word _ _ _ (K.tick i)
    refine Pres.next (P:=Any) (.allA _ fun m _ => .ite (fun _ => .ret trivial) fun _ => .allA _ fun u _ => .sel (h0 _ _ _ _ (d _)) fun _ =>
      .next (ih _ _ _ _ _ (t _)) fun _ _ => .ret trivial) fun _ _ => ?_
    refine Pres.next (P:=Any) (.ite (fun _ => .allA _ fun x _ => .next (st_raM K h0 _ _ _ _ _ _ _ dl) fun _ _ => .next (ih _ _ _ _ _ dl) fun _ _ => .ret trivial)
      fun _ => .ret trivial) fun _ _ => ?_
    refine Pres.next (P:=Any) (.allA _ fun q _ => .ite (fun _ => .allA _ fun x _ => .next (ih _ _ _ _ _ (t _)) fun _ _ => .ret trivial) fun _ => .ret trivial)
      fun _ _ => .ret trivial

include hr in
theorem st_shutM {b : Bool} {h : Option Pat} {k : NKey} (l : S.length ≤ L) : Pres J (shutM sm rc cs D b h k j S) Any := by
  have t : ∀ m, (S.take m).length ≤ L := fun m => by rw [List.length_take]; omega
  have w : ∀ X : Pat, X.length ≤ S.length → X.length ≤ L := fun X h => h.trans l
  have hw := fun b h k j X q => hr b h k j X (w X q)
  have hf : ∀ (x : NCand) (c : Cnf) (f : NONote), Pres J (ret (shutC D k.2 x.1.key f c)) Any := fun _ _ _ => .ret trivial
  unfold shutM
  dsimp only
  refine .fst1 trivial _ fun x _ => .ite (fun _ => .ret trivial) fun _ => ?_
  refine .els (.ite (fun _ => .bnd (hw _ _ _ _ _ (by rw [List.length_dropLast]; omega)) (fun _ _ => hf _ _ _) trivial) fun _ => .ret trivial) ?_
  refine .els (.ite (fun _ => .els (.ite (fun _ => .bnd (hw _ _ _ _ _ (by simp only [List.length_dropLast]; omega)) (fun _ _ => hf _ _ _) trivial) fun _ => .ret trivial)
    (.fst1 trivial _ fun q _ => .ite (fun _ => .fst1 trivial _ fun u _ => .bnd (hw _ _ _ _ _ (by simp only [List.length_take,List.length_dropLast]; omega))
      (fun _ _ => .bnd (hw _ _ _ _ _ (by simp only [List.length_drop,List.length_dropLast]; omega)) (fun _ _ => hf _ _ _) trivial) trivial) fun _ => .ret trivial))
    fun _ => .ret trivial) ?_
  refine .els (.fst1 trivial _ fun m _ => .bnd (hr _ _ _ _ _ (t _)) (fun _ _ => .bnd (st_smM K (by rw [unl,List.length_map,List.length_drop]; omega))
    (fun _ _ => .ite (fun _ => .ret trivial) fun _ => hf _ _ _) trivial) trivial) ?_
  refine .els (.fst1 trivial _ fun q _ => .fst1 trivial _ fun p _ => .ite (fun _ => .fst1 trivial _ fun _ _ => .fst1 trivial _ fun _ _ =>
    .bnd (hw _ _ _ _ _ (by simp only [List.length_take,List.length_dropLast]; omega)) (fun _ _ =>
      .bnd (hw _ _ _ _ _ (by simp only [List.length_take,List.length_drop,List.length_dropLast]; omega)) (fun _ _ =>
        .bnd (hw _ _ _ _ _ (by simp only [List.length_drop,List.length_dropLast]; omega)) (fun _ _ => hf _ _ _) trivial) trivial) trivial) fun _ => .ret trivial) ?_
  refine .els (.fst1 trivial _ fun q _ => .bnd (st_spM (fun _ _ _ h => hr _ _ _ _ _ h) _ _ _ _ (t _)) (fun _ _ => hf _ _ _) trivial) ?_
  exact .fst1 trivial _ fun q _ => .next (st_rtM K (fun _ _ _ _ h => hr _ _ _ _ _ h) _ _ _ _ _ _ (t _)) fun _ _ => .ret trivial

include hg in
theorem st_wordM : ∀ (f : ℕ) (b : Bool) (h : Option Pat) (k : NKey) (j : ℕ) (S : Pat), S.length ≤ L → Pres J (wordM sm gM cs D f b h k j S) Any
  | 0, _, _, _, _, _, _ => .ret trivial
  | f+1, b, h, k, j, S, l => by
    have ih := st_wordM f
    rw [wordM]
    refine .ite (fun _ => .ret trivial) fun _ => st_memo K ?_ fun v s i => K.word _ _ _ (K.tick i)
    refine .els (.fst1 trivial _ fun x _ => .ite (fun _ => .ret trivial) fun _ => st_atomM K hg l) (.els (st_shutM K ih l) ?_)
    exact .fst1 trivial _ fun m _ => .ite (fun _ => .ret trivial) fun _ => .fst1 trivial _ fun u _ =>
      .bnd (ih _ _ _ _ _ (by rw [List.length_take]; omega)) (fun _ _ => .bnd (ih _ _ _ _ _ (by rw [List.length_drop]; omega)) (fun _ _ => .ret trivial) trivial) trivial

omit K in
theorem bounds_short {c : List Cand} (hc : ∀ x ∈ c, Short L x) (l : S.length ≤ L) (h : X ∈ bounds c j S) : X.length ≤ L := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp h with rfl|h
    · exact (hc x hx).1
    · obtain rfl := List.mem_singleton.mp h; exact (hc x hx).2
  · obtain ⟨t,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨m,_,h⟩ := List.mem_filterMap.mp h
    unfold lettAt at h
    dsimp only at h
    split at h
    · rw [← Option.some.inj h,unl,List.length_map,List.length_take,List.length_drop,List.length_drop]; omega
    · cases h

include hg in
theorem st_rowM {o : Op} (l : S.length ≤ L) : Pres J (rowM sm gM o D j S) Any := by
  unfold rowM
  refine (st_candsM hg l).next fun c hc => ?_
  dsimp only
  refine .els (st_fresh K (.fst1 trivial _ fun x _ => .bnd (st_wordM K hg _ _ _ _ _ _ l) (fun _ _ => .ret trivial) trivial)) ?_
  refine .fst1 trivial _ fun X hX => .bnd (hg X (bounds_short (fun x hx => hc x (once_sub _ _ _ hx)) l (List.mem_eraseDups.mp hX))) (fun E _ => ?_) trivial
  cases asExpr E with
  | none => exact .ret trivial
  | some v =>
    exact .ite (fun _ => st_fresh K (.fst1 trivial _ fun x _ => .bnd (.ite (fun _ => st_shutM K (st_wordM K hg _) l) fun _ => st_wordM K hg _ _ _ _ _ _ l)
      (fun _ _ => .ret trivial) trivial)) fun _ => .ret trivial

theorem st_readM : ∀ (k : ℕ) (U : Pat), U.length ≤ L → Pres J (readM lf sm k U) Any
  | 0, _, _ => .ret trivial
  | k+1, U, l => by
    have ih := st_readM k
    have t : ∀ m, (U.take m).length ≤ L := fun m => by rw [List.length_take]; omega
    rw [readM]
    refine st_memo K ?_ fun v s i => K.addR v l i
    refine .els (.ret trivial) (.els (.ret trivial) (.els (.ite (fun _ => .bnd (ih _ (t _)) (fun _ _ => .ret trivial) trivial) fun _ => .ret trivial) ?_))
    refine .fst1 trivial _ fun m _ => .bnd (ih _ (t _)) (fun D _ => .fst1 trivial _ fun o _ => ?_) trivial
    cases e : cutOp o m U with
    | none => exact .ret trivial
    | some S =>
      refine st_rowM K ih ?_
      have hS : S <+: U.drop m := by
        unfold cutOp at e
        split at e
        · obtain rfl := Option.some.inj e
          cases o with
          | opn => exact List.prefix_rfl
          | cls => exact List.dropLast_prefix _
          | inn => exact (List.dropLast_prefix _).trans (List.dropLast_prefix _)
        · cases e
      have := hS.length_le
      rw [List.length_drop] at this
      omega
end

/-! ## The reader -/

def runE (U : Pat) : Option Desc × Mem := readM (leafE (budget U)) (blockE (budget U)) (U.length+1) U .start
theorem runE_run (U : Pat) : runE U = runT U := by rw [runE,runT,leafE_eq,blockE_eq]

/-- The reader with a memory in every part. -/
def readD' (U : Pat) : Option Desc := (runE U).1

/-- **`readD'` is `descT`, on every tape.** -/
theorem readD'_eq (U : Pat) : readD' U = descT U := by rw [readD',runE_run]; exact readD_eq U

/-- The calls of one leaf reading, and one more for the reading. -/
def leafCost (n : ℕ) (X : Pat) : ℕ := (expoP n X).2.tk+1

/-- All calls: those of the reader, and those of the leaf readings, one for every tape in the table of tapes and in the table of blocks. -/
def totalE (U : Pat) : ℕ := let s := (runE U).2; s.tk + s.rd.cost (leafCost (budget U)) + s.sm.cost (leafCost (budget U))

theorem keeps_cost {f : Pat → ℕ} {L C : ℕ} (h : ∀ X : Pat, X.length ≤ L → f X ≤ C) :
    MemKeeps L fun s => s.rd.cost f + s.sm.cost f ≤ C*s.tk where
  tick := fun {s} i => i.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  word := fun _ _ _ i => i
  addS := fun {s X} v l i => by
    have := h X l
    show s.rd.cost f+Tab.cost f (s.sm.add X v) ≤ C*(s.tk+1)
    rw [Tab.cost_add,Nat.mul_succ]; omega
  addR := fun {s X} v l i => by
    have := h X l
    show Tab.cost f (s.rd.add X v)+s.sm.cost f ≤ C*(s.tk+1)
    rw [Tab.cost_add,Nat.mul_succ]; omega

/-- **A polynomial bound on all calls**, leaf readings included. -/
theorem totalE_calls (U : Pat) : totalE U ≤ 508805*(U.length+3)^21 := by
  have hC : ∀ X : Pat, X.length ≤ U.length → leafCost (budget U) X ≤ 54*(U.length+3)^7 := fun X l => by
    have a := expoP_calls (budget U) X
    have b := Nat.pow_le_pow_left (Nat.add_le_add_right l 3) 7
    have c := Nat.pow_pos (n:=7) (show 0 < U.length+3 by omega)
    unfold leafCost
    omega
  have i0 : Mem.start.rd.cost (leafCost (budget U)) + Mem.start.sm.cost (leafCost (budget U)) ≤ 54*(U.length+3)^7*Mem.start.tk := Nat.zero_le _
  have k := (st_readM (keeps_cost hC) (lf:=leafE (budget U)) (sm:=blockE (budget U)) (U.length+1) U le_rfl .start i0).2
  have c : (runE U).2.tk ≤ 9251*(U.length+1)^14 := by rw [runE_run]; exact readD_calls U
  change (runE U).2.rd.cost _+(runE U).2.sm.cost _ ≤ 54*(U.length+3)^7*(runE U).2.tk at k
  have p := Nat.pow_le_pow_left (show U.length+1 ≤ U.length+3 by omega) 14
  unfold totalE
  dsimp only
  generalize (runE U).2 = s at *
  have N0 : 0 < U.length+3 := by omega
  generalize U.length+3 = N at *
  have c' : s.tk ≤ 9251*N^14 := c.trans (Nat.mul_le_mul_left _ p)
  have m := Nat.mul_le_mul_left (54*N^7) c'
  have e : 54*N^7*(9251*N^14) = 499554*N^21 := by ring
  have q := powr N0 (show 14 ≤ 21 by omega)
  omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readD'_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.totalE_calls
