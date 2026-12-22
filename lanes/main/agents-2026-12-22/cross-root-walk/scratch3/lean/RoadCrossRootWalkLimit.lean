import LogicUnity.CrossRepo.RoadCrossRootWalkCompile
import LogicUnity.CrossRepo.RoadCrossRootIncSame

/-!
# CROSS-ROOT: a limit clause that runs

`sameG` (the clause for closing rows over a Mixed base with the same head, sibling lane) as
a runnable copy with a name with cuts as output.

* `writeSmallR`, `writeSmall_specR`: the sum writer with digits below the seed, on the copies
  of round 2. `atRootR`: the navigator as a trial. `nameHeadR`, `nameHead_hitsR`: the
  compiler on heads with such sums, ending in the navigator in place of the scan `atRoot`.
* `sameGR`: the clause. `LimitLawOnC`: soundness on every target and halting on a class, for
  programs with names with cuts as output. **`sameGR_law : LimitLawOnC SameG sameGR`**,
  `sameGR_names`. The class `SameG` is the sibling lane's, unchanged.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

section FromIncSum

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {E Y : Pat} {x y : O} {i n fuel : ℕ} {log : List Line}
variable {f : NONote} {s : Cnf} {u v : Expr} {v₁ : Letters}

theorem smallWR (hE : factorRows <+: E) (k : pickR f fuel = some Y)
    (q : Written E T F i v₁ (cnfVal F s)) (d : cnfSorted F ((none,f)::s)) (pos : 0 < f.repr) :
    Written E T F i (Y :: v₁.1,v₁.2) (cnfVal F ((none,f)::s)) := by
  obtain ⟨b,d0⟩ := pickR_sound k
  have m := cnfVal_lt_opow_succ F (α:=optExp F none f) d le_rfl
  rw [opow_add_one,cnfVal_cons] at m
  rw [cnfVal_cons]
  refine ⟨.cons ⟨b,.pre hE d0⟩ q.cost m,.inr ?_,q.past.small (small_lt_core f)⟩
  apply le_trans _ le_self_add
  have h1 : (1:O) ≤ f.repr := Order.one_le_iff_pos.mpr pos
  change (ω:O) ≤ (ω:O)^f.repr
  simpa using opow_le_opow_right omega0_pos h1

def writeSmallR (T : ℕ → Pat) : Cnf → Trial Letters
  | [] => ret ([],[])
  | (none,f)::s => (smallTrialR f).thenDo fun Y =>
      (writeSmallR T s).thenDo fun t => ret (Y :: t.1,t.2)
  | (some u,f)::s => (writeExprR T u).thenDo fun a =>
      (smallTrialR f).thenDo fun Y =>
        (writeSmallR T s).thenDo fun t => ret (putLetter a Y t)

theorem writeSmall_specR (g : Jumps T F) (n i : ℕ) : ∀ s : Cnf, lastSum s ≤ n → PrintSum i s →
    CleanSum F s → cnfSorted F s →
    ∃ r, Hits (writeSmallR T s) r ∧ Written (ceilingRows T n) T F i r (cnfVal F s)
  | [], _, _, _, _ => ⟨_,ret_hits _,Written.nil⟩
  | (none,f)::s, a, b, c, d => by
    obtain ⟨k,Y,r⟩ := pickR_total f
    have h : Hits (smallTrialR f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := writeSmall_specR g n i s a b.2 c (cnfSorted_tail d)
    rw [writeSmallR]
    exact ⟨_,h.next (g₂.next (ret_hits _)),
      smallWR (List.prefix_append _ _) r h₂ d b.1⟩
  | (some u,f)::s, a, b, c, d => by
    rw [lastSum,max_le_iff] at a
    obtain ⟨U,g₁,h₁⟩ := (write_spec_auxR g n (u.wt+1)).1 i u (by omega) a.1 b.1 c.1
    obtain ⟨k,Y,r⟩ := pickR_total f
    have h : Hits (smallTrialR f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := writeSmall_specR g n i s a.2 b.2 c.2 (cnfSorted_tail d)
    rw [writeSmallR]
    exact ⟨_,g₁.next (h.next (g₂.next (ret_hits _))),moreR h₁ r h₂ d⟩

end FromIncSum

section Head

variable {T : ℕ → Pat} {F : O → O} {X : Pat} {x : O} {i n : ℕ} {u v : Expr} {s : Cnf}
open Mixed.Normal

/-- The navigator from the root `n`, as a trial: the name with cuts of the tape `stem ++ X`. -/
def atRootR (T : ℕ → Pat) (n : ℕ) (X : Pat) : Trial (List Step) :=
  ⟨fun f => nameFor T f n (stem++X),fun l h => nameFor_mono l h⟩

theorem atRootR_hits (g : Jumps T F) (q : Here (ceilingRows T n) X x) :
    ∃ ms, Hits (atRootR T n X) ms ∧ nameCut T (n,ms) = some (stem++X) := by
  obtain ⟨c,_,z⟩ := atRoot_hits g q
  obtain ⟨f,ms,hn,hc⟩ := nameFor_complete g z
  exact ⟨ms,⟨f,hn⟩,hc⟩

/-- Name the value of a head with a sum that may have digits below the seed, at root `n`. -/
def nameHeadR (T : ℕ → Pat) (i : ℕ) (u v : Expr) (s : Cnf) (n : ℕ) : Trial (List Step) :=
  (writeExprR T u).thenDo fun a =>
    (writeExprR T v).thenDo fun b =>
      (writeSmallR T s).thenDo fun t =>
        (recordR T i a b t).thenDo fun out => atRootR T n out.1

/-- **The compiler on heads with digits below the seed, with a name with cuts as output.** -/
theorem nameHead_hitsR (g : Jumps T F) (pu : Printable i u) (cu : Clean F u)
    (pv : Printable i v) (cv : Clean F v) (ps : PrintSum i s) (cs : CleanSum F s)
    (ss : cnfSorted F s) (pr : Proper F i u v s) (lu : lastStage u ≤ n)
    (lv : lastStage v ≤ n) (ls : lastSum s ≤ n) (l : i ≤ n) :
    ∃ c, Hits (nameHeadR T i u v s n) c ∧ acceptsC T (n,c) = true ∧
      denotesC T (n,c) (headVal F i u v s) ∧ headVal F i u v s < height F := by
  obtain ⟨A,h₁,g₁⟩ := (write_spec_auxR g n (u.wt+1)).1 i u (by omega) lu pu cu
  obtain ⟨B,h₂,g₂⟩ := (write_spec_auxR g n (v.wt+1)).1 i v (by omega) lv pv cv
  obtain ⟨C,h₃,g₃⟩ := writeSmall_specR g n i s ls ps cs ss
  obtain ⟨out,R,F₁⟩ := record_hitsR g g₁ g₂ g₃ pr l (le_refl i)
  obtain ⟨ms,q,z⟩ := atRootR_hits g F₁.here
  obtain ⟨a,_,y,e,m,f⟩ := nameCut_sound g z
  rw [hasRankRaw_unique e F₁.block.rank] at m f
  exact ⟨ms,h₁.next (h₂.next (h₃.next (R.next q))),a,m,f⟩

end Head

section FromIncSame

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {U : Pat} {i : ℕ} {u v : Expr} {s : Cnf} {f : NONote}

theorem snoc_namedR (g : Jumps T F) {P : Pat} (k : describe (T 5) P = some (.move 0 u v s))
    (pos : 0 < f.repr) :
    ∃ c, Hits (nameHeadR T 0 u v (s ++ [(none,f)]) (lastStage (.move 0 u v s))) c ∧
      acceptsC T (lastStage (.move 0 u v s),c) = true ∧
      denotesC T (lastStage (.move 0 u v s),c) (headVal F 0 u v (s ++ [(none,f)])) ∧
      headVal F 0 u v (s ++ [(none,f)]) < height F := by
  obtain ⟨_,_,cl,_⟩ := describe_in g k
  obtain ⟨pr,cu,cv,cs,ss⟩ := cl
  obtain ⟨_,pu,pv,ps⟩ := described_printable g k
  have a : lastStage (.move 0 u v s) ≤ lastStage (.move 0 u v s) := le_rfl
  conv at a => lhs; rw [lastStage]
  simp only [max_le_iff] at a
  exact nameHead_hitsR g pu cu pv cv (printSum_snoc pos s ps) (cleanSum_snoc f s cs)
    ⟨allWF_snoc f s ss.1,chain_snoc g f s ps ss.2⟩ (proper_snoc g f pr) a.2.1 a.2.2.1
    (by rw [lastSum_snoc]; exact a.2.2.2) a.1

def trySR (P : Pat) (n : ℕ) (p q : Src) (e : SegE Unit) : Option CutAddr :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) then
    (describe (epsStep 5) (stem ++ baseOf P)).bind fun w =>
      (headZero w).bind fun h =>
        if cmpExpr h.1 (form p.term) = .eq ∧ cmpExpr h.2.1 (form q.term) = .eq then
          ((nameHeadR epsStep 0 h.1 h.2.1 (h.2.2 ++ [(none,wDigit e.ht)]) (lastStage w)).run n).map
            fun c => (lastStage w,c)
        else none
  else none

def bodySR (P : Pat) (n c : ℕ) : Option CutAddr :=
  trySR P n (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1)
    (SegE.ofNat (fun _ => ()) c.unpair.2.unpair.2 c.unpair.2.unpair.2)

theorem tryS_soundR {p q : Src} {n : ℕ} {e : SegE Unit} {P : Pat} {i : CutAddr} {x : O}
    (tg : Target P x) (h : trySR P n p q e = some i) : denotesC epsStep i x := by
  have g := epsilon_jump
  unfold trySR at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,eP⟩ := c
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hd,hh,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := headZero_some hh
  by_cases d : cmpExpr hd.1 (form p.term) = .eq ∧ cmpExpr hd.2.1 (form q.term) = .eq
  swap
  · rw [if_neg d] at h
    cases h
  rw [if_pos d] at h
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨eu,ev⟩ := same_vals hw d.1 d.2
  obtain ⟨c',hit,_,dn,_⟩ := snoc_namedR g hw (wDigit_pos e.ht)
  obtain rfl := trial_value hit hc
  have rP := same_rank e lp lq hw eu ev
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact dn

end FromIncSame

/-! ## The clause -/

section Clause

/-- A limit program with names with cuts as output: input the tape and the stage. -/
abbrev LimitCodeC := Pat → ℕ → Option CutAddr

/-- Soundness on every target, and halting on the class `K` from some stage on. -/
structure LimitLawOnC (K : Pat → Prop) (f : LimitCodeC) : Prop where
  safe : ∀ ⦃P x⦄, Target P x → ∀ ⦃n i⦄, f P n = some i → denotesC epsStep i x
  solves : ∀ ⦃P⦄, K P → ∃ k, ∀ n ≥ k, (f P n).isSome = true

theorem LimitLawOnC.names {K : Pat → Prop} {f : LimitCodeC} (h : LimitLawOnC K f) {P : Pat}
    {x : O} (tg : Target P x) (c : K P) :
    ∃ k, ∀ n ≥ k, ∃ i, f P n = some i ∧ denotesC epsStep i x := by
  obtain ⟨k,hk⟩ := h.solves c
  refine ⟨k,fun n hn => ?_⟩
  obtain ⟨i,ei⟩ := Option.isSome_iff_exists.mp (hk n hn)
  exact ⟨i,ei,h.safe tg ei⟩

/-- First success of two programs. -/
def orCodeC (f f' : LimitCodeC) : LimitCodeC := fun P n => (f P n).orElse fun _ => f' P n

theorem LimitLawOnC.or {K K' : Pat → Prop} {f f' : LimitCodeC} (h : LimitLawOnC K f)
    (h' : LimitLawOnC K' f') : LimitLawOnC (fun P => K P ∨ K' P) (orCodeC f f') := by
  constructor
  · intro P x tg n i e
    unfold orCodeC at e
    cases c : f P n with
    | some j =>
      rw [c] at e
      obtain rfl : j = i := Option.some.inj e
      exact h.safe tg c
    | none =>
      rw [c] at e
      exact h'.safe tg e
  · rintro P (c|c)
    · obtain ⟨k,hk⟩ := h.solves c
      refine ⟨k,fun n hn => ?_⟩
      obtain ⟨i,ei⟩ := Option.isSome_iff_exists.mp (hk n hn)
      unfold orCodeC
      rw [ei]
      rfl
    · obtain ⟨k,hk⟩ := h'.solves c
      refine ⟨k,fun n hn => ?_⟩
      unfold orCodeC
      cases d : f P n with
      | some j => rfl
      | none => exact hk n hn

/-- **The clause for closing rows over a base with the same head, runnable.** -/
def sameGR : LimitCodeC := fun P n => firstSome (bodySR P n) n

theorem sameGR_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {i : CutAddr}
    (h : sameGR P n = some i) : denotesC epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryS_soundR tg hc

theorem sameGR_solves {P : Pat} (K : SameG P) :
    ∃ k₀, ∀ n ≥ k₀, (sameGR P n).isSome = true := by
  obtain ⟨U,p,q,e,u,v,s,lp,lq,eP,k,cu,cv⟩ := K
  have g := epsilon_jump
  obtain ⟨c',⟨n₁,hit⟩,_⟩ := snoc_namedR g k (wDigit_pos e.ht)
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  let c := Nat.pair p.code (Nat.pair q.code (segCode e))
  refine ⟨max n₁ (c+1),fun n hn => ?_⟩
  have l1 : n₁ ≤ n := le_of_max_le_left hn
  refine firstSome_hits (c:=c) ?_ (by omega)
  unfold bodySR
  simp only [c,Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl,segCode_spec e _ le_rfl]
  unfold trySR
  rw [bU,if_pos ⟨lp,lq,eP⟩,k]
  change (if cmpExpr u (Mixed.Normal.form p.term) = .eq ∧
      cmpExpr v (Mixed.Normal.form q.term) = .eq then
    ((nameHeadR epsStep 0 u v (s ++ [(none,wDigit e.ht)])
      (lastStage (.move 0 u v s))).run n).map
      fun c => (lastStage (Expr.move 0 u v s),c) else none).isSome = true
  rw [if_pos ⟨cu,cv⟩,(nameHeadR epsStep 0 u v _ _).stays l1 hit]
  rfl

/-- **The runnable clause is sound on every target and halts on the class `SameG`.** -/
theorem sameGR_law : LimitLawOnC SameG sameGR :=
  ⟨fun _ _ tg _ _ h => sameGR_safe tg h,fun _ K => sameGR_solves K⟩

/-- On the class the parent is a target, and the clause returns a name with cuts of its
rank from some stage on. -/
theorem sameGR_names {P : Pat} (K : SameG P) :
    ∃ x, Target P x ∧ ∃ k₀, ∀ n ≥ k₀, ∃ i, sameGR P n = some i ∧ denotesC epsStep i x := by
  obtain ⟨x,tg,_⟩ := sameG_names K
  exact ⟨x,tg,sameGR_law.names tg K⟩

end Clause

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.smallWR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.writeSmall_specR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.atRootR_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameHead_hitsR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.snoc_namedR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.tryS_soundR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.LimitLawOnC.or
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.sameGR_safe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.sameGR_solves
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.sameGR_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.sameGR_names
