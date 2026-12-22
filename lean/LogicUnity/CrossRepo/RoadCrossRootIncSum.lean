import LogicUnity.CrossRepo.RoadCrossRootIncIndex
import LogicUnity.CrossRepo.RoadCrossRootIncStep

/-!
# CROSS-ROOT: Codex's compiler with index digits below the seed

Codex's `writeSum` fails on a digit `(none, f)` (a power `ω^f` with `f < ε₀`), because no
Mixed index word has such a digit. The limit rule needs them: the increment of a closing row
over a word in one step is `ω^(h+1)`. `record_hits` itself takes any amount with a history
bound, so the extension is in the sum writer only.

* `History.small`, `Written.small`: a digit below the seed, written by `pick`.
* `writeSmall`, `writeSmall_spec`: the sum writer on normal forms with digits below the seed.
* `nameHead`, `nameHead_hits`: a name, at any root admitted by the stages, for
  `headVal F i u v s` with `u`, `v` clean printable expressions and `s` such a sum.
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
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {E Y : Pat} {x y : O} {i n fuel : ℕ} {log : List Line}
variable {f : NONote} {s : Cnf} {u v : Expr} {v₁ : Letters}

theorem small_lt_core (f : NONote) : (ω:O)^f.repr < coreBound :=
  ((isNormal_opow one_lt_omega0).strictMono (nonote_repr_lt_coreBound f)).trans_eq core_power

/-- A history bound survives an added amount below the seed. -/
theorem History.small (p : History E T F i log y) (l : x < coreBound) :
    History E T F i log (x + y) := by
  constructor
  · intro r h
    obtain ⟨a,b,z,t,le⟩ := p.bounded r h
    exact ⟨a,b,z,t,le.trans le_add_self⟩
  · intro j a b z t ji cz zt br dom
    have old := p.closed ji cz zt br dom
    have pr := isPrincipal_add_omega0_opow t
    rw [br.eps] at pr
    exact pr ((l.trans_le cz).trans zt) old

/-- One more digit `ω^f`, written by the small-code search. -/
theorem Written.small (hE : factorRows <+: E) (k : pick f fuel = some Y)
    (q : Written E T F i v₁ (cnfVal F s)) (d : cnfSorted F ((none,f)::s)) (pos : 0 < f.repr) :
    Written E T F i (Y :: v₁.1,v₁.2) (cnfVal F ((none,f)::s)) := by
  obtain ⟨b,d0⟩ := pick_sound k
  have m := cnfVal_lt_opow_succ F (α:=optExp F none f) d le_rfl
  rw [opow_add_one,cnfVal_cons] at m
  rw [cnfVal_cons]
  refine ⟨.cons ⟨b,.pre hE d0⟩ q.cost m,.inr ?_,q.past.small (small_lt_core f)⟩
  apply le_trans _ le_self_add
  have h1 : (1:O) ≤ f.repr := Order.one_le_iff_pos.mpr pos
  change (ω:O) ≤ (ω:O)^f.repr
  simpa using opow_le_opow_right omega0_pos h1

/-- Sums whose digits are powers `ω^(u + f)` of printable expressions or powers `ω^f`
with `f` positive. -/
def PrintSum (i : ℕ) : Cnf → Prop
  | [] => True
  | (none,f)::t => 0 < f.repr ∧ PrintSum i t
  | (some u,_)::t => Printable i u ∧ PrintSum i t

/-- Codex's sum writer, with the digits `(none, f)` written by `pick`. -/
def writeSmall (T : ℕ → Pat) : Cnf → Trial Letters
  | [] => ret ([],[])
  | (none,f)::s => (smallTrial f).thenDo fun Y =>
      (writeSmall T s).thenDo fun t => ret (Y :: t.1,t.2)
  | (some u,f)::s => (writeExpr T u).thenDo fun a =>
      (smallTrial f).thenDo fun Y =>
        (writeSmall T s).thenDo fun t => ret (putLetter a Y t)

theorem writeSmall_spec (g : Jumps T F) (n i : ℕ) : ∀ s : Cnf, lastSum s ≤ n → PrintSum i s →
    CleanSum F s → cnfSorted F s →
    ∃ r, Hits (writeSmall T s) r ∧ Written (ceilingRows T n) T F i r (cnfVal F s)
  | [], _, _, _, _ => ⟨_,ret_hits _,Written.nil⟩
  | (none,f)::s, a, b, c, d => by
    obtain ⟨k,Y,r⟩ := pick_total f
    have h : Hits (smallTrial f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := writeSmall_spec g n i s a b.2 c (cnfSorted_tail d)
    rw [writeSmall]
    exact ⟨_,h.next (g₂.next (ret_hits _)),
      Written.small (List.prefix_append _ _) r h₂ d b.1⟩
  | (some u,f)::s, a, b, c, d => by
    rw [lastSum,max_le_iff] at a
    obtain ⟨U,g₁,h₁⟩ := (write_spec_aux g n (u.wt+1)).1 i u (by omega) a.1 b.1 c.1
    obtain ⟨k,Y,r⟩ := pick_total f
    have h : Hits (smallTrial f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := writeSmall_spec g n i s a.2 b.2 c.2 (cnfSorted_tail d)
    rw [writeSmall]
    exact ⟨_,g₁.next (h.next (g₂.next (ret_hits _))),Written.more h₁ r h₂ d⟩

/-- Name the value of a head with such a sum, at root `n`. -/
def nameHead (T : ℕ → Pat) (i : ℕ) (u v : Expr) (s : Cnf) (n : ℕ) : Trial ℕ :=
  (writeExpr T u).thenDo fun a =>
    (writeExpr T v).thenDo fun b =>
      (writeSmall T s).thenDo fun t =>
        (record T i a b t).thenDo fun out => atRoot T n out.1

/-- **The compiler on heads with digits below the seed.** -/
theorem nameHead_hits (g : Jumps T F) (pu : Printable i u) (cu : Clean F u)
    (pv : Printable i v) (cv : Clean F v) (ps : PrintSum i s) (cs : CleanSum F s)
    (ss : cnfSorted F s) (pr : Proper F i u v s) (lu : lastStage u ≤ n)
    (lv : lastStage v ≤ n) (ls : lastSum s ≤ n) (l : i ≤ n) :
    ∃ c, Hits (nameHead T i u v s n) c ∧ accepts T (n,c) = true ∧
      denotes T (n,c) (headVal F i u v s) ∧ headVal F i u v s < height F := by
  obtain ⟨A,h₁,g₁⟩ := (write_spec_aux g n (u.wt+1)).1 i u (by omega) lu pu cu
  obtain ⟨B,h₂,g₂⟩ := (write_spec_aux g n (v.wt+1)).1 i v (by omega) lv pv cv
  obtain ⟨C,h₃,g₃⟩ := writeSmall_spec g n i s ls ps cs ss
  obtain ⟨out,R,F₁⟩ := record_hits g g₁ g₂ g₃ pr l (le_refl i)
  obtain ⟨c,q,z⟩ := atRoot_hits g F₁.here
  obtain ⟨a,_,x,e,m,f⟩ := nameChild_sound g z
  rw [hasRankRaw_unique e F₁.block.rank] at m f
  exact ⟨c,h₁.next (h₂.next (h₃.next (R.next q))),a,m,f⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.History.small
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Written.small
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.writeSmall_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.nameHead_hits
