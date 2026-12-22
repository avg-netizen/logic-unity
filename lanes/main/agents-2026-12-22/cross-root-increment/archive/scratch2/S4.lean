import LogicUnity.CrossRepo.RoadCrossRootIncSum

/-!
# CROSS-ROOT: closing rows over a Mixed base with the same head — no window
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

variable {T : ℕ → Pat} {F : O → O} {U : Pat} {i : ℕ} {u v : Expr} {s : Cnf} {f : NONote}

/-! ## Sums with one more digit below the seed -/

theorem cnfVal_snoc (F : O → O) (f : NONote) : ∀ s : Cnf,
    cnfVal F (s ++ [(none,f)]) = cnfVal F s + (ω:O)^f.repr
  | [] => by
    change (ω:O)^f.repr + 0 = 0 + (ω:O)^f.repr
    rw [add_zero,zero_add]
  | (o,e)::t => by
    rw [List.cons_append,cnfVal_cons,cnfVal_cons,cnfVal_snoc F f t,add_assoc]

theorem lastSum_snoc (f : NONote) : ∀ s : Cnf, lastSum (s ++ [(none,f)]) = lastSum s
  | [] => rfl
  | (none,_)::t => by
    rw [List.cons_append,lastSum,lastSum,lastSum_snoc f t]
  | (some _,_)::t => by
    rw [List.cons_append,lastSum,lastSum,lastSum_snoc f t]

theorem printSum_snoc (pos : 0 < f.repr) : ∀ s : Cnf, PrintableSum i s →
    PrintSum i (s ++ [(none,f)])
  | [], _ => ⟨pos,trivial⟩
  | (none,_)::_, h => h.elim
  | (some _,_)::t, h => ⟨h.1,printSum_snoc pos t h.2⟩

theorem cleanSum_snoc (f : NONote) : ∀ s : Cnf, CleanSum F s → CleanSum F (s ++ [(none,f)])
  | [], _ => trivial
  | (none,_)::t, h => cleanSum_snoc f t h
  | (some _,_)::t, h => ⟨h.1,cleanSum_snoc f t h.2⟩

theorem allWF_snoc (f : NONote) : ∀ s : Cnf, cnfAllWF F s → cnfAllWF F (s ++ [(none,f)])
  | [], _ => trivial
  | (none,_)::t, h => allWF_snoc f t h
  | (some _,_)::t, h => ⟨h.1,allWF_snoc f t h.2⟩

theorem chain_snoc (g : Jumps T F) (f : NONote) : ∀ s : Cnf, PrintableSum i s →
    cnfChain F s → cnfChain F (s ++ [(none,f)])
  | [], _, _ => trivial
  | (none,_)::_, h, _ => h.elim
  | [(some w,e)], _, _ => by
    refine ⟨?_,trivial⟩
    change f.repr ≤ w.val F + e.repr
    exact ((nonote_repr_lt_coreBound f).le.trans (w.val_ge_coreBound g)).trans le_self_add
  | (some w,e)::(o,e')::t, h, c => ⟨c.1,chain_snoc g f ((o,e')::t) h.2 c.2⟩

/-- A proper head stays proper when a digit below the seed is appended to its sum. -/
theorem proper_snoc (g : Jumps T F) (f : NONote) (pr : Proper F i u v s) :
    Proper F i u v (s ++ [(none,f)]) := by
  have j := support g i
  have mono : headVal F i u v s ≤ headVal F i u v (s ++ [(none,f)]) := by
    change sectionAfter (stage F i) (u.val F) (v.val F) (cnfVal F s) ≤
      sectionAfter (stage F i) (u.val F) (v.val F) (cnfVal F (s ++ [(none,f)]))
    rw [cnfVal_snoc]
    exact (section_normal j.normal j.eps _ _).strictMono.monotone le_self_add
  refine ⟨pr.coeff.trans_le mono,?_⟩
  rw [cnfVal_snoc]
  exact Expr.val_add_principal g (.move i u v (s ++ [(none,f)])) (pr.last.trans_le mono)
    ((small_lt_core f).trans_le (Expr.val_ge_coreBound g _))

/-! ## The index of a point -/

theorem offset_point {G : O → O} (nG : IsNormal G) (c : O) : offset G (G c) = c + 1 := by
  have e := offset_next nG (G c)
  rw [next_at nG] at e
  exact nG.strictMono.injective e

/-- The digit `ω^(h+1)`. -/
def wDigit (h : ℕ) : NONote := NONote.ofNat (h+1)

theorem wDigit_repr (h : ℕ) : (wDigit h).repr = ((h+1 : ℕ) : O) := ONote.repr_ofNat (h+1)

theorem wDigit_pow (h : ℕ) : (ω:O)^(wDigit h).repr = (ω:O)^(h+1) := by
  rw [wDigit_repr,Ordinal.opow_natCast]

theorem wDigit_pos (h : ℕ) : 0 < (wDigit h).repr := by
  rw [wDigit_repr]
  exact_mod_cast Nat.succ_pos h

/-! ## The rank law over a Mixed base with the same head -/

/-- **The rank over a base with the same head.** If the base is described by a head
`move 0 u v s` whose position and coefficient have the ranks of the sources `p`, `q`, the
closing row over any word in the inscribed step of `p`, `q` has the value of the head
`move 0 u v (s ++ [ω^(ht e + 1)])`. No condition on the rank of the base. -/
theorem same_rank {p q : Src} (e : SegE Unit) (lp : p.lv4.isSome = true)
    (lq : q.lv4.isSome = true)
    (k : describe (epsStep 5) (stem ++ U) = some (.move 0 u v s))
    (eu : u.val (fun a => ε_ a) = p.term.rank (fun a => ε_ a))
    (ev : v.val (fun a => ε_ a) = q.term.rank (fun a => ε_ a)) :
    HasRankRaw (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U)))
      (headVal (fun a => ε_ a) 0 u v (s ++ [(none,wDigit e.ht)])) := by
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  have j := linked_level hV hW g
  obtain ⟨z,hU,eU,lU⟩ := mixed_base (U:=U) (by
    change (describe (epsStep 5) (stem ++ U)).isSome = true
    rw [k]
    rfl)
  obtain ⟨_,rz,_,_⟩ := describe_in g k
  obtain rfl := hasRankRaw_unique hU.rank rz
  obtain ⟨c1,_⟩ := expr_twin j e hU eU lU
  have hz : Expr.val (fun a => ε_ a) (.move 0 u v s) =
      level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a) (q.term.rank (fun a => ε_ a))
        (offset (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
          (q.term.rank (fun a => ε_ a))) (p.term.rank (fun a => ε_ a)) +
          cnfVal (fun a => ε_ a) s) := by
    rw [← eu,← ev]
    rfl
  have r := c1.rank
  rw [hz,offset_point j.normal,add_assoc,one_add_wpow,add_assoc] at r
  have tgt : headVal (fun a => ε_ a) 0 u v (s ++ [(none,wDigit e.ht)]) =
      level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a) (q.term.rank (fun a => ε_ a))
        (offset (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
          (q.term.rank (fun a => ε_ a))) (p.term.rank (fun a => ε_ a)) +
          (cnfVal (fun a => ε_ a) s + (ω:O)^(e.ht+1))) := by
    rw [← eu,← ev,← wDigit_pow,← cnfVal_snoc]
    rfl
  rw [tgt]
  exact r

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
