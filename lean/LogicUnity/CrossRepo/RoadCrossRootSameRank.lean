import LogicUnity.CrossRepo.RoadCrossRootSameExp

/-!
# CROSS-ROOT: ranks of tapes with any list of rows after a described word

`rows_rank`: a described base, a described word with a cut, and any list of rows whose first one goes to the cut: the
rank comes from the amount of the word and the computed exponent `rowOrd`. `rows_lt_iff`: over the same base and word
the ranks are ordered exactly as the exponents.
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
/-- Split off the rows to the outermost start at the end. -/
def outS (n : ℕ) (r : List ℕ) : List ℕ × ℕ :=
  ((r.reverse.dropWhile (· == n+1)).reverse,(r.reverse.takeWhile (· == n+1)).length)

theorem outS_last (n : ℕ) (r : List ℕ) : outS n (r ++ [n+1]) = ((outS n r).1,(outS n r).2+1) := by
  simp [outS]

theorem outS_eq {n : ℕ} {r0 : List ℕ} (h : r0 = [] ∨ ∃ k t, t ≤ n ∧ r0 = k ++ [t]) :
    ∀ u : ℕ, outS n (r0 ++ List.replicate u (n+1)) = (r0,u)
  | 0 => by
    rw [List.replicate_zero,List.append_nil]
    rcases h with rfl|⟨k,t,ht,rfl⟩
    · rfl
    · have e : (t == n+1) = false := by simp; omega
      simp [outS,e]
  | u+1 => by rw [List.replicate_succ',← List.append_assoc,outS_last,outS_eq h u]

def addN (x y : NONote) : NONote := ⟨x.1+y.1,@ONote.add_nf x.1 y.1 x.2 y.2⟩
theorem addN_repr (x y : NONote) : (addN x y).repr = x.repr+y.repr := @ONote.repr_add x.1 y.1 x.2 y.2

/-- The exponent of a list of rows after `z+1` rows to the cut, with `n+1` enclosing starts. -/
def rowOrd (n z : ℕ) (r : List ℕ) : NONote :=
  addN (exN n (outS n r).1 (powN (natN (z+1)))) (natN (outS n r).2)

theorem exN_pos : ∀ (n : ℕ) (l : List ℕ) (y : NONote), 0 < y.repr → 0 < (exN n l y).repr
  | 0, l, y, h => by rw [exN,mulN_repr,powN_repr]; exact mul_pos h (opow_pos _ omega0_pos)
  | n+1, l, y, h => by rw [exN]; exact exN_pos n _ _ (by rw [powN_repr]; exact opow_pos _ omega0_pos)

theorem rowOrd_ne (n z : ℕ) (r : List ℕ) : (rowOrd n z r).repr ≠ 0 := by
  rw [rowOrd,addN_repr]
  exact (add_pos_of_pos_of_nonneg (exN_pos n _ _ (by rw [powN_repr]; exact opow_pos _ omega0_pos)) zero_le).ne'

/-- **Ranks.** The word is given by its levels `L`, first word `b` and posts `l`; `opens` are the cut and its
enclosing starts. -/
theorem rows_rank {B : Tr} {s : Sp} {w : Wd} {p : List Dir} {D : Desc} {k : SKey} {c : Cnf} {m : ℕ × ℕ}
    (hB : B.desc = some D) (hk : s.key = some k) (hd : w.dS p = some m) (hc : w.inc D k = some c)
    (ne : c.isEmpty ≠ true) : ∃ (L : ℕ → Lvl) (b : Mw) (l : List Post),
      (∀ j, w.den j = fr (m.1+1) L b.1.1 j ++ poR (opens m.1 L j) l (j+(fr (m.1+1) L b.1.1 j).length)) ∧
      (∀ j, w.mkpos p j = (opens m.1 L j).getD 0 0) ∧
      ∀ r : List ℕ, (∀ t ∈ r, t ≤ m.1+1) →
        Block (B.rows ++ (w.den (slot B.rows) ++ poR (opens m.1 L (slot B.rows)) ((0::r).map .inl)
          (slot B.rows+(w.den (slot B.rows)).length)))
          (fnS k (offset (fnS k) D.rank + cnfVal εF c*(ω:O)^(rowOrd m.1 m.2 r).repr)) := by
  have R := Tr.reads B hB
  obtain ⟨g,jl⟩ := s.jumps hk
  obtain ⟨L,b,l,de,pe,cl,lt,z,_⟩ := Wd.markS w p hd hc
  refine ⟨L,b,l,de,pe,fun r hr => ?_⟩
  obtain ⟨h,mS,all⟩ := Moves.all_rows m.1 L b cl l lt de
  obtain ⟨r0,u,e,q,mV⟩ := all r hr
  have ee : (exN m.1 r0 (powN (natN (zp l+1)))).repr+((u:ℕ):O) = (rowOrd m.1 m.2 r).repr := by
    rw [rowOrd,e,outS_eq q u,addN_repr,natN_repr,z]
  rw [ee] at mV
  have x0 := val_pos_ne ne
  have E0 := rowOrd_ne m.1 m.2 r
  have x := pow_exact jl D.rank_eps mV mS (Wd.spec w R.ok g jl le_rfl D.rank_eps hc).pass x0 E0
    (cutOf_spec (rowOrd m.1 m.2 r)).1
  have y := x R.block R.len (.start jl D.rank_eps)
  rw [zero_add] at y
  have om : ω ≤ cnfVal εF c*(ω:O)^(rowOrd m.1 m.2 r).repr := by
    have a : (ω:O) ≤ (ω:O)^(rowOrd m.1 m.2 r).repr := by
      have t := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr E0))
      rwa [opow_one] at t
    exact a.trans (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.mpr x0))
  have q : tailF (fnS k) D.rank (cnfVal εF c*(ω:O)^(rowOrd m.1 m.2 r).repr) =
      fnS k (offset (fnS k) D.rank + cnfVal εF c*(ω:O)^(rowOrd m.1 m.2 r).repr) :=
    pre_absorb _ _ (Ordinal.one_add_of_omega0_le om)
  rw [← q]
  exact y

/-- **The order**: the ranks of `rows_rank` are ordered exactly as the exponents. -/
theorem rows_lt_iff {s : Sp} {D : Desc} {k : SKey} {c : Cnf} (hk : s.key = some k) (ne : c.isEmpty ≠ true)
    (x y : NONote) : fnS k (offset (fnS k) D.rank + cnfVal εF c*(ω:O)^x.repr) <
      fnS k (offset (fnS k) D.rank + cnfVal εF c*(ω:O)^y.repr) ↔ NONote.cmp x y = .lt := by
  rw [(s.jumps hk).2.normal.strictMono.lt_iff_lt,add_lt_add_iff_left,mul_lt_mul_iff_right₀ (val_pos_ne ne),
    opow_lt_opow_iff_right one_lt_omega0]
  have q := NONote.cmp_compares x y
  cases e : NONote.cmp x y with
  | lt => rw [e] at q; exact ⟨fun _ => rfl,fun _ => q⟩
  | eq =>
    rw [e] at q
    have q : x = y := q
    exact ⟨fun h => absurd h (by rw [q]; exact lt_irrefl _),fun h => by cases h⟩
  | gt =>
    rw [e] at q
    have q : y < x := q
    exact ⟨fun h => absurd (h.trans (show y.repr < x.repr from q)) (lt_irrefl _),fun h => by cases h⟩

/-- Three enclosing starts, one row to the cut before: a strictly increasing chain of lists of rows. The
second list ends with a row to the outermost start. -/
theorem rowOrd_chain : (([[],[3],[3,3],[2],[2,3],[1],[1,2],[1,1],[0]] : List (List ℕ)).map (rowOrd 2 0)).Pairwise
    (fun x y => NONote.cmp x y = .lt) := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
