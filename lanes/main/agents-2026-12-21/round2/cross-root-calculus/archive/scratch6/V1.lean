import LogicUnity.CrossRepo.RoadCrossRootCalcNormal

/-!
# CROSS-ROOT: the comparison inside one level, and absorption at the same level

`Mixed.exactLt` decides the order of the ranks of two sources. `Src.nf2` extends `Src.nf`:
a coefficient that is a move at a position of the same level but of larger rank is absorbed.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P : Pat}

namespace Src

/-- A move absorbs every move at a position of smaller rank. -/
theorem absorb (g : Jumps T F) {p p2 q2 : Src} {nq : ℕ} (hq2 : q2.lv = some nq)
    (lt12 : p.term.rank F < p2.term.rank F) :
    nextOf (level (p.term.rank F) F ((Src.mv p2 q2).term.rank F)) (p.term.rank F) =
      (Src.mv p2 q2).term.rank F := by
  have v := g.normal
  have e := g.eps
  obtain ⟨_,loq,_,_⟩ := spec (T:=T) g q2 nq hq2
  have one : 1 < q2.term.rank F := strong.trans_le ((zr_mono g (Nat.zero_le nq)).trans loq)
  have sp := next_spec (level_normal v e (p2.term.rank F) (q2.term.rank F)) (p2.term.rank F)
  have mem : (Src.mv p2 q2).term.rank F ∈ Set.range (firstLevel F (p2.term.rank F)) := by
    rw [term_rank g]
    exact thin v e le_rfl one.le (zero_lt_one.trans one) sp.1.2
  have big : p.term.rank F < (Src.mv p2 q2).term.rank F := by
    rw [term_rank g p2 q2]
    exact lt12.trans sp.1.1
  exact collapse v e lt12 mem big

/-- The coefficient, if it is a move at a deeper position, or at a position of the same level
and larger rank than `p`. -/
def pick2 (n : ℕ) (p : Src) : Src → Option Src
  | .seed => none
  | .mv p2 q2 => p2.lv.bind fun k =>
      if n < k then some (.mv p2 q2)
      else if p.term.exactLt p2.term then some (.mv p2 q2) else none

def nf2 : Src → Option Src
  | .seed => some .seed
  | .mv p q => (nf2 p).bind fun p' => (nf2 q).bind fun q' => p'.lv.bind fun n =>
      q'.lv.bind fun k => if k ≤ n then some (.mv p' q') else pick2 n p' q'

theorem nf2_spec (g : Jumps T F) : ∀ (s s' : Src), nf2 s = some s' →
    (∃ n, s'.lv = some n) ∧ s.term.rank F = s'.term.rank F
  | .seed, s', h => by
    obtain rfl : Src.seed = s' := Option.some.inj h
    exact ⟨⟨0,rfl⟩,rfl⟩
  | .mv p q, s', h => by
    rw [nf2] at h
    obtain ⟨p',hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q',hq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,rp⟩ := nf2_spec g p p' hp
    obtain ⟨_,rq⟩ := nf2_spec g q q' hq
    by_cases c : k ≤ n
    · rw [if_pos c] at h
      obtain rfl := Option.some.inj h
      refine ⟨⟨n+1,?_⟩,?_⟩
      · rw [lv,hn,hk]
        exact if_pos c
      · rw [term_rank g,term_rank g,rp,rq]
    · rw [if_neg c] at h
      cases q' with
      | seed => cases h
      | mv p2 q2 =>
        rw [pick2] at h
        obtain ⟨k2,hk2,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨np,nq,hp2,hq2,_,_⟩ := lv_mv hk
        obtain rfl : k2 = np := Option.some.inj (hk2.symm.trans hp2)
        have lt12 : p'.term.rank F < p2.term.rank F ∧ s' = Src.mv p2 q2 := by
          by_cases d : n < k2
          · rw [if_pos d] at h
            obtain ⟨_,_,hi1,_⟩ := spec (T:=T) g p' n hn
            obtain ⟨_,lo2,_,_⟩ := spec (T:=T) g p2 k2 hp2
            exact ⟨hi1.trans_le ((zr_mono g d).trans lo2),(Option.some.inj h).symm⟩
          · rw [if_neg d] at h
            by_cases l : p'.term.exactLt p2.term = true
            · rw [if_pos l] at h
              exact ⟨(Mixed.exactLt_iff g _ _).mp l,(Option.some.inj h).symm⟩
            · rw [if_neg l] at h
              cases h
        obtain ⟨lt,rfl⟩ := lt12
        refine ⟨⟨k,hk⟩,?_⟩
        rw [term_rank g p q,rp,rq]
        exact absorb g hq2 lt

/-- When `nf2` is undefined at a move with normalized parts `p'`, `q'`: the coefficient is a
move `mv p2 q2` one level deeper than `p'`, its position `p2` is at the level of `p'`, and
the rank of `p2` is at most the rank of `p'`. -/
theorem nf2_stuck (g : Jumps T F) {p q p' q' : Src} (hp : nf2 p = some p') (hq : nf2 q = some q')
    (h : nf2 (.mv p q) = none) :
    ∃ p2 q2 n, q' = .mv p2 q2 ∧ p'.lv = some n ∧ p2.lv = some n ∧
      p2.term.rank F ≤ p'.term.rank F := by
  obtain ⟨⟨n,hn⟩,_⟩ := nf2_spec g p p' hp
  obtain ⟨⟨k,hk⟩,_⟩ := nf2_spec g q q' hq
  rw [nf2,hp,hq] at h
  simp only [Option.bind_some,hn,hk] at h
  by_cases c : k ≤ n
  · rw [if_pos c] at h
    cases h
  rw [if_neg c] at h
  cases q' with
  | seed =>
    obtain rfl : 0 = k := Option.some.inj hk
    exact absurd (Nat.zero_le n) c
  | mv p2 q2 =>
    obtain ⟨np,nq,hp2,hq2,_,rfl⟩ := lv_mv hk
    rw [pick2,hp2] at h
    simp only [Option.bind_some] at h
    by_cases d : n < np
    · rw [if_pos d] at h
      cases h
    rw [if_neg d] at h
    by_cases l : p'.term.exactLt p2.term = true
    · rw [if_pos l] at h
      cases h
    have ge : p2.term.rank F ≤ p'.term.rank F :=
      le_of_not_gt fun x => l ((Mixed.exactLt_iff g _ _).mpr x)
    exact ⟨p2,q2,n,rfl,hn,by rw [hp2]; congr 1; omega,ge⟩

end Src

def transNF2 (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  ((List.range fuel).find? fun c =>
      (Src.ofNat c c).nf2.isSome && decide (P = (Src.ofNat c c).term.tape T)).bind fun c =>
    (Src.ofNat c c).nf2.bind fun s => literal T fuel (stem ++ s.im T)

variable {fuel : ℕ} {i : ℕ × ℕ}

theorem transNF2_sound (g : Jumps T F) (h : transNF2 T fuel P = some i) :
    accepts T i = true ∧ ∃ x, HasRankRaw P x ∧ denotes T i x ∧ x < height F := by
  obtain ⟨c,f,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,hs,lit⟩ := Option.bind_eq_some_iff.mp h
  have t := List.find?_some (p:=fun c => (Src.ofNat c c).nf2.isSome &&
    decide (P = (Src.ofNat c c).term.tape T)) f
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨n,hn⟩,rk⟩ := Src.nf2_spec g _ s hs
  obtain ⟨acc,_,x,rx,nx,lt⟩ := literal_sound g lit
  have ri := (Src.spec g s n hn).1.rank
  rw [hasRankRaw_unique rx ri,← rk] at nx lt
  exact ⟨acc,_,t.2 ▸ Src.tape_rank g _,nx,lt⟩

theorem transNF2_halts (g : Jumps T F) (s : Src) (h : s.nf2.isSome = true) :
    ∃ fuel i, transNF2 T fuel (s.term.tape T) = some i := by
  have some' : ((List.range (s.code+1)).find? fun c => (Src.ofNat c c).nf2.isSome &&
      decide (s.term.tape T = (Src.ofNat c c).term.tape T)).isSome = true := by
    rw [List.find?_isSome]
    refine ⟨s.code,List.mem_range.mpr (Nat.lt_succ_self _),?_⟩
    rw [Src.ofNat_code s _ le_rfl,h]
    simp
  obtain ⟨k,fk⟩ := Option.isSome_iff_exists.mp some'
  have t := List.find?_some (p:=fun c => (Src.ofNat c c).nf2.isSome &&
    decide (s.term.tape T = (Src.ofNat c c).term.tape T)) fk
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨s',hs'⟩ := Option.isSome_iff_exists.mp t.1
  obtain ⟨⟨n,hn⟩,_⟩ := Src.nf2_spec g _ s' hs'
  obtain ⟨j,e⟩ := Src.named g s' n hn
  obtain ⟨f0,j',lit⟩ := literal_halts_iff.mpr ⟨j,e⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_max_right f0 (s.code+1))
  refine ⟨max f0 (s.code+1),j',?_⟩
  rw [transNF2,hd,List.range_add,List.find?_append,fk]
  rw [← hd]
  change (Src.ofNat k k).nf2.bind (fun r => literal T (max f0 (s.code+1)) (stem ++ r.im T)) = _
  rw [hs']
  exact literal_mono (le_max_left _ _) lit

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.absorb
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.nf2_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.nf2_stuck
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transNF2_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transNF2_halts
