import LogicUnity.CrossRepo.RoadCrossRootCalcLed

/-!
# CROSS-ROOT: coefficient-led moves collapse when the coefficient has a deeper position

* `collapse`: if `β` is a point of `firstLevel F x` and `c < x`, then
  `nextOf (level c F β) c = β`. A move whose coefficient is itself a move at a higher position
  has the rank of its coefficient.
* `Src.nf`: a partial normal form with values in the position-led sources; `Src.nf_spec`: it
  preserves the rank.
* `transNF`: the translation on every source with a normal form.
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

/-- A point of the first level at a higher position absorbs a move at a lower position. -/
theorem collapse (v : IsNormal F) (e : EpsilonRange F) {c x β : O} (hc : c < x)
    (hβ : β ∈ Set.range (firstLevel F x)) (lt : c < β) : nextOf (level c F β) c = β := by
  obtain ⟨u,hu⟩ := hβ
  have eps : (ω:O)^β = β := by
    rw [← hu]
    exact (e.atLevel v x 1) u
  have lim := eps_limit eps
  have pos : β ≠ 0 := (zero_le.trans_lt lt).ne'
  have mem : β ∈ Set.range (level c F β) := by
    refine (TransfiniteVeblenCodeSem.mem_range_sec c v (e.pos 0) pos).mpr fun b hb => ?_
    have fx : level c F (b+1) β = β :=
      prior_fixed v e hc ⟨u,hu⟩ (lim.add_one_lt hb)
    exact (TransfiniteVeblenCodeSem.mem_range_sec c v (e.pos 0)
      (Order.succ_ne_bot b)).mp ⟨β,fx⟩ b (lt_add_one b)
  have sp := next_spec (level_normal v e c β) c
  exact le_antisymm (sp.2 ⟨lt,mem⟩) (reach_coeff v e sp.1.2)

namespace Src

/-- The coefficient, if it is a move whose position is deeper than level `n`. -/
def pick (n : ℕ) : Src → Option Src
  | .seed => none
  | .mv p q => p.lv.bind fun k => if n < k then some (.mv p q) else none

/-- A partial normal form: a position-led source of the same rank. A move is kept when its
normalized position is at least as deep as its normalized coefficient, and replaced by the
coefficient when the coefficient is a move at a strictly deeper position. -/
def nf : Src → Option Src
  | .seed => some .seed
  | .mv p q => (nf p).bind fun p' => (nf q).bind fun q' => p'.lv.bind fun n =>
      q'.lv.bind fun k => if k ≤ n then some (.mv p' q') else pick n q'

theorem term_rank (g : Jumps T F) (p q : Src) : (Src.mv p q).term.rank F =
    nextOf (level (p.term.rank F) F (q.term.rank F)) (p.term.rank F) :=
  move_rank g (Src.legal (.mv p q))

theorem nf_spec (g : Jumps T F) : ∀ (s s' : Src), nf s = some s' →
    (∃ n, s'.lv = some n) ∧ s.term.rank F = s'.term.rank F
  | .seed, s', h => by
    obtain rfl : Src.seed = s' := Option.some.inj h
    exact ⟨⟨0,rfl⟩,rfl⟩
  | .mv p q, s', h => by
    rw [nf] at h
    obtain ⟨p',hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q',hq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,rp⟩ := nf_spec g p p' hp
    obtain ⟨_,rq⟩ := nf_spec g q q' hq
    have v := g.normal
    have e := g.eps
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
        rw [pick] at h
        obtain ⟨k2,hk2,h⟩ := Option.bind_eq_some_iff.mp h
        by_cases d : n < k2
        · rw [if_pos d] at h
          obtain rfl := Option.some.inj h
          refine ⟨⟨k,hk⟩,?_⟩
          obtain ⟨np,nq,hp2,hq2,_,_⟩ := lv_mv hk
          obtain rfl : k2 = np := Option.some.inj (hk2.symm.trans hp2)
          obtain ⟨_,_,hi1,_⟩ := spec (T:=T) g p' n hn
          obtain ⟨_,lo2,_,_⟩ := spec (T:=T) g p2 k2 hp2
          obtain ⟨_,loq,_,_⟩ := spec (T:=T) g q2 nq hq2
          have one : 1 < q2.term.rank F :=
            strong.trans_le ((zr_mono g (Nat.zero_le nq)).trans loq)
          have lt12 : p'.term.rank F < p2.term.rank F :=
            hi1.trans_le ((zr_mono g d).trans lo2)
          have sp := next_spec (level_normal v e (p2.term.rank F) (q2.term.rank F))
            (p2.term.rank F)
          have mem : (Src.mv p2 q2).term.rank F ∈ Set.range (firstLevel F (p2.term.rank F)) := by
            rw [term_rank g]
            exact thin v e le_rfl one.le (zero_lt_one.trans one) sp.1.2
          have big : p'.term.rank F < (Src.mv p2 q2).term.rank F := by
            rw [term_rank g p2 q2]
            exact lt12.trans sp.1.1
          rw [term_rank g p q,rp,rq]
          exact collapse v e lt12 mem big
        · rw [if_neg d] at h
          cases h

end Src

/-! ## The translation on sources with a normal form -/

def transNF (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  ((List.range fuel).find? fun c =>
      (Src.ofNat c c).nf.isSome && decide (P = (Src.ofNat c c).term.tape T)).bind fun c =>
    (Src.ofNat c c).nf.bind fun s => literal T fuel (stem ++ s.im T)

variable {fuel : ℕ} {i : ℕ × ℕ}

theorem transNF_sound (g : Jumps T F) (h : transNF T fuel P = some i) :
    accepts T i = true ∧ ∃ x, HasRankRaw P x ∧ denotes T i x ∧ x < height F := by
  obtain ⟨c,f,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,hs,lit⟩ := Option.bind_eq_some_iff.mp h
  have t := List.find?_some (p:=fun c => (Src.ofNat c c).nf.isSome &&
    decide (P = (Src.ofNat c c).term.tape T)) f
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨n,hn⟩,rk⟩ := Src.nf_spec g _ s hs
  obtain ⟨acc,_,x,rx,nx,lt⟩ := literal_sound g lit
  have ri := (Src.spec g s n hn).1.rank
  rw [hasRankRaw_unique rx ri,← rk] at nx lt
  exact ⟨acc,_,t.2 ▸ Src.tape_rank g _,nx,lt⟩

/-- Halting on the tape of every source that has a normal form. -/
theorem transNF_halts (g : Jumps T F) (s : Src) (h : s.nf.isSome = true) :
    ∃ fuel i, transNF T fuel (s.term.tape T) = some i := by
  have some' : ((List.range (s.code+1)).find? fun c => (Src.ofNat c c).nf.isSome &&
      decide (s.term.tape T = (Src.ofNat c c).term.tape T)).isSome = true := by
    rw [List.find?_isSome]
    refine ⟨s.code,List.mem_range.mpr (Nat.lt_succ_self _),?_⟩
    rw [Src.ofNat_code s _ le_rfl,h]
    simp
  obtain ⟨k,fk⟩ := Option.isSome_iff_exists.mp some'
  have t := List.find?_some (p:=fun c => (Src.ofNat c c).nf.isSome &&
    decide (s.term.tape T = (Src.ofNat c c).term.tape T)) fk
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨s',hs'⟩ := Option.isSome_iff_exists.mp t.1
  obtain ⟨⟨n,hn⟩,_⟩ := Src.nf_spec g _ s' hs'
  obtain ⟨j,e⟩ := Src.named g s' n hn
  obtain ⟨f0,j',lit⟩ := literal_halts_iff.mpr ⟨j,e⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_max_right f0 (s.code+1))
  refine ⟨max f0 (s.code+1),j',?_⟩
  rw [transNF,hd,List.range_add,List.find?_append,fk]
  rw [← hd]
  change (Src.ofNat k k).nf.bind (fun r => literal T (max f0 (s.code+1)) (stem ++ r.im T)) = _
  rw [hs']
  exact literal_mono (le_max_left _ _) lit

/-- The first coefficient-led test case has the rank of its coefficient. -/
theorem test_collapse (g : Jumps T F) :
    (Mixed.move .seed second 0 Fin.elim0 []).rank F = second.rank F :=
  (Src.nf_spec g (.mv .seed (.mv (.mv .seed .seed) .seed)) (.mv (.mv .seed .seed) .seed)
    (by decide)).2

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.collapse
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.nf_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transNF_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transNF_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.test_collapse
