import LogicUnity.CrossRepo.RoadCrossRootOverLaw
import LogicUnity.CrossRepo.RoadCrossRootTreeStep

/-!
# CROSS-ROOT: a letter after a word, in a window and on ranks

`Pass.over`: a word of amount `β` with a letter `W` of rank `b` has amount `β·b`, exactly when `W` is
not empty. `Moves.over`: such a word acts on ranks by `powF f (log b)`, the closing `limF` iterated
`log b` times.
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
variable {L : ℕ → Pat} {S T : ℕ → Pat} {G : O → O} {U V W X : Pat} {z r r' y b β γ e e' : O} {f : O → O}

/-! ## In a window -/

theorem Pass.of_exact (j : Jumps L G) (ez : (ω:O)^z = z) (s : Segment S) (x : Exact G z S β)
    (h : 0 < β) : Pass G z S β := x.pass j ez s h

/-- The rank over a base from the rank of the letter. -/
noncomputable def ampF (G : O → O) (z α a β : O) (x : O) : O := if x = 1 then a else tailF G z (α+β*x)

theorem over_frame (j : Jumps L G) (ez : (ω:O)^z = z) (s : Pass G z S β) (h : 0 < β) :
    OverFrame S (fun V φ => ∃ α r a, Block V r ∧ 0 < V.length ∧ Mid G z α r ∧
      Block (V ++ S (slot V)) a ∧ Mid G z (α+β) a ∧ r ≤ a ∧ φ = ampF G z α a β) (fun _ => True) := by
  have nF := (tail_adv j ez).normal
  have mo : ∀ {α a x x' : O}, Mid G z (α+β) a → x ≤ x' → ampF G z α a β x ≤ ampF G z α a β x' := by
    intro α a x x' m l
    unfold ampF
    by_cases h1 : x = 1
    · by_cases h2 : x' = 1
      · rw [if_pos h1,if_pos h2]
      · rw [if_pos h1,if_neg h2]
        refine m.hi.le.trans (nF.strictMono.monotone ?_)
        rw [add_assoc]
        refine (add_le_add_iff_left α).mpr ?_
        have two : (1:O)+1 ≤ x' := Order.add_one_le_of_lt (lt_of_le_of_ne (h1 ▸ l) (Ne.symm h2))
        calc β+1 ≤ β+β := (add_le_add_iff_left _).mpr (Order.one_le_iff_pos.mpr h)
          _ = β*(1+1) := by rw [mul_add_one,mul_one]
          _ ≤ β*x' := mul_le_mul_right two _
    · by_cases h2 : x' = 1
      · rw [if_neg h1,if_pos h2]
        refine (nF.strictMono.monotone ((add_le_add_iff_left α).mpr ?_)).trans m.lo
        exact (mul_le_mul_right (h2 ▸ l) β).trans_eq (mul_one β)
      · rw [if_neg h1,if_neg h2]
        exact nF.strictMono.monotone ((add_le_add_iff_left α).mpr (mul_le_mul_right l _))
  refine ⟨fun V φ h => ?_,fun V φ h => ?_,fun _ _ => trivial,fun V φ h => ?_,fun W c hW ih V φ hV => ?_⟩
  · obtain ⟨_,_,_,_,l,_⟩ := h; exact l
  · obtain ⟨α,r,a,_,_,_,b,_,_,rfl⟩ := h
    rw [ampF,if_pos rfl]
    exact ⟨b,trivial⟩
  · obtain ⟨α,r,a,_,_,_,_,m,_,rfl⟩ := h
    intro g _
    refine le_antisymm ?_ (Ordinal.iSup_le fun n => mo m (Ordinal.le_iSup g n))
    by_cases e1 : (⨆ n, g n) = 1
    · obtain ⟨n,hn⟩ : ∃ n, g n = 1 := by
        by_contra q
        push Not at q
        have : (⨆ n, g n) ≤ 0 := Ordinal.iSup_le fun n =>
          (Order.lt_one_iff.mp (lt_of_le_of_ne (e1 ▸ Ordinal.le_iSup g n) (q n))).le
        rw [e1] at this
        exact absurd this (not_le.mpr zero_lt_one)
      rw [e1,← hn]
      exact Ordinal.le_iSup (fun n => ampF G z α a β (g n)) n
    · have nH : IsNormal (fun x : O => tailF G z (α+β*x)) :=
        nF.comp ((isNormal_add_right α).comp (isNormal_mul_right h))
      rw [ampF,if_neg e1,nH.map_iSup bddAbove_of_small]
      refine Ordinal.iSup_le fun n => le_trans ?_ (Ordinal.le_iSup (fun n => ampF G z α a β (g n)) n)
      change _ ≤ ampF G z α a β (g n)
      unfold ampF
      split
      next q => rw [q,mul_one]; exact m.lo
      next => exact le_rfl
  · obtain ⟨α,r,a,bV,l,m,ba,ma,ra,rfl⟩ := hV
    have ps : Pass G z (Product.placed S W) (β*c) := by
      refine ⟨s.seg.placed W,fun V' α' r1 hV' l' m' => ?_⟩
      obtain ⟨a',ba',ma',ra'⟩ := s.move hV' l' m'
      refine ⟨_,(ih ⟨α',r1,a',hV',l',m',ba',ma',ra',rfl⟩).1,?_⟩
      have w : r1 ≤ ampF G z α' a' β c := by
        have c1 : 1 ≤ c := Order.one_le_iff_pos.mpr hW.positive
        refine ra'.trans ?_
        have := mo ma' c1
        rwa [ampF,if_pos rfl] at this
      unfold ampF at w ⊢
      split
      next q => rw [q,mul_one]; exact ⟨ma',ra'⟩
      next q => rw [if_neg q] at w; exact ⟨.point j ez _,w⟩
    have q := ps.close j ez (mul_pos h hW.positive) bV l m
    have ne : c*ω ≠ 1 := fun q => by
      have := le_mul_of_one_le_left (zero_le (a:=(ω:O))) (Order.one_le_iff_pos.mpr hW.positive)
      rw [q] at this
      exact absurd this (not_le.mpr one_lt_omega0)
    rw [ampF,if_neg ne,← mul_assoc]
    exact ⟨q,trivial⟩

/-- **The amount of a word with a letter is the product**, and the end is exact. -/
theorem Pass.over (j : Jumps L G) (ez : (ω:O)^z = z) (s : Pass G z S β) (h : 0 < β) (hW : Block W b)
    (ne : b ≠ 1) : Exact G z (Product.placed S W) (β*b) := fun V α r hV l m => by
  obtain ⟨a,ba,ma,ra⟩ := s.move hV l m
  have q := (over_rank s.seg (over_frame j ez s h) hW ⟨α,r,a,hV,l,m,ba,ma,ra,rfl⟩).1
  rwa [ampF,if_neg ne] at q

/-! ## On ranks -/

/-- The closing iterated `e` times. -/
noncomputable def powF (f : O → O) (e : O) (r : O) : O :=
  if e = 0 then f r else ⨆ i : Set.Iio e, limF (powF f i.1) r
termination_by e
decreasing_by exact i.2

theorem powF_zero (f : O → O) (r : O) : powF f 0 r = f r := by rw [powF,if_pos rfl]
theorem powF_pos (h : e ≠ 0) (r : O) : powF f e r = ⨆ i : Set.Iio e, limF (powF f i.1) r := by
  rw [powF,if_neg h]

theorem limF_ge (g : ∀ r, r ≤ f r) (r : O) : f r ≤ limF f r := by
  refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => f^[2^(n+1)] r) 0)
  exact g _

theorem limF_mono (m : Monotone f) : Monotone (limF f) := fun _ _ h =>
  Ordinal.iSup_le fun n => (m.iterate _ h).trans (Ordinal.le_iSup (fun n : ℕ => f^[2^(n+1)] _) n)

theorem powF_le_lim (h : e' < e) (r : O) : limF (powF f e') r ≤ powF f e r := by
  rw [powF_pos (fun q => by rw [q] at h; exact absurd h not_lt_zero)]
  exact le_ciSup (f:=fun i : Set.Iio e => limF (powF f i.1) r) bddAbove_of_small ⟨e',h⟩

theorem powF_nice (m : Monotone f) (g : ∀ r, r ≤ f r) : ∀ e : O, Monotone (powF f e) ∧
    ∀ r, r ≤ powF f e r := by
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    by_cases h : e = 0
    · subst h
      exact ⟨fun a b l => by rw [powF_zero,powF_zero]; exact m l,fun r => by rw [powF_zero]; exact g r⟩
    · refine ⟨fun a b l => ?_,fun r => ?_⟩
      · rw [powF_pos h,powF_pos h]
        exact ciSup_mono bddAbove_of_small fun i => limF_mono (ih i.1 i.2).1 l
      · have p : 0 < e := pos_iff_ne_zero.mpr h
        exact ((ih 0 p).2 r).trans ((limF_ge (ih 0 p).2 r).trans (powF_le_lim p r))

theorem powF_le (m : Monotone f) (g : ∀ r, r ≤ f r) (h : e' ≤ e) (r : O) : powF f e' r ≤ powF f e r := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (limF_ge (powF_nice m g e').2 r).trans (powF_le_lim h r)

theorem powF_succ (m : Monotone f) (g : ∀ r, r ≤ f r) (e r : O) : powF f (e+1) r = limF (powF f e) r := by
  refine le_antisymm ?_ (powF_le_lim (lt_add_one e) r)
  rw [powF_pos (by simp)]
  exact ciSup_le' fun i => limF_le (powF_nice m g _).1
    (fun x => powF_le m g (Order.lt_add_one_iff.mp i.2) x) r

theorem powF_sup (m : Monotone f) (g : ∀ r, r ≤ f r) (u : ℕ → O) (r : O) :
    powF f (⨆ n, u n) r = ⨆ n, powF f (u n) r := by
  refine le_antisymm ?_ (Ordinal.iSup_le fun n => powF_le m g (Ordinal.le_iSup u n) r)
  by_cases h : (⨆ n, u n) = 0
  · have q : u 0 = 0 := le_antisymm (h ▸ Ordinal.le_iSup u 0) zero_le
    rw [h,← q]
    exact Ordinal.le_iSup (fun n => powF f (u n) r) 0
  · rw [powF_pos h]
    refine ciSup_le' fun i => ?_
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp i.2
    exact (powF_le_lim hn r).trans (Ordinal.le_iSup (fun n => powF f (u n) r) n)

theorem log_pow (e : O) : Ordinal.log ω ((ω:O)^e) = e := Ordinal.log_opow one_lt_omega0 e

theorem moves_frame (m : Moves S f) : OverFrame S (fun V φ => ∃ r, Block V r ∧ 0 < V.length ∧
    (ω:O)^r = r ∧ φ = fun x => powF f (Ordinal.log ω x) r) (fun y => (ω:O)^y = y) := by
  refine ⟨fun V φ h => ?_,fun V φ h => ?_,fun g h => eps_sup h,fun V φ h => ?_,
    fun W c hW ih V φ hV => ?_⟩
  · obtain ⟨_,_,l,_⟩ := h; exact l
  · obtain ⟨r,b,l,e,rfl⟩ := h
    dsimp only
    rw [Ordinal.log_one_right,powF_zero]
    exact m.run b l e
  · obtain ⟨r,b,l,e,rfl⟩ := h
    intro g hg
    choose u hu using hg
    dsimp only
    have q : (⨆ n, g n) = (ω:O)^(⨆ n, u n) := by
      rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
      exact congrArg iSup (funext hu)
    rw [q,log_pow,powF_sup m.mono m.le]
    exact congrArg iSup (funext fun n => by rw [hu n,log_pow])
  · obtain ⟨r,b,l,e,rfl⟩ := hV
    obtain ⟨u,rfl⟩ := (RankLinked.ofBlock hW).power
    have mm : Moves (Product.placed S W) (powF f u) :=
      ⟨m.seg.placed W,(powF_nice m.mono m.le u).1,(powF_nice m.mono m.le u).2,fun V r hV l e => by
        have q := ih ⟨r,hV,l,e,rfl⟩
        rwa [log_pow] at q⟩
    have q := mm.close b l e
    dsimp only
    rw [show (ω:O)^u*ω = (ω:O)^(u+1) by rw [opow_add,opow_one],log_pow,powF_succ m.mono m.le]
    exact q

theorem Moves.over (m : Moves S f) (hW : Block W b) :
    Moves (Product.placed S W) (powF f (Ordinal.log ω b)) :=
  ⟨m.seg.placed W,(powF_nice m.mono m.le _).1,(powF_nice m.mono m.le _).2,fun _ r hV l e =>
    over_rank (φ:=fun x => powF f (Ordinal.log ω x) r) (Good:=fun y : O => (ω:O)^y = y)
      m.seg (moves_frame m) hW ⟨r,hV,l,e,rfl⟩⟩

/-- Constant between `r` and `f r`, as soon as one closing is there. -/
theorem Moves.pow_const (m : Moves S f) (he : e ≠ 0) (h : r ≤ r') (h' : r' ≤ f r) :
    powF f e r' = powF f e r := by
  rw [powF_pos he,powF_pos he]
  refine congrArg iSup (funext fun i => ?_)
  have n := powF_nice m.mono m.le i.1
  refine le_antisymm ?_ (limF_mono n.1 h)
  have up : r' ≤ powF f i.1 r := h'.trans (by
    rw [← powF_zero f r]; exact powF_le m.mono m.le zero_le r)
  refine Ordinal.iSup_le fun k => ?_
  refine ((n.1.iterate _ up).trans_eq (Function.iterate_succ_apply _ _ _).symm).trans ?_
  refine le_trans ?_ (Ordinal.le_iSup (fun k : ℕ => (powF f i.1)^[2^(k+1)] r) (k+1))
  have p := pow_succ 2 (k+1)
  have p1 : 1 ≤ 2^(k+1) := Nat.one_le_two_pow
  exact monotone_nat_of_le_succ (f:=fun k => (powF f i.1)^[k] r)
    (fun k => by rw [Function.iterate_succ_apply']; exact n.2 _) (by omega)

/-- The closing row is a letter of rank `ω`. -/
theorem cap_letter (S : ℕ → Pat) {j : ℕ} (h : 4 ≤ j) (l : 0 < (S j).length) :
    Product.placed S [nodeRow 3 4] j = capStep S j := by
  rw [Product.placed,capStep]
  have h1 : 3 + min (j-3) (j-4+(S j).length) = j := by omega
  have h2 : 4 + (j-4+(S j).length) = j+(S j).length := by omega
  have h3 : 5 + (j-4+(S j).length) = j+(S j).length+1 := by omega
  simp [relabel,mapRow,nodeRow,jump,sh,h1,h2,h3,show j ≠ 0 by omega]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
