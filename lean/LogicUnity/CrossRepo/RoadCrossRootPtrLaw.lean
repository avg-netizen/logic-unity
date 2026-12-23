import LogicUnity.CrossRepo.RoadCrossRootTreeMove

/-!
# CROSS-ROOT: interior pointers at any cut of a closed word

`ptrRows U S S'` is the base `U`, the two segments `S` and `S'`, a row that closes both to `U`, and
a row that points to the cut between them. `Moves.ptr`: its rank is the rank of the row with the
smallest interior pointer, whatever the cut.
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
variable {S S' : ℕ → Pat} {U V X : Pat} {r r' y : O} {f f' g : O → O}

def ptrRows (U : Pat) (S S' : ℕ → Pat) : Pat :=
  closeAt (U ++ S (slot U)) (S' (slot (U ++ S (slot U))) ++
    [nodeRow (slot U) (slot (U ++ Calc.two S S' (slot U)))])

/-- The word after `n+1` copies. -/
def itW (S S' : ℕ → Pat) : ℕ → ℕ → Pat
  | 0 => Calc.two S S'
  | n+1 => Calc.two (capStep (itW S S' n)) S'

noncomputable def itF (f g : O → O) : ℕ → O → O
  | 0 => g ∘ f
  | n+1 => g ∘ limF (itF f g n)

theorem Moves.itW (a : Moves S f) (b : Moves S' g) : ∀ n, Moves (Gen.itW S S' n) (itF f g n)
  | 0 => a.two b
  | n+1 => (a.itW b n).cap.two b

theorem sh_zero (j : ℕ) : sh j 0 = id := by funext m; simp [sh]

theorem seq_one (U V : Pat) : Product.sequence U V 1 = U ++ V := by
  have z : mapRow (sh (slot U) 0) = id := by
    funext t
    rw [sh_zero]
    rcases t with ⟨t,m⟩
    cases t <;> simp [mapRow]
  rw [sequence_step,sequence_zero,Nat.mul_zero,liftAt,z,List.map_id]

theorem ptr_seq (a : Segment S) (b : Segment S') (l : 0 < U.length) : ∀ n : ℕ,
    Product.sequence (U ++ S (slot U)) (S' (slot (U ++ S (slot U))) ++
      [nodeRow (slot U) (slot (U ++ Calc.two S S' (slot U)))]) (n+1) =
      U ++ capStep (Gen.itW S S' n) (slot U)
  | 0 => by
    rw [seq_one,Gen.itW,capStep,Calc.two]
    simp only [slot_add,List.length_append,List.append_assoc]
  | n+1 => by
    have h4 := slot_gt l
    rw [sequence_step,ptr_seq a b l n]
    set j := slot (U ++ S (slot U)) with hj
    have jj : j = slot U + (S (slot U)).length := slot_add _ _
    have pa := a.pos h4
    set d := (S' j ++ [nodeRow (slot U) (slot (U ++ Calc.two S S' (slot U)))]).length*(n+1) with hd
    have q := sequence_slot (U ++ S (slot U)) (S' j ++
      [nodeRow (slot U) (slot (U ++ Calc.two S S' (slot U)))]) (n+1)
    rw [ptr_seq a b l n,← hj,← hd,slot_add] at q
    have len : (S' (j+d)).length = (S' j).length := by
      rw [← b.shift j (by omega) j (by omega) le_rfl d,Above.lift_len]
    have m : slot (U ++ Calc.two S S' (slot U)) = j + (S' j).length := by
      rw [Calc.two,slot_add,List.length_append,← jj]; omega
    rw [lift_append,b.shift j (by omega) j (by omega) le_rfl d,m,
      lift_row (by omega : 3 ≤ j) (by omega : 3 ≤ slot U) (by omega : j ≤ j+(S' j).length),sh,
      if_pos (by omega : slot U < j)]
    rw [Gen.itW,capStep.eq_def (Calc.two _ _),Calc.two,q]
    simp only [List.append_assoc,List.length_append]
    rw [len]
    congr 5
    omega

theorem limF_le (m : Monotone f) (h : ∀ x, f x ≤ f' x) (r : O) : limF f r ≤ limF f' r :=
  Ordinal.iSup_le fun n => (m.iterate_le_of_le h _ r).trans
    (Ordinal.le_iSup (fun n : ℕ => f'^[2^(n+1)] r) n)

theorem Moves.level_le (m : Moves S f) (r : O) : ∀ {a b : ℕ}, a ≤ b →
    (limF^[a] f) r ≤ (limF^[b] f) r := by
  intro a b h
  exact monotone_nat_of_le_succ (f:=fun n => (limF^[n] f) r) (fun n => by
    rw [Function.iterate_succ_apply']; exact (m.capN n).lim_ge r 1) h

theorem itF_ge (a : Moves S f) (b : Moves S' g) : ∀ n r, (limF^[n] (g ∘ f)) r ≤ itF f g n r
  | 0, _ => le_rfl
  | n+1, r => by
    rw [Function.iterate_succ_apply']
    exact (limF_le ((a.two b).capN n).mono (itF_ge a b n) r).trans (b.le _)

theorem itF_le (a : Moves S f) (b : Moves S' g) : ∀ n r, itF f g n r ≤ (limF^[2*n] (g ∘ f)) r
  | 0, _ => le_rfl
  | n+1, r => by
    have m := a.two b
    have h1 : limF (itF f g n) r ≤ (limF^[2*n+1] (g ∘ f)) r := by
      rw [Function.iterate_succ_apply']
      exact limF_le (a.itW b n).mono (itF_le a b n) r
    have h2 : ∀ x, g x ≤ (limF^[2*n+1] (g ∘ f)) x := fun x =>
      (b.mono (a.le x)).trans (m.level_le x (Nat.zero_le _))
    have k := m.capN (2*n+1)
    refine (b.mono h1).trans ((h2 _).trans ?_)
    rw [show 2*(n+1) = 2*n+1+1 by ring,
      congrFun (Function.iterate_succ_apply' limF (2*n+1) (g ∘ f)) r]
    exact k.lim_ge r 2

/-- **The cut does not matter.** -/
theorem Moves.ptr (a : Moves S f) (b : Moves S' g) (hU : Block U r) (l : 0 < U.length)
    (e : (ω:O)^r = r) (h : Block (opRows .inn U (Calc.two S S' (slot U))) y) :
    Block (ptrRows U S S') y := by
  have m := a.two b
  rw [hasRankRaw_unique h.rank (m.inner hU l e).rank]
  have step : ∀ n : ℕ, Block (Product.sequence (U ++ S (slot U)) (S' (slot (U ++ S (slot U))) ++
      [nodeRow (slot U) (slot (U ++ Calc.two S S' (slot U)))]) (2^(n+1)))
      (limF (itF f g (2^(n+1)-1)) r) := fun n => by
    have q := ptr_seq a.seg b.seg l (2^(n+1)-1)
    rw [Nat.sub_add_cancel Nat.one_le_two_pow] at q
    rw [q]
    exact ((a.itW b _).cap.run hU l e).1
  have one : Block ((U ++ S (slot U)) ++ (S' (slot (U ++ S (slot U))) ++
      [nodeRow (slot U) (slot (U ++ Calc.two S S' (slot U)))])) (limF (itF f g 0) r) := by
    have q := ((a.itW b 0).cap.run hU l e).1
    rwa [← ptr_seq a.seg b.seg l 0,seq_one] at q
  have c := Block.close one (by simp) step
  have s : (⨆ n : ℕ, limF (itF f g (2^(n+1)-1)) r) = ⨆ n : ℕ, (limF^[2^(n+1)] (g ∘ f)) r := by
    refine le_antisymm (Ordinal.iSup_le fun n => ?_) (Ordinal.iSup_le fun n => ?_)
    · refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => (limF^[2^(n+1)] (g ∘ f)) r) (n+1))
      refine (limF_le (a.itW b _).mono (itF_le a b _) r).trans ?_
      rw [← Function.iterate_succ_apply' limF]
      have p := pow_succ 2 (n+1)
      have p1 : 1 ≤ 2^(n+1) := Nat.one_le_two_pow
      exact m.level_le r (by omega)
    · refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => limF (itF f g (2^(n+1)-1)) r) n)
      obtain ⟨t,ht⟩ : ∃ t, 2^(n+1) = t+1 := ⟨2^(n+1)-1,(Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
      rw [ht,Nat.add_sub_cancel,Function.iterate_succ_apply']
      exact limF_le (m.capN t).mono (itF_ge a b t) r
  rw [← s]
  exact c

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
