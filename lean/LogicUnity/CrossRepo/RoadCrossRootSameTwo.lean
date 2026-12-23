import LogicUnity.CrossRepo.RoadCrossRootSameLex

/-!
# CROSS-ROOT: two cuts of one word, each with any list of rows

`rowOrd_cuts`: for rows to the cut only, the computed exponent is that of the marked cut. `rowOrd_order`: two cuts with
their lists of rows compare by the number of enclosing starts first, then lexicographically by the counts.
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
theorem splitR_cuts : ∀ v : ℕ, splitR (List.replicate v 0) = (v,[])
  | 0 => rfl
  | v+1 => by rw [List.replicate_succ,splitR,splitR_cuts v]

theorem outS_cuts (n v : ℕ) : outS n (List.replicate v 0) = (List.replicate v 0,0) := by
  have h : List.replicate v 0 = [] ∨ ∃ k t, t ≤ n ∧ List.replicate v 0 = k ++ [t] := by
    cases v with
    | zero => exact .inl rfl
    | succ v => exact .inr ⟨List.replicate v 0,0,Nat.zero_le _,List.replicate_succ'⟩
  have p := outS_eq h 0
  rwa [List.replicate_zero,List.append_nil] at p

/-- **Agreement** with the marked cut. -/
theorem rowOrd_cuts (n z v : ℕ) : (rowOrd n z (List.replicate v 0)).repr = (rpN n (z+v)).repr := by
  have e : (ω:O)^((z+1 : ℕ):O)*(ω:O)^((v:ℕ):O) = (ω:O)^((z+v+1 : ℕ):O) := by
    rw [← opow_add,show z+v+1 = z+1+v by omega,Nat.cast_add (z+1) v]
  rw [rowOrd,outS_cuts,addN_repr,natN_repr,Nat.cast_zero,add_zero,rpN_repr]
  cases n with
  | zero => rw [exN,splitR_cuts,mulN_repr,powN_repr,powN_repr,natN_repr,natN_repr,e]; rfl
  | succ n =>
    rw [exN,splitR_cuts,exN_nil,powN_repr,mulN_repr,powN_repr,powN_repr,natN_repr,natN_repr,e]; rfl

/-- Add the earlier rows to the count for the cut. -/
def addZ1 (z : ℕ) : List ℕ → List ℕ
  | [] => []
  | k::l => (z+k)::l

theorem cvO_shift (z : ℕ) : ∀ l : List ℕ, 2 ≤ l.length →
    cvO l ((ω:O)^((z+1 : ℕ):O)) = cvO (addZ1 z l) ((ω:O)^((1 : ℕ):O)) := by
  have e : ∀ k : ℕ, (ω:O)^((z+1 : ℕ):O)*(ω:O)^((k:ℕ):O) = (ω:O)^((1 : ℕ):O)*(ω:O)^((z+k : ℕ):O) := fun k => by
    rw [← opow_add,← opow_add,← Nat.cast_add,← Nat.cast_add,show z+1+k = 1+(z+k) by omega]
  intro l h
  match l, h with
  | [k,u], _ => rw [addZ1,cvO,cvO,e]
  | k::a::b::l, _ => rw [addZ1,cvO,cvO,e]

theorem cvN_len (n : ℕ) (r : List ℕ) : (cvN n r).length = n+2 := by
  rw [cvN,List.length_append,cvE_len]; rfl
theorem addZ1_len (z : ℕ) (l : List ℕ) : (addZ1 z l).length = l.length := by cases l <;> rfl

theorem rowOrd_val (n z : ℕ) (r : List ℕ) :
    (rowOrd n z r).repr = cvO (addZ1 z (cvN n r)) ((ω:O)^((1 : ℕ):O)) := by
  rw [← cvO_shift z _ (by rw [cvN_len]; omega),rowOrd,addN_repr,natN_repr,cvE_val,powN_repr,natN_repr]; rfl

theorem cvO_lt_iff {l l' : List ℕ} {y : O} (e : l.length = l'.length) (h : 1 < l.length) (y0 : 0 < y) :
    cvO l y < cvO l' y ↔ lexB l l' = true := by
  refine ⟨fun q => ?_,cvO_lt e h y0⟩
  cases x : lexB l l' with
  | true => rfl
  | false =>
    rcases lexB_total e x with x|x
    · rw [x] at q; exact absurd q (lt_irrefl _)
    · exact absurd (q.trans (cvO_lt e.symm (e ▸ h) y0 x)) (lt_irrefl _)

/-- More rows to the cut than in `r` beat `r`. -/
theorem rowOrd_upper (n z : ℕ) (r : List ℕ) : ∃ v, (rowOrd n z r).repr < (rpN n v).repr := by
  have q : ∃ k l, cvN n r = k::l := by
    cases e : cvN n r with
    | nil => have := cvN_len n r; rw [e] at this; simp at this
    | cons k l => exact ⟨k,l,rfl⟩
  obtain ⟨k,l,e⟩ := q
  have c : ∃ l', cvN n (List.replicate (k+1) 0) = (k+1)::l' := by
    rw [cvN,outS_cuts]
    cases n with
    | zero => exact ⟨[0],by rw [cvE,splitR_cuts]; rfl⟩
    | succ n => exact ⟨cvE n [] ++ [0],by rw [cvE,splitR_cuts]; rfl⟩
  obtain ⟨l',c⟩ := c
  refine ⟨z+(k+1),?_⟩
  rw [← rowOrd_cuts,rowOrd_val,rowOrd_val]
  refine cvO_lt (by rw [addZ1_len,addZ1_len,cvN_len,cvN_len]) (by rw [addZ1_len,cvN_len]; omega)
    (opow_pos _ omega0_pos) ?_
  rw [e,c,addZ1,addZ1,lexB,Bool.or_eq_true,decide_eq_true_eq]
  exact .inl (by omega)

theorem lexB_zero : ∀ l : List ℕ, lexB l (List.replicate l.length 0) = false
  | [] => rfl
  | a::l => by
    rw [List.length_cons,List.replicate_succ,lexB,lexB_zero l,Bool.and_false,Bool.or_false]
    exact decide_eq_false (Nat.not_lt_zero a)

theorem cvE_nil : ∀ n : ℕ, cvE n [] = List.replicate (n+1) 0
  | 0 => rfl
  | n+1 => by rw [cvE,List.replicate_succ,← cvE_nil n]; rfl

/-- The list without rows is the least. -/
theorem rowOrd_lower (n z : ℕ) (r : List ℕ) : (rpN n z).repr ≤ (rowOrd n z r).repr := by
  have e : (rpN n z).repr = (rowOrd n z []).repr := (rowOrd_cuts n z 0).symm
  rw [e]
  refine not_lt.mp fun q => ?_
  have q := (rowOrd_lt_iff n z r []).mp (by
    have c := NONote.cmp_compares (rowOrd n z r) (rowOrd n z [])
    cases x : NONote.cmp (rowOrd n z r) (rowOrd n z []) with
    | lt => rfl
    | eq => rw [x] at c; have c : rowOrd n z r = rowOrd n z [] := c; rw [c] at q; exact absurd q (lt_irrefl _)
    | gt =>
      rw [x] at c
      have c : (rowOrd n z []).repr < (rowOrd n z r).repr := c
      exact absurd (q.trans c) (lt_irrefl _))
  have nil : cvN n [] = List.replicate (cvN n r).length 0 := by
    rw [cvN_len,cvN,show outS n [] = ([],0) from rfl,cvE_nil,List.replicate_succ' (n:=n+1)]
  rw [nil,lexB_zero] at q
  cases q

/-- **The full order** for two cuts with any lists of rows: the enclosing starts, then the counts. -/
theorem rowOrd_order (n n' z z' : ℕ) (r r' : List ℕ) : (rowOrd n z r).repr < (rowOrd n' z' r').repr ↔
    n < n' ∨ n = n' ∧ lexB (addZ1 z (cvN n r)) (addZ1 z' (cvN n' r')) = true := by
  have far : ∀ {n n' z z' : ℕ} {r r' : List ℕ}, n < n' → (rowOrd n z r).repr < (rowOrd n' z' r').repr := by
    intro n n' z z' r r' l
    obtain ⟨v,h⟩ := rowOrd_upper n z r
    exact (h.trans (rpN_depth l v z')).trans_le (rowOrd_lower n' z' r')
  rcases Nat.lt_trichotomy n n' with l|rfl|l
  · exact ⟨fun _ => .inl l,fun _ => far l⟩
  · rw [rowOrd_val,rowOrd_val,cvO_lt_iff (by rw [addZ1_len,addZ1_len,cvN_len,cvN_len])
      (by rw [addZ1_len,cvN_len]; omega) (opow_pos _ omega0_pos)]
    exact ⟨fun h => .inr ⟨rfl,h⟩,fun h => (h.resolve_left (lt_irrefl n)).2⟩
  · refine ⟨fun h => absurd (h.trans (far l)) (lt_irrefl _),fun h => ?_⟩
    omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
