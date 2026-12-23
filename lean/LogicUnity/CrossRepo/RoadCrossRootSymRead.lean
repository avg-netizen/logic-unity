import LogicUnity.CrossRepo.RoadCrossRootSymDesc
import LogicUnity.CrossRepo.RoadCrossRootWalkInverse
import LogicUnity.CrossRepo.RoadCrossRootJointWide

/-!
# CROSS-ROOT: reading descriptions from tapes, for closings iterated to any depth

* `symD`: the reader. It undoes one closing at a time; its leaves are the recognized Mixed
  tapes and the assembled blocks of epsilon rank.
* `symD_sound`: whatever it returns describes the block.
* `SymBase`: the closure of the leaves under the four rules; `SymBase.found`: the reader
  returns on all of it.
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Ev Some')
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (expo pathLeaf Ex)

local notation "εF" => (fun a : O => ε_ a)

variable {U V : Pat} {D : Desc} {x : O} {fuel k : ℕ}

def epsAtom : Compose.Tm → Option Desc
  | .ep f .z => some (.low f)
  | _ => none

def leafD (fuel : ℕ) (U : Pat) : Option Desc :=
  ((describe (epsStep 5) (stem ++ U)).map fun w => .tail w []).orElse fun _ =>
    (expo (pathLeaf epsStep fuel) (U.length+1) U).bind epsAtom

def oneD (rec : Pat → Option Desc) (U : Pat) : Option Desc :=
  (stepS (segOf (stem ++ U))).bind fun pq =>
    (parseS (gStep pq.1 pq.2) ((segOf (stem ++ U)).length+1) (slot (baseOf (stem ++ U)))
      (segOf (stem ++ U)) []).bind fun e =>
      if pq.1.lv4.isSome = true ∧ pq.2.lv4.isSome = true ∧
          U = closeAt (baseOf (stem ++ U))
            (e.den (advAtoms (gStep pq.1 pq.2) LX) (slot (baseOf (stem ++ U)))) then
        (rec (baseOf (stem ++ U))).map fun D =>
          headD pq.1 pq.2 (ansSum (idxD pq.1 pq.2 D) e)
      else none

def epsD (fuel : ℕ) (rec : Pat → Option Desc) (U : Pat) : Option Desc :=
  (parseSeg (fun _ : Unit => epsStep) (fun _ => ()) (baseOf (stem ++ U))
    (segOf (stem ++ U)) fuel).bind fun e =>
      if U = closeAt (baseOf (stem ++ U))
          (e.den (fun _ => epsStep) (slot (baseOf (stem ++ U)))) then
        (rec (baseOf (stem ++ U))).map (Desc.add (wDigit e.ht))
      else none

def innRows (V : Pat) : Pat :=
  closeAt (V ++ [BOGainMultiplication.stub (slot V)]) [nodeRow (slot V) (slot V + 1)]

def innD (rec : Pat → Option Desc) (U : Pat) : Option Desc :=
  if U = innRows (baseOf (stem ++ U)).dropLast then
    (rec (baseOf (stem ++ U)).dropLast).map (Desc.add omegaNote)
  else none

def innGRows (V : Pat) (p q : Src) : Pat :=
  closeAt (V ++ gStep p q (slot V)) [nodeRow (slot V) (slot (V ++ gStep p q (slot V)))]

def innGD (rec : Pat → Option Desc) (U : Pat) : Option Desc :=
  (stepS (segOf (stem ++ U).dropLast)).bind fun pq =>
    if pq.1.lv4.isSome = true ∧ pq.2.lv4.isSome = true ∧
        U = innGRows (baseOf (stem ++ U).dropLast) pq.1 pq.2 then
      (rec (baseOf (stem ++ U).dropLast)).map fun D =>
        headD pq.1 pq.2 (cnfAdd (idxD pq.1 pq.2 D) [(none,omegaNote)])
    else none

/-- **The reader.** -/
def symD (fuel : ℕ) : ℕ → Pat → Option Desc
  | 0, _ => none
  | k+1, U => (leafD fuel U).orElse fun _ => (oneD (symD fuel k) U).orElse fun _ =>
      (epsD fuel (symD fuel k) U).orElse fun _ => (innD (symD fuel k) U).orElse fun _ =>
        innGD (symD fuel k) U

/-! ## Soundness -/

theorem reads_low {f : NONote} (b : Block U (ε_ f.repr)) : Reads U (.low f) := by
  refine ⟨b,trivial,?_⟩
  by_contra q
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos q)
  exact (one_lt_omega0.trans (omega0_lt_epsilon _)).ne (hasRankRaw_unique unit.rank b.rank)

theorem leafD_sound (h : leafD fuel U = some D) : Reads U D := by
  unfold leafD at h
  cases e : describe (epsStep 5) (stem ++ U) with
  | some w =>
    rw [e] at h
    obtain rfl := Option.some.inj h
    exact reads_described e
  | none =>
    rw [e] at h
    obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp (show (expo (pathLeaf epsStep fuel)
      (U.length+1) U).bind epsAtom = some D from h)
    have r := Compose.Tm.expo_reads (fun h => Compose.Tm.pathLeaf_sound epsilon_jump fuel h) _ hA
    unfold epsAtom at h
    split at h
    · obtain rfl := Option.some.inj h
      have b := r.2
      simp only [Compose.Tm.val,add_zero,Compose.Tm.eps_fix] at b
      exact reads_low b
    · cases h

theorem orElse_split {α : Type} {a : Option α} {b : Unit → Option α} {r : α}
    (h : a.orElse b = some r) : a = some r ∨ b () = some r := by
  cases a
  · exact .inr h
  · exact .inl h

theorem symD_sound : ∀ (k : ℕ) {U : Pat} {D : Desc}, symD fuel k U = some D → Reads U D
  | 0, _, _, h => by cases h
  | k+1, U, D, h => by
    have ih := @symD_sound k
    unfold symD at h
    rcases orElse_split h with h|h
    · exact leafD_sound h
    rcases orElse_split h with h|h
    · unfold oneD at h
      obtain ⟨pq,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      next c =>
        obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
        have r := (ih hE).close e c.1 c.2.1
        rwa [← c.2.2] at r
      next => cases h
    rcases orElse_split h with h|h
    · unfold epsD at h
      obtain ⟨e,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      next c =>
        obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
        have r := (ih hE).eps e
        rwa [← c] at r
      next => cases h
    rcases orElse_split h with h|h
    · unfold innD at h
      split at h
      next c =>
        obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
        have r := (ih hE).epsInner
        change Reads (innRows _) _ at r
        rwa [← c] at r
      next => cases h
    · unfold innGD at h
      obtain ⟨pq,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      next c =>
        obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
        have r := (ih hE).inner c.1 c.2.1
        change Reads (innGRows _ _ _) _ at r
        rwa [← c.2.2] at r
      next => cases h

/-! ## The class -/

/-- The closure of the recognized Mixed tapes and the assembled blocks of epsilon rank under
the four rules, as row lists over the stem. -/
inductive SymBase : Pat → Prop
  | mixed {U : Pat} (r : recognized epsStep (stem ++ U) = true) : SymBase U
  | small {U : Pat} {x : O} (a : Assembled U x) (e : (ω:O)^x = x) : SymBase U
  | close {U : Pat} {p q : Src} (h : SymBase U) (e : SegE (Option Src))
      (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) :
      SymBase (closeAt U (e.den (advAtoms (gStep p q) LX) (slot U)))
  | eps {U : Pat} (h : SymBase U) (e : SegE Unit) :
      SymBase (closeAt U (e.den (fun _ => epsStep) (slot U)))
  | epsInner {U : Pat} (h : SymBase U) : SymBase (innRows U)
  | inner {U : Pat} {p q : Src} (h : SymBase U) (lp : p.lv4.isSome = true)
      (lq : q.lv4.isSome = true) : SymBase (innGRows U p q)

theorem orElse_some {α : Type} {a : Option α} {b : Unit → Option α}
    (h : (b ()).isSome = true) : (a.orElse b).isSome = true := by
  cases a
  · exact h
  · rfl

theorem orElse_some' {α : Type} {a : Option α} {b : Unit → Option α}
    (h : a.isSome = true) : (a.orElse b).isSome = true := by
  cases a
  · cases h
  · rfl

theorem close_len (U S : Pat) : (closeAt U S).length = U.length + S.length + 1 := by
  simp [closeAt,Nat.add_assoc]

theorem baseOf_innRows (U : Pat) : (baseOf (stem ++ innRows U)).dropLast = U := by
  rw [innRows,baseOf_close,List.dropLast_concat]

theorem drop_innG (U : Pat) (p q : Src) :
    (stem ++ innGRows U p q).dropLast = stem ++ closeAt U (gStep p q (slot U)) := by
  have h : stem ++ innGRows U p q =
      (stem ++ closeAt U (gStep p q (slot U))) ++
        [nodeRow (slot (U ++ gStep p q (slot U)))
          (slot ((U ++ gStep p q (slot U)) ++
            [nodeRow (slot U) (slot (U ++ gStep p q (slot U)))]))] := by
    simp only [innGRows,closeAt,List.append_assoc]
  rw [h,List.dropLast_concat]

/-- **The reader returns on the whole class.** -/
theorem SymBase.found (h : SymBase U) :
    ∃ N, ∀ fuel, N ≤ fuel → ∀ k, U.length < k → (symD fuel k U).isSome = true := by
  induction h with
  | @mixed U r =>
    refine ⟨0,fun fuel _ k lk => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    unfold symD
    refine orElse_some' (orElse_some' ?_)
    rw [Option.isSome_map]
    exact r
  | @small U x a e =>
    have b := a.block
    obtain ⟨_,hb,_⟩ := a
    obtain ⟨N,ex⟩ := Compose.Tm.builds_ex hb
    refine ⟨N,fun fuel hf k lk => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    unfold symD
    refine orElse_some' (orElse_some ?_)
    obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp (ex fuel hf _ (Nat.lt_succ_self _))
    have r := Compose.Tm.expo_reads
      (fun h => Compose.Tm.pathLeaf_sound epsilon_jump fuel h) _ hA
    have v : Compose.Tm.val A = x := r.unique (by rw [e]; exact b)
    obtain ⟨f,rfl⟩ := Compose.Tm.eps_form r.1 (by rw [v,e])
    change ((expo (pathLeaf epsStep fuel) (U.length+1) U).bind epsAtom).isSome = true
    rw [show expo (pathLeaf epsStep fuel) (U.length+1) U = some (.ep f .z) from hA]
    rfl
  | @close U p q h e lp lq ih =>
    obtain ⟨N,ih⟩ := ih
    refine ⟨N,fun fuel hf k lk => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    rw [close_len] at lk
    obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp (ih fuel hf k (by omega))
    have l4 : 4 ≤ slot U := by rw [slot_eq]; omega
    obtain ⟨e',pe,de⟩ := parseS_complete (gStep_head p q) (gStep_stepK p q) l4 e
    unfold symD
    refine orElse_some (orElse_some' ?_)
    unfold oneD
    rw [segOf_close,baseOf_close,stepS_complete,Option.bind_some]
    dsimp only
    rw [pe,Option.bind_some,if_pos ⟨lp,lq,by rw [de]⟩,hD]
    rfl
  | @eps U h e ih =>
    obtain ⟨N,ih⟩ := ih
    refine ⟨max N (segCode e+1),fun fuel hf k lk => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    rw [close_len] at lk
    obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp (ih fuel (by omega) k (by omega))
    have ps : (parseSeg (fun _ : Unit => epsStep) (fun _ => ()) U
        (e.den (fun _ => epsStep) (slot U)) fuel).isSome = true := by
      refine firstSome_hits (c:=segCode e) ?_ (by omega)
      rw [segCode_spec e _ le_rfl,if_pos rfl]
      rfl
    obtain ⟨e',pe⟩ := Option.isSome_iff_exists.mp ps
    have de := parseSeg_sound pe
    unfold symD
    refine orElse_some (orElse_some (orElse_some' ?_))
    unfold epsD
    rw [segOf_close,baseOf_close,pe,Option.bind_some,if_pos (by rw [de]),hD]
    rfl
  | @epsInner U h ih =>
    obtain ⟨N,ih⟩ := ih
    refine ⟨N,fun fuel hf k lk => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    have lk' : U.length < k := by
      rw [innRows,close_len,List.length_append] at lk
      omega
    obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp (ih fuel hf k lk')
    unfold symD
    refine orElse_some (orElse_some (orElse_some (orElse_some' ?_)))
    unfold innD
    rw [baseOf_innRows,if_pos rfl,hD]
    rfl
  | @inner U p q h lp lq ih =>
    obtain ⟨N,ih⟩ := ih
    refine ⟨N,fun fuel hf k lk => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    have lk' : U.length < k := by
      rw [innGRows,close_len,List.length_append] at lk
      omega
    obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp (ih fuel hf k lk')
    unfold symD
    refine orElse_some (orElse_some (orElse_some (orElse_some ?_)))
    unfold innGD
    have st : stepS (gStep p q (slot U)) = some (p,q) := stepS_complete p q (.atom none) _
    rw [drop_innG,segOf_close,baseOf_close,st,Option.bind_some]
    dsimp only
    rw [if_pos ⟨lp,lq,rfl⟩,hD]
    rfl

theorem SymBase.reads (h : SymBase U) : ∃ D, Reads U D := by
  obtain ⟨N,f⟩ := h.found
  obtain ⟨D,e⟩ := Option.isSome_iff_exists.mp (f N le_rfl _ (Nat.lt_succ_self _))
  exact ⟨D,symD_sound _ e⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
