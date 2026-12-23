import LogicUnity.CrossRepo.RoadCrossRootPlainRootBase
import LogicUnity.CrossRepo.RoadCrossRootMainComp

/-! # Tapes with one root: the second comparison

`careful_eq`: on valid tapes `careful` is `ncmp` of the library. `carefulProgram`: `ncmp` is computable. `carefulSound`, `carefulAnswers`, `ifRanked`: by `ncmp_sound`, `ncmp_total`, `law_tame`,
`limR_law`, `five_wrong` and `four_no_answer`. -/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot

open PlainMain hiding isName_iff
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc (stableOK stableOK_iff)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open BOPath.Notation (pathOf)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
private abbrev LValid := RawBLPWellFormed.Valid
variable {P Q R U A B : Tape} {xs ys zs : List ℕ} {a b x y : O} {i j k : ℕ}

/-! ## Agreement -/

theorem next_eq (v : Ok P) : PlainRoot.onlyCall P = Unst.next P := by rw [PlainRoot.onlyCall,Unst.next,v.call_raw]
theorem quiet_iff (v : Ok P) : (rule P = 2 ∨ rule P = 5) ↔ quiet P = true := by
  rw [quiet,decide_eq_true_eq,v.M_iff,v.del_iff]; exact or_comm
theorem next_ok (v : Ok P) : Ok (Unst.next P) := v.child 0
theorem succ_ok (v : Ok P) (c : Raw.case P = .successor) : Ok P.dropLast := v.step (i:=0) (by simp [rawStep,c])
theorem same_eq : ∀ (k : ℕ) {P Q : Tape}, Ok P → Ok Q → same k P Q = sameB k P Q
  | 0, _, _, _, _ => rfl
  | k+1, P, Q, v, w => by
    rw [same,sameB]
    simp only [quiet_iff v,quiet_iff w,v.succ_iff,w.succ_iff,next_eq v,next_eq w]
    split
    · rfl
    split
    · exact same_eq k (next_ok v) w
    split
    · exact same_eq k v (next_ok w)
    split
    · rename_i c; exact same_eq k (succ_ok v c.1) (succ_ok w c.2)
    · rfl
theorem carry_eq : ∀ (k : ℕ) {P Q : Tape} (xs : List ℕ), Ok P → Ok Q → sameB k P Q = true → PlainRoot.carry k P Q xs = Unst.carry k P Q xs
  | 0, _, _, _, _, _, _ => rfl
  | k+1, P, Q, xs, v, w, h => by
    rw [sameB] at h
    unfold PlainRoot.carry Unst.carry
    simp only [quiet_iff v,quiet_iff w,next_eq v,next_eq w]
    split
    · rfl
    rename_i e
    rw [if_neg e] at h
    split
    · rename_i q; rw [if_pos q] at h; exact carry_eq k _ (next_ok v) w h
    rename_i q
    rw [if_neg q] at h
    split
    · rename_i q'; rw [if_pos q'] at h; rw [carry_eq k _ v (next_ok w) h]
    rename_i q'
    rw [if_neg q'] at h
    split at h
    · rename_i c
      cases xs with
      | nil => rfl
      | cons i xs => dsimp only; rw [carry_eq k _ (succ_ok v c.1) (succ_ok w c.2) h]
    · cases h
theorem hits_eq (v : Ok A) (w : Ok B) (z : ℕ) : hits A B z = hitB A B z := by
  unfold hits hitB
  change (match pathOf z with | [] => false | f::ws => match arrive B ws with | none => false | some W => same f A W) = _
  cases pathOf z with
  | nil => rfl
  | cons f ws =>
    dsimp only
    rw [arrive_ok ws w]
    cases e : walk rawStep B ws with
    | none => rfl
    | some W => exact same_eq f v (w.along e)
theorem shift_eq (v : Ok A) (w : Ok B) {z : ℕ} (h : hitB A B z = true) (xs : List ℕ) : PlainRoot.shift A B z xs = Unst.shift A B z xs := by
  unfold PlainRoot.shift Unst.shift
  unfold hitB at h
  change (match pathOf z with | [] => xs | f::ws => ws ++ PlainRoot.carry f A ((arrive B ws).getD []) xs) = _
  revert h
  cases pathOf z with
  | nil => intro _; rfl
  | cons f ws =>
    dsimp only
    rw [arrive_ok ws w]
    cases e : walk rawStep B ws with
    | none => intro h; cases h
    | some W => intro h; simp only [Option.getD_some]; rw [carry_eq f _ v (w.along e) h]
theorem stable_ok (v : Ok P) : Stable P ↔ stableOK P = true := by
  rcases v with v|rfl
  · exact (stable_iff (valid_iff.mpr v)).trans (stableOK_iff v).symm
  · refine iff_of_true (fun R i h => ?_) (by decide +kernel)
    have := h.1; have := h.2.1; simp at this; omega
/-- **The second comparison is that of the library.** -/
theorem careful_eq : ∀ (k : ℕ) {P : Tape} (xs ys : List ℕ), Ok P → careful k P xs ys = ncmp k P xs ys
  | 0, _, _, _, _ => rfl
  | k+1, P, xs, ys, v => by
    unfold careful ncmp
    simp only [stable_ok v]
    split
    · exact congrArg some (earlier_ok v)
    cases xs with
    | nil => rfl
    | cons i xs =>
      cases ys with
      | nil => rfl
      | cons j ys =>
        dsimp only
        rw [v.call_raw i,v.call_raw j]
        split
        · exact careful_eq k _ _ (v.child i)
        have hA := v.child i
        have hB := v.child j
        generalize (rawStep P i).getD [] = A at hA
        generalize (rawStep P j).getD [] = B at hB
        simp only [hits_eq hA hB,hits_eq hB hA]
        cases hz : (List.range k).find? fun z => hitB A B z || hitB B A z with
        | none => rfl
        | some z =>
        have hit := List.find?_some hz
        rw [Bool.or_eq_true] at hit
        dsimp only
        split
        · rename_i q; rw [shift_eq hA hB q]; exact careful_eq k _ _ hB
        · rename_i q; rw [shift_eq hB hA (hit.resolve_left q)]; exact careful_eq k _ _ hA

/-! ## Computability -/

@[rcomp] theorem c_quiet : Computable fun p : Tape => quiet p := by comp
@[rcomp] theorem c_next : Computable fun p : Tape => Unst.next p := by comp
@[rcomp] theorem c_sameB : Computable fun p : ℕ × Tape × Tape => sameB p.1 p.2.1 p.2.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_carry : Computable fun p : ℕ × Tape × Tape × List ℕ => Unst.carry p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_pathOf : Computable fun z : ℕ => pathOf z := BOPath.Primitive.paths.to_comp
@[rcomp] theorem c_walk : Computable fun p : Tape × List ℕ => walk rawStep p.1 p.2 := BOPath.Primitive.walks.to_comp
@[rcomp] theorem c_hitB : Computable fun p : Tape × Tape × ℕ => hitB p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_shift : Computable fun p : Tape × Tape × ℕ × List ℕ => Unst.shift p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp
@[rcomp] theorem c_scan₂ : Computable fun p : Tape × Tape × List ℕ × List ℕ => scan₂ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have xs : Primrec fun p : Tape × Tape × List ℕ × List ℕ => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ys : Primrec fun p : Tape × Tape × List ℕ × List ℕ => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (BOPath.Primitive.compare_pr (Primrec.nat_add.comp (Primrec.list_length.comp xs) (Primrec.list_length.comp ys)) Primrec.fst (Primrec.fst.comp Primrec.snd) xs ys).to_comp
@[rcomp] theorem c_ncmp : Computable fun p : ℕ × Tape × List ℕ × List ℕ => ncmp p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp_rec fun p => p.1

/-! ## The statements -/

theorem carefulProgram : CarefulProgram :=
  ⟨fun q => ncmp q.1.1 q.1.2 q.2.1 q.2.2,
    c_ncmp.comp ((Computable.fst.comp Computable.fst).pair ((Computable.snd.comp Computable.fst).pair Computable.snd)),
    fun k _ xs ys v => (careful_eq k xs ys (.inl (valid_iff.mp v))).symm⟩
theorem carefulSound : CarefulSound := fun P x v r k xs ys t a b h h' e => by
  have w := valid_iff.mp v
  exact ncmp_sound k w ⟨_,(PlainMain.rank_iff w).mp r⟩ ((denotes_iff w).mp h) ((denotes_iff w).mp h') ((careful_eq k xs ys (.inl w)).symm.trans e)
theorem answers_law (w : LValid P) (r : Ranked P) (h : Law P) : Answers P := fun xs ys a b m n => by
  obtain ⟨N,hN⟩ := ncmp_total w r h ((denotes_iff w).mp m) ((denotes_iff w).mp n)
  exact ⟨N,fun k hk => by rw [careful_eq k xs ys (.inl w)]; exact hN k hk⟩
theorem carefulAnswers : CarefulAnswers :=
  ⟨fun P x v r c => by
    have w := valid_iff.mp v
    exact answers_law w ⟨_,(PlainMain.rank_iff w).mp r⟩ (law_tame ((calm_iff w).mp c)),
    answers_law limR_valid ⟨_,limR_rank⟩ limR_law⟩
theorem ifRanked : IfRanked := by
  constructor
  · intro c h r
    have v : LValid (rootFive c) := by rcases h with rfl|rfl; exacts [rootF_valid.1,rootF_valid.2]
    have h : rootFive c = rootF 3 ∨ rootFive c = rootF 4 := by rcases h with rfl|rfl; exacts [.inl rfl,.inr rfl]
    obtain ⟨xs,ys,_,a,_,h1,h2,h3,_⟩ := five_wrong h ((ranked_iff v).mp r)
    exact ⟨xs,ys,a,(denotes_iff v).mpr h1,(denotes_iff v).mpr h2,(earlier_eq v).trans h3⟩
  · intro r
    have v := rootF_valid.2
    obtain ⟨_,_,xs,ys,a,b,h1,h2,h3⟩ := four_no_answer ((ranked_iff v).mp r)
    exact ⟨_,_,a,b,(denotes_iff v).mpr h1,(denotes_iff v).mpr h2,fun k => (careful_eq k _ _ (.inl v)).trans (h3 k)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot
