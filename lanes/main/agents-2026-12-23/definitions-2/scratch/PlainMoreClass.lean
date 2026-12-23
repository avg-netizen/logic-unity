import PlainMoreRows
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootUniqGap

/-! # Canonical and shortest tapes of the recursive class: agreement and proofs

First `canonF_computable` (the canonical tape of the library is a computable function) and `firstS_computable` (search for a shortest tape). Then the translation of
`Expr`, `Sums` into the expressions of the library: `after_eq`, `expr_rows`, `ok_expr`, `index_iff`, `canonical_eq`; `canonKnown`, `canonRank`, `shortestKnown`,
`shortestLow`. -/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Walk Calc.Gen Open
open PointerCover.Stack (Expr Cnf)
@[rcomp] theorem c_cutW : Computable fun p : ONote => cutW p := by comp_rec fun p => onSize p
section
variable {β γ τ σ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] [Primcodable σ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
@[rcomp] theorem c_replicate : Computable fun p : ℕ × σ => List.replicate p.1 p.2 :=
  (map_comp (l:=fun p : ℕ × σ => List.range p.1) (g:=fun p _ => p.2) (Primrec.list_range.to_comp.comp .fst) (Computable.snd.comp .fst)).of_eq fun p => by
    simp
end
def nfx (e : ONote) : ONote := if nfB e = true then e else .zero
theorem nfx_nf (e : ONote) : (nfx e).NF := by
  unfold nfx; split
  next h => exact nfB_iff.mp h
  next => exact ONote.NF.zero
@[rcomp] theorem c_nfx : Computable fun p : ONote => nfx p := by comp
def nfd (e : ONote) : NONote := ⟨nfx e,nfx_nf e⟩
@[rcomp] theorem c_nfd : Computable fun p : ONote => nfd p := by comp
theorem nfd_eq (e : ONote) : (dite e.NF (fun h => (⟨e,h⟩ : NONote)) fun _ => (0 : NONote)) = nfd e := by
  apply Subtype.ext
  change _ = nfx e
  unfold nfx
  by_cases h : e.NF
  · rw [dif_pos h,if_pos (nfB_iff.mpr h)]
  · rw [dif_neg h,if_neg fun k => h (nfB_iff.mp k)]; rfl
def noteD : ONote → Cnf
  | .zero => []
  | .oadd e n a => List.replicate n (none,nfd e) ++ noteD a
theorem noteD_eq : ∀ f, noteC f = noteD f
  | .zero => rfl
  | .oadd e n a => by
    rw [noteC,noteD,noteD_eq a]
    exact congrArg (fun x : NONote => List.replicate (n:ℕ) ((none : Option Expr),x) ++ noteD a) (nfd_eq e)
@[rcomp] theorem c_noteD : Computable fun p : ONote => noteD p := by comp_rec fun p => onSize p
@[rcomp] theorem c_noteC : Computable fun p : ONote => noteC p := c_noteD.of_eq fun f => (noteD_eq f).symm
/-- The pattern of a jump, from data. -/
def stepD (d : Option (ℕ × Pat × Pat)) (j : ℕ) : Pat := match d with
  | none => epsStep j
  | some (i,U,V) => stp i U V j
@[rcomp] theorem c_stepD : Computable fun p : Option (ℕ × Pat × Pat) × ℕ => stepD p.1 p.2 := by comp
@[rcomp] theorem c_letterD : Computable fun p : (Option (ℕ × Pat × Pat)) × Pat × Pat => p.2.1 ++ Product.placed (stepD p.1) p.2.2 (slot p.2.1) := by comp
mutual
def bE : Expr → Pat
  | .seed => factorRows
  | .move i u v s => bS (some (i,bE u,bE v)) (bE u ++ stp i (bE u) (bE v) (slot (bE u))) s
def bS (d : Option (ℕ × Pat × Pat)) (U : Pat) : Cnf → Pat
  | [] => U
  | (none,e)::t => bS d (U ++ Product.placed (stepD d) (cutW e.1) (slot U)) t
  | (some w,e)::t => bS d (U ++ Product.placed (stepD d) (product (bE w) (cutW e.1)) (slot U)) t
end
theorem m_bE : (RC (fun _ : Unit => ()) (fun _ : Expr => True) (fun _ _ => True) fun p => bE p) ∧
    RC (fun _ : Unit => ()) (fun _ : Option (ℕ × Pat × Pat) × Pat × Cnf => True) (fun _ _ => True) fun p => bS p.1 p.2.1 p.2.2 :=
  fix_two (fun p => tsz p) (fun p => tsz (show Cnf from p.2.2)) (by rel_mut) (by rel_mut)
@[rcomp] theorem c_bE : Computable fun p : Expr => bE p := RC.plain m_bE.1
@[rcomp] theorem c_bS : Computable fun p : Option (ℕ × Pat × Pat) × Pat × Cnf => bS p.1 p.2.1 p.2.2 := RC.plain m_bE.2
mutual
theorem bE_eq : ∀ w : Expr, blkW w = bE w
  | .seed => by rw [blkW,bE]
  | .move i u v s => by rw [blkW,bE,bE_eq u,bE_eq v]; exact bS_eq s (some (i,bE u,bE v)) _
theorem bS_eq : ∀ (c : Cnf) (d : Option (ℕ × Pat × Pat)) (U : Pat), blkWS (stepD d) U c = bS d U c
  | [], d, U => by rw [blkWS,bS]
  | (none,e)::t, d, U => by rw [blkWS,bS]; exact bS_eq t d _
  | (some w,e)::t, d, U => by rw [blkWS,bS,bE_eq w]; exact bS_eq t d _
end
def sumD (D : Desc) : Cnf := D.sum
@[rcomp] theorem c_sumD : Computable fun p : Desc => sumD p := by
  have h : Computable fun p : Desc => (match p with | .low f => noteC f.1 | .idx c => c : Cnf) := by comp
  exact h.of_eq fun p => by cases p <;> rfl
@[rcomp] theorem c_tapeW : Computable fun p : Desc => tapeW p := by
  have h : Computable fun p : Desc => bS none (Product.advance Calc.atomRows) (sumD p) := by comp
  exact h.of_eq fun p => (bS_eq (sumD p) none _).symm
/-- **The canonical tape is computable.** -/
theorem canonF_computable : Computable canonF := by
  have h : Computable fun P : Pat => if P = stem ++ P.drop 3 then (descT (P.drop 3)).map fun D => stem ++ tapeW D else none := by comp
  exact h
/-- The first tape of the class with the same rank, in the list of all valid tapes ordered by the number of rows. -/
def firstS (P : Pat) : Option Pat :=
  if P = stem ++ P.drop 3 then
    if (descT (P.drop 3)).isSome = true then
      ((List.range P.length).flatMap fun k => Count.tapes k).find? fun Q =>
        decide (Q = stem ++ Q.drop 3) && ((descT (Q.drop 3)).isSome && decide (cmpT (P.drop 3) (Q.drop 3) = some Ordering.eq))
    else none
  else none
theorem firstS_computable : Computable firstS := by
  have h : Computable fun P : Pat => firstS P := by unfold firstS; comp
  exact h
end LogicUnity.CrossRepo.RoadCrossRoot.Comp

namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore

open PlainMain
open LogicUnity.TrackA.Raw (Pat HasRankRaw)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open PointerCover.Stack PointerCover.Stack.Mixed.Normal
open BOPath.Above.Product (epsStep epsilon_jump slot)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "LE" => PointerCover.Stack.Expr
variable {P Q : Tape} {x y : O} {m : ℕ}

/-! ## Translation -/

mutual
def toE : PlainMore.Expr → LE
  | .C => .seed
  | .S n p q c => .move n (toE p) (toE q) (toC c)
def toC : Sums → Cnf
  | .nil => []
  | .low f r => (none,f) :: toC r
  | .high v f r => (some (toE v),f) :: toC r
end
mutual
def ofE : LE → PlainMore.Expr
  | .seed => .C
  | .move n p q c => .S n (ofE p) (ofE q) (ofC c)
def ofC : Cnf → Sums
  | [] => .nil
  | (none,f)::r => .low f (ofC r)
  | (some v,f)::r => .high (ofE v) f (ofC r)
end
mutual
theorem toE_of : ∀ e : LE, toE (ofE e) = e
  | .seed => by rw [ofE,toE]
  | .move n p q c => by rw [ofE,toE,toE_of p,toE_of q,toC_of c]
theorem toC_of : ∀ c : Cnf, toC (ofC c) = c
  | [] => by rw [ofC,toC]
  | (none,f)::r => by rw [ofC,toC,toC_of r]
  | (some v,f)::r => by rw [ofC,toC,toE_of v,toC_of r]
end
mutual
theorem ofE_to : ∀ e : PlainMore.Expr, ofE (toE e) = e
  | .C => by rw [toE,ofE]
  | .S n p q c => by rw [toE,ofE,ofE_to p,ofE_to q,ofC_to c]
theorem ofC_to : ∀ c : Sums, ofC (toC c) = c
  | .nil => by rw [toC,ofC]
  | .low f r => by rw [toC,ofC,ofC_to r]
  | .high v f r => by rw [toC,ofC,ofE_to v,ofC_to r]
end

/-! ## Values -/

theorem above_eq (n : ℕ) (p q c : O) : above (veb (fam n) p q) p c = PointerCover.Stack.sectionAfter (stage εF n) p q c := by
  rw [veb_fam]; rfl
mutual
theorem expr_val : ∀ e : PlainMore.Expr, e.val = (toE e).val εF
  | .C => by rw [toE,PlainMore.Expr.val,PointerCover.Stack.Expr.val,C_eq]
  | .S n p q c => by rw [toE,PlainMore.Expr.val,PointerCover.Stack.Expr.val,above_eq,expr_val p,expr_val q,sums_val c]
theorem sums_val : ∀ c : Sums, c.val = cnfVal εF (toC c)
  | .nil => by rw [toC,Sums.val,cnfVal]
  | .low f r => by rw [toC,Sums.val,cnfVal,sums_val r]
  | .high v f r => by rw [toC,Sums.val,cnfVal,sums_val r,expr_val v]
end

/-! ## Rows -/

theorem mul_eq (U V : Tape) : mul U V = BOPath.Above.Product.product U V := (product_eq U V).symm
theorem power_eq (U : Tape) : ∀ m, power U m = RawTransientClosure.copies 4 U m
  | 0 => rfl
  | m+1 => by rw [power,power_eq U m,mul_eq]; exact (Compose.Tm.copies_step ..).symm
theorem omega_eq : ∀ f : ONote, omegaPower f = cutW f
  | .zero => by rw [omegaPower,cutW]
  | .oadd g m r => by
    rw [omegaPower,cutW,mul_eq,power_eq,omega_eq g,omega_eq r]
    congr 2
    exact (layer_eq (U:=atomRows) (by decide) (cutW g)).symm
theorem jump_stp {j : ℕ} (h : 3 < j) (n : ℕ) (U V : Tape) : jump n U V j = stp n U V j := (jump_eq h n U V).symm
theorem jump_pos (n : ℕ) (U V : Tape) (j : ℕ) : 0 < (jump n U V j).length := by
  rw [jump]; simp only [List.length_append,List.length_cons]; omega
theorem with_eq {J T : ℕ → Tape} (e : ∀ j, 3 < j → J j = T j) (l : ∀ j, 0 < (J j).length) (U V : Tape) :
    withJump J U V = U ++ BOPath.Above.Product.placed T V (slot U) := by
  have g := next_gt U
  rw [← next_eq,placed_eq T V g (by rw [← e _ g]; exact l _),← e _ g,withJump,List.append_assoc]
mutual
theorem expr_rows : ∀ e : PlainMore.Expr, e.rows = blkW (toE e)
  | .C => by rw [toE,PlainMore.Expr.rows,blkW]; decide
  | .S n p q c => by
    rw [toE,PlainMore.Expr.rows,blkW,expr_rows p,expr_rows q,after_eq c (fun j h => jump_stp h n _ _) (jump_pos n _ _),jump_stp (next_gt _),next_eq]
theorem after_eq : ∀ (c : Sums) {J T : ℕ → Tape} {U : Tape}, (∀ j, 3 < j → J j = T j) → (∀ j, 0 < (J j).length) → c.after J U = blkWS T U (toC c)
  | .nil, J, T, U, _, _ => by rw [toC,Sums.after,blkWS]
  | .low f r, J, T, U, e, l => by rw [toC,Sums.after,blkWS,after_eq r e l,with_eq e l,omega_eq]
  | .high v f r, J, T, U, e, l => by rw [toC,Sums.after,blkWS,after_eq r e l,with_eq e l,omega_eq,expr_rows v,mul_eq]
end
theorem canonical_eq (c : Sums) : canonicalTape c = BOPath.Above.Product.stem ++ blkWS epsStep (BOPath.Above.Product.advance atomRows) (toC c) := by
  rw [canonicalTape,stem_eq,after_eq c (T:=epsStep) (fun j h => epsJump_eq (by omega)) (fun j => by simp [epsJump])]
  congr 2

/-! ## Well-formed sums -/

theorem first_chain {o : Option LE} {e : NONote} : ∀ c : Sums, (c.FirstLe (optExp εF o e) ∧ cnfChain εF (toC c)) ↔ cnfChain εF ((o,e)::toC c)
  | .nil => by rw [toC]; exact ⟨fun _ => trivial,fun _ => ⟨trivial,trivial⟩⟩
  | .low f r => by rw [toC]; exact Iff.rfl
  | .high v f r => by rw [toC,Sums.FirstLe,expr_val]; exact Iff.rfl
mutual
theorem ok_expr : ∀ (e : PlainMore.Expr) (m : ℕ), e.Ok m ↔ (toE e).WF εF ∧ Clean εF (toE e) ∧ Fine m (toE e)
  | .C, m => by rw [toE]; exact ⟨fun _ => ⟨trivial,trivial,trivial⟩,fun _ => trivial⟩
  | .S n p q c, m => by
    rw [PlainMore.Expr.Ok,ok_expr p,ok_expr q,ok_sums c,expr_val,expr_val,sums_val,toE]
    constructor
    · rintro ⟨l,⟨p1,p2,p3⟩,⟨q1,q2,q3⟩,⟨c1,c2,c3⟩,a,b⟩
      exact ⟨⟨p1,q1,c1.1,c1.2⟩,⟨⟨a,b⟩,p2,q2,c2,c1⟩,l,p3,q3,c3⟩
    · rintro ⟨⟨p1,q1,_,_⟩,⟨⟨a,b⟩,p2,q2,c2,c1⟩,l,p3,q3,c3⟩
      exact ⟨l,⟨p1,p2,p3⟩,⟨q1,q2,q3⟩,⟨c1,c2,c3⟩,a,b⟩
theorem ok_sums : ∀ (c : Sums) (m : ℕ), c.Ok m ↔ cnfSorted εF (toC c) ∧ CleanSum εF (toC c) ∧ FineSum m (toC c)
  | .nil, m => by rw [toC]; exact ⟨fun _ => ⟨⟨trivial,trivial⟩,trivial,trivial⟩,fun _ => trivial⟩
  | .low f r, m => by
    rw [Sums.Ok,ok_sums r,toC]
    unfold cnfSorted
    rw [← first_chain]
    constructor
    · rintro ⟨a,b,⟨c1,c2⟩,c3,c4⟩; exact ⟨⟨c1,b,c2⟩,c3,a,c4⟩
    · rintro ⟨⟨c1,b,c2⟩,c3,a,c4⟩; exact ⟨a,b,⟨c1,c2⟩,c3,c4⟩
  | .high v f r, m => by
    rw [Sums.Ok,ok_sums r,ok_expr v,toC]
    unfold cnfSorted
    rw [← first_chain,expr_val]
    constructor
    · rintro ⟨⟨a1,a2,a3⟩,b,⟨c1,c2⟩,c3,c4⟩; exact ⟨⟨⟨a1,c1⟩,b,c2⟩,⟨a2,c3⟩,a3,c4⟩
    · rintro ⟨⟨⟨a1,c1⟩,b,c2⟩,⟨a2,c3⟩,a3,c4⟩; exact ⟨⟨a1,a2,a3⟩,b,⟨c1,c2⟩,c3,c4⟩
end
theorem small_sums : ∀ c : Sums, c.Small ↔ cnfSorted εF (toC c) ∧ CleanSum εF (toC c) ∧ ∀ d ∈ toC c, d.1 = none
  | .nil => by rw [toC]; exact ⟨fun _ => ⟨⟨trivial,trivial⟩,trivial,by simp⟩,fun _ => trivial⟩
  | .low f r => by
    rw [Sums.Small,small_sums r,toC]
    unfold cnfSorted
    rw [← first_chain]
    constructor
    · rintro ⟨b,⟨c1,c2⟩,c3,c4⟩; exact ⟨⟨c1,b,c2⟩,c3,fun d m => by rcases List.mem_cons.mp m with rfl|m; exacts [rfl,c4 d m]⟩
    · rintro ⟨⟨c1,b,c2⟩,c3,c4⟩; exact ⟨b,⟨c1,c2⟩,c3,fun d m => c4 d (List.mem_cons_of_mem _ m)⟩
  | .high v f r => by
    rw [Sums.Small,toC]
    exact ⟨fun h => h.elim,fun h => by have := h.2.2 _ List.mem_cons_self; cases this⟩
theorem sums_unique {c d : Cnf} (a : cnfSorted εF c) (a' : CleanSum εF c) (b : cnfSorted εF d) (b' : CleanSum εF d) (h : cnfVal εF c = cnfVal εF d) : c = d :=
  (unique_pair epsilon_jump (cnfWt c+1)).2 c d (Nat.lt_succ_self _) a' b' a b h
theorem clean_none : ∀ c : Cnf, (∀ d ∈ c, d.1 = none) → CleanSum εF c
  | [],_ => trivial
  | (none,_)::c,h => clean_none c fun d m => h d (List.mem_cons_of_mem _ m)
  | (some _,_)::_,h => by have := h _ List.mem_cons_self; cases this

/-- **The sums `c` with `Index` are the sums of the good descriptions.** -/
theorem index_iff (c : Sums) : c.Index ↔ ∃ D : Gen.Desc, D.Ok ∧ D.sum = toC c := by
  have low : c.Small → ∃ D : Gen.Desc, D.Ok ∧ D.sum = toC c := fun h => by
    obtain ⟨a,b,n⟩ := (small_sums c).mp h
    have l : cnfVal εF (toC c) < ε₀ := by
      have : ∀ c : Cnf, (∀ d ∈ c, d.1 = none) → cnfVal εF c < ε₀ := fun c => by
        induction c with
        | nil => intro _; rw [cnfVal]; exact epsilon_pos 0
        | cons d c ih =>
          intro h
          obtain ⟨o,e⟩ := d
          obtain rfl : o = none := h _ List.mem_cons_self
          rw [cnfVal]
          have pr := Ordinal.isPrincipal_add_omega0_opow (ε₀ : O)
          rw [omega0_opow_epsilon] at pr
          have e0 : (ω:O)^e.repr < ε₀ := by
            have := (isNormal_opow one_lt_omega0).strictMono (note_lt e)
            rwa [omega0_opow_epsilon] at this
          exact pr e0 (ih fun d m => h d (List.mem_cons_of_mem _ m))
      exact this _ n
    obtain ⟨f,e⟩ := note_ex l
    refine ⟨.low f,trivial,sums_unique (noteC_sorted f.1 f.2) (clean_none _ (noteC_none f.1)) a b ?_⟩
    exact (noteC_val f.1 f.2).trans e
  constructor
  · cases c with
    | nil => exact low
    | low f r => exact low
    | high v f r =>
      intro h
      obtain ⟨a,b,d⟩ := (ok_sums _ 0).mp h
      exact ⟨.idx (toC (.high v f r)),⟨⟨a,b,digs_of_fine _ d⟩,none_pos_of_fine _ d,_,_,_,by rw [toC]⟩,rfl⟩
  · rintro ⟨D,ok,e⟩
    cases D with
    | low f =>
      have h : c.Small := (small_sums c).mpr (by
        rw [← e]; exact ⟨noteC_sorted f.1 f.2,clean_none _ (noteC_none f.1),noteC_none f.1⟩)
      cases c with
      | nil => exact h
      | low f r => exact h
      | high v f r => exact h.elim
    | idx d =>
      obtain ⟨g,p,w,f,t,l⟩ := ok
      have e : d = toC c := e
      subst e
      cases c with
      | nil => rw [toC] at l; cases l
      | low f r => rw [toC] at l; cases l
      | high v f r => exact (ok_sums _ 0).mpr ⟨g.sorted,g.clean,fineSum_of g.fine p⟩
theorem desc_val {D : Gen.Desc} {c : Sums} (e : D.sum = toC c) : D.rank = ε_ c.val := by
  rw [sums_val,← e]
  cases D with
  | low f => exact congrArg εF (noteC_val f.1 f.2).symm
  | idx c => rfl
theorem desc_tape {D : Gen.Desc} {c : Sums} (e : D.sum = toC c) : BOPath.Above.Product.stem ++ tapeW D = canonicalTape c := by
  rw [canonical_eq,← e]; rfl

/-! ## The theorems -/

theorem recTape_iff : RecTape P ↔ TreeIn P := by
  unfold RecTape TreeIn
  rw [recBlock_eq,stem_eq]
  exact exists_congr fun U => and_comm
theorem tree_valid (h : TreeIn P) : RawBLPWellFormed.Valid P := by
  obtain ⟨Q,e⟩ := Option.isSome_iff_exists.mp ((canonF_class P).mpr h)
  obtain ⟨s,D,rfl,hs,_⟩ := canonF_some.mp e
  exact (s.reads hs).block.root.valid
theorem rec_rank (h : RecTape P) : PlainRank P x ↔ HasRankRaw P x := rank_iff (tree_valid (recTape_iff.mp h))

theorem canonRank : CanonRank := by
  intro c h
  obtain ⟨D,ok,e⟩ := (index_iff c).mp h
  have r := tapeW_reads ok
  have v := r.block.root.valid
  rw [desc_tape e] at v
  refine ⟨valid_iff.mpr v,(rank_iff v).mpr ?_⟩
  rw [← desc_tape e,← desc_val e]; exact r.block.rank

theorem index_unique {c d : Sums} (h : c.Index) (k : d.Index) (e : ε_ c.val = ε_ d.val) : c = d := by
  obtain ⟨D,a,p⟩ := (index_iff c).mp h
  obtain ⟨E,b,q⟩ := (index_iff d).mp k
  have := Gen.Desc.unique a b (by rw [desc_val p,desc_val q,e])
  subst this
  rw [← ofC_to c,← ofC_to d,← p,q]
/-- The answers of `canonF`. -/
theorem canonF_answer (h : canonF P = some Q) : ∃ c : Sums, c.Index ∧ PlainRank P (ε_ c.val) ∧ Q = canonicalTape c := by
  have t : RecTape P := recTape_iff.mpr ((canonF_class P).mp (by rw [h]; rfl))
  obtain ⟨s,D,rfl,hs,rfl⟩ := canonF_some.mp h
  have r := s.reads hs
  have e : D.sum = toC (ofC D.sum) := (toC_of _).symm
  exact ⟨ofC D.sum,(index_iff _).mpr ⟨D,r.ok,e⟩,(rec_rank t).mpr (by rw [← desc_val e]; exact r.block.rank),desc_tape e⟩
theorem canonKnown : CanonKnown := by
  have cl : ∀ {P Q}, canonF P = some Q → RecTape P := fun h => recTape_iff.mpr ((canonF_class _).mp (by rw [h]; rfl))
  refine ⟨canonF,canonF_computable,fun P => (canonF_class P).trans recTape_iff.symm,fun P t => ?_,fun P Q => canonF_answer,fun P Q h => ?_,fun P P' Q Q' x x' h h' r r' => ?_⟩
  · obtain ⟨Q,h⟩ := Option.isSome_iff_exists.mp ((canonF_class P).mpr (recTape_iff.mp t))
    obtain ⟨c,i,r,_⟩ := canonF_answer h
    exact ⟨c,⟨i,r⟩,fun d q => index_unique q.1 i (LogicUnity.TrackA.Raw.hasRankRaw_unique ((rec_rank t).mp q.2) ((rec_rank t).mp r))⟩
  · obtain ⟨a,_,x,r,s⟩ := canonF_sound h
    have a := recTape_iff.mpr a
    exact ⟨a,x,(rec_rank (cl h)).mpr r,(rec_rank a).mpr s⟩
  · exact canonF_iff h h' ((rec_rank (cl h)).mp r) ((rec_rank (cl h')).mp r')

/-! ## Shortest tapes -/

/-- The test in the search. -/
def sameB (P Q : Pat) : Bool := decide (Q = BOPath.Above.Product.stem ++ Q.drop 3) && ((descT (Q.drop 3)).isSome && decide (Gen.cmpT (P.drop 3) (Q.drop 3) = some Ordering.eq))
theorem treeIn_drop : TreeIn P ↔ P = BOPath.Above.Product.stem ++ P.drop 3 ∧ (descT (P.drop 3)).isSome = true := by
  constructor
  · rintro ⟨U,rfl,h⟩
    have d : (BOPath.Above.Product.stem ++ U).drop 3 = U := rfl
    rw [d]; exact ⟨rfl,(descT_class U).mpr h⟩
  · rintro ⟨e,h⟩; exact ⟨_,e,(descT_class _).mp h⟩
theorem sameB_iff (h : TreeIn P) (r : HasRankRaw P x) : sameB P Q = true ↔ TreeIn Q ∧ HasRankRaw Q x := by
  have hb : ∀ {P}, TreeIn P → TreeBase (P.drop 3) ∧ P = BOPath.Above.Product.stem ++ P.drop 3 := fun h => ⟨(descT_class _).mp (treeIn_drop.mp h).2,(treeIn_drop.mp h).1⟩
  unfold sameB
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,← and_assoc,← treeIn_drop]
  refine and_congr_right fun k => ?_
  obtain ⟨a,b⟩ := hb h
  obtain ⟨a',b'⟩ := hb k
  obtain ⟨y,s⟩ : ∃ y, HasRankRaw Q y := by
    obtain ⟨Q',e⟩ := Option.isSome_iff_exists.mp ((canonF_class Q).mpr k)
    obtain ⟨_,_,y,s,_⟩ := canonF_sound e
    exact ⟨y,s⟩
  obtain ⟨o,e,c⟩ := Gen.cmpT_spec a a' (by rw [← b]; exact r) (by rw [← b']; exact s)
  rw [e]
  constructor
  · intro q
    obtain rfl := Option.some.inj q
    have : x = y := c
    rw [this]; exact s
  · intro q
    have : x = y := LogicUnity.TrackA.Raw.hasRankRaw_unique q s
    cases o with
    | eq => rfl
    | lt => exact absurd this (c : x < y).ne
    | gt => exact absurd this (c : y < x).ne'
theorem list_sorted (n : ℕ) : ((List.range n).flatMap fun k => Count.tapes k).Pairwise fun A B : Pat => A.length ≤ B.length := by
  rw [List.pairwise_flatMap]
  refine ⟨fun k _ => List.pairwise_of_forall_mem_list fun A a B b => ?_,(List.pairwise_lt_range (n:=n)).imp fun {j k} l A a B b => ?_⟩
  · have := ((Count.tapes_iff _ _).mp a).2; have := ((Count.tapes_iff _ _).mp b).2; omega
  · have := ((Count.tapes_iff _ _).mp a).2; have := ((Count.tapes_iff _ _).mp b).2; omega
theorem mem_list {n : ℕ} (v : RawBLPWellFormed.Valid Q) (l : Q.length < n+2) : Q ∈ (List.range n).flatMap fun k => Count.tapes k := by
  have two : 2 ≤ Q.length := v.starts.length_le
  exact List.mem_flatMap.mpr ⟨Q.length-2,List.mem_range.mpr (by omega),(Count.tapes_iff _ _).mpr ⟨v,by omega⟩⟩
theorem firstS_class : (firstS P).isSome = true ↔ TreeIn P := by
  unfold firstS
  constructor
  · intro h
    split at h
    swap; · cases h
    next a =>
    split at h
    swap; · cases h
    next b => exact treeIn_drop.mpr ⟨a,b⟩
  · intro h
    obtain ⟨a,b⟩ := treeIn_drop.mp h
    rw [if_pos a,if_pos b,List.find?_isSome]
    obtain ⟨Q',e⟩ := Option.isSome_iff_exists.mp ((canonF_class P).mpr h)
    obtain ⟨_,_,x,r,_⟩ := canonF_sound e
    exact ⟨P,mem_list (tree_valid h) (by omega),(sameB_iff h r).mpr ⟨h,r⟩⟩
theorem firstS_spec (h : firstS P = some Q) (r : HasRankRaw P x) : TreeIn Q ∧ HasRankRaw Q x ∧ ∀ R, TreeIn R → HasRankRaw R x → Q.length ≤ R.length := by
  have t : TreeIn P := firstS_class.mp (by rw [h]; rfl)
  obtain ⟨a,b⟩ := treeIn_drop.mp t
  unfold firstS at h
  rw [if_pos a,if_pos b] at h
  obtain ⟨p,l,l',e,n⟩ := List.find?_eq_some_iff_append.mp h
  obtain ⟨c,s⟩ := (sameB_iff t r).mp p
  refine ⟨c,s,fun R tR rR => ?_⟩
  by_contra! lt
  have srt := list_sorted P.length
  have mQ : Q ∈ (List.range P.length).flatMap fun k => Count.tapes k := by rw [e]; simp
  obtain ⟨k,mk,hk⟩ := List.mem_flatMap.mp mQ
  have := List.mem_range.mp mk
  have := ((Count.tapes_iff _ _).mp hk).2
  have mR := mem_list (n:=P.length) (tree_valid tR) (by omega)
  rw [e] at mR srt
  have qR := (sameB_iff t r).mpr ⟨tR,rR⟩
  rcases List.mem_append.mp mR with m|m
  · have := n R m
    change (!sameB P R) = true at this
    rw [qR] at this; cases this
  · rcases List.mem_cons.mp m with rfl|m
    · exact lt_irrefl _ lt
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp srt).2.1).1 R m
      omega
theorem shortestKnown : ShortestKnown := by
  refine ⟨firstS,firstS_computable,fun P => firstS_class.trans recTape_iff.symm,fun P Q h => ?_⟩
  have t : TreeIn P := firstS_class.mp (by rw [h]; rfl)
  obtain ⟨Q',e⟩ := Option.isSome_iff_exists.mp ((canonF_class P).mpr t)
  obtain ⟨_,_,x,r,_⟩ := canonF_sound e
  obtain ⟨a,b,c⟩ := firstS_spec h r
  have a := recTape_iff.mpr a
  exact ⟨a,x,(rec_rank (recTape_iff.mpr t)).mpr r,(rec_rank a).mpr b,fun R k s => c R (recTape_iff.mp k) ((rec_rank k).mp s)⟩

theorem nN_nat (n : ℕ) : nN (NONote.ofNat n).1 = n := by
  cases n with
  | zero => rfl
  | succ n => change nN (ONote.oadd 0 n.succPNat 0) = _; simp [nN]
theorem eC_nat (n : ℕ) : eC (NONote.ofNat n).1 = n+2 := by
  unfold eC
  rw [if_neg fun h => ?_,nN_nat,add_comm]
  have e : (NONote.ofNat n).repr = omegaNote.repr := congrArg ONote.repr h
  rw [Gen.nat_repr,omegaNote_repr] at e
  exact (natCast_lt_omega0 n).ne e
/-- The digits of the exponents given. -/
def natC (a : List ℕ) : Cnf := a.map fun i => (none,NONote.ofNat i)
theorem natC_val : ∀ a : List ℕ, cnfVal εF (natC a) = (a.map fun i : ℕ => (ω:O)^(i:O)).sum
  | [] => by rw [natC,List.map_nil,cnfVal]; rfl
  | i::a => by rw [natC,List.map_cons,cnfVal,Gen.nat_repr,List.map_cons,List.sum_cons,← natC_val a]; rfl
theorem natC_sorted : ∀ a : List ℕ, a.Pairwise (· ≥ ·) → cnfSorted εF (natC a)
  | [],_ => ⟨trivial,trivial⟩
  | [i],_ => ⟨trivial,trivial⟩
  | i::j::a,h => by
    have ih := natC_sorted (j::a) h.tail
    refine ⟨ih.1,?_,ih.2⟩
    change (NONote.ofNat j).repr ≤ (NONote.ofNat i).repr
    rw [Gen.nat_repr,Gen.nat_repr]
    exact_mod_cast (List.pairwise_cons.mp h).1 j List.mem_cons_self
theorem natC_cost : ∀ a : List ℕ, cP (natC a) = (a.map fun i => i+2).sum
  | [] => rfl
  | i::a => by rw [natC,List.map_cons,cP,eC_nat,List.map_cons,List.sum_cons,← natC_cost a]; rfl
theorem shortestLow : ShortestLow := by
  intro a h
  have none' : ∀ d ∈ natC a, d.1 = none := fun d m => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp m; rfl
  have big : cnfVal εF (natC a) < (ω:O)^(ω:O) := by
    rw [natC_val]
    clear h none'
    induction a with
    | nil => exact opow_pos _ omega0_pos
    | cons i a ih =>
      rw [List.map_cons,List.sum_cons]
      exact Ordinal.isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 i)) ih
  have small : (ω:O)^(ω:O) < ε₀ := by
    have := (isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon (0:O))
    rwa [omega0_opow_epsilon] at this
  obtain ⟨f,e⟩ := note_ex (big.trans small)
  have ef : noteC f.1 = natC a := sums_unique (noteC_sorted f.1 f.2) (clean_none _ (noteC_none f.1)) (natC_sorted a h) (clean_none _ none') ((noteC_val f.1 f.2).trans e)
  have l : f.repr < (ω:O)^(ω:O) := by rw [e]; exact big
  have len : (BOPath.Above.Product.stem ++ tapeS (.low f)).length = 6 + (a.map fun i => i+2).sum := by
    rw [List.length_append,tapeS_len (D:=.low f) (.inl l),cD,← noteC_cost f.1 f.2,ef,natC_cost]
    change 3 + (3 + _) = _
    omega
  obtain ⟨t,r,q⟩ := class_least l
  rw [← natC_val,← e]
  have t' := recTape_iff.mpr t
  refine ⟨⟨_,t',(rec_rank t').mpr r,len⟩,?_⟩
  rintro m ⟨P,k,s,rfl⟩
  rw [← len]
  exact q P (recTape_iff.mp k) ((rec_rank k).mp s)

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.canonKnown
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.canonRank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.shortestKnown
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.shortestLow
