import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootUniqGap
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
