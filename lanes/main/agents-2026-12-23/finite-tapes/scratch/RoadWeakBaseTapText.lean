import LogicUnity.CrossRepo.RoadFiniteProofAudScope

/-!
# The tape side of the finite proof as written in the paper text, compared with the library (standard numbers only)

The definitions of tapes, bases, rows, stream, moves and parser are written out as in `finite-proof-second/PROOF.md`, section 2, and compared with the library: `rows_t`, `St_t`, `Mv_t`, `Dp_t`, **`parse_t`**, `print_t`, `code_t`, `legal_t`, `before_t`.
This is the part on tapes of the check file of the third reader (`finite-proof-third/scratch/Third.lean`), taken over unchanged, so that a module can use it. It is a step between the library and the coded functions of `RoadWeakBaseTap*`.
-/

set_option autoImplicit false

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Words LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open Diagram (baseStep following fill)

namespace LogicUnity.CrossRepo.TapeText

/-! ### Tapes -/
def node (j k : ℕ) : Row × ℕ := ([0,1,2,j,k,k+1], 3)
theorem node_t (j k : ℕ) (h : j ≠ 0) : nodeRow j k = node j k := by simp [nodeRow, node, h]
def rel (c d x : ℕ) := if x < 3 then x else if x = 3 then 3 + min c d else x + d
def ren (f : ℕ → ℕ) (V : Pat) : Pat := V.map fun r => (r.1.map f, r.2)
theorem rel_t (c d : ℕ) (V : Pat) : relabel c d V = ren (rel c d) V := by
  have : jump c d = rel c d := by funext x; unfold jump rel sh; split_ifs <;> omega
  unfold relabel; rw [this]; rfl
def up (o W : ℕ) (V : Pat) : Pat := ren (fun x => if x < o then x else x + W) V
theorem up_t (o W : ℕ) (V : Pat) : liftAt o W V = up o W V := rfl
def dbl (V A : Pat) (j : ℕ) : Pat := A ++ ren (rel (j - 3) (j - 4 + A.length)) V
def Bl (P : Pat) (j k : ℕ) : Pat := [([3,4,j,k,k+1],2), node j (k+1), ([3,4,j,k,k+2,k+3],3), node j (k+3)] ++ ren (rel (k-1) k) P
def T : ℕ → ℕ → Pat
  | 0, j => ren (fun x => if x < 5 then x else x + (j - 5)) [([3,4,5,6],1), node 5 6]
  | k+1, j => let A := T k j; A ++ Bl [] j (j + A.length) ++ [([3,4,j,j+A.length+2,j+A.length+4,j+A.length+5],3), node j (j + A.length + 5)]
theorem Bl_t (P : Pat) (j k : ℕ) (h : 2 ≤ k) (l : j ≠ 0) : atBlock P j k = Bl P j k := by
  change _ ++ (_ ++ relabel (k+2-3) (k+2-4+2) P) = _
  rw [show k+2-3 = k-1 by omega, show k+2-4+2 = k by omega, rel_t]
  simp only [Bl, ← node_t _ _ l]; rfl
theorem Bl_len (P : Pat) (j k : ℕ) (h : 2 ≤ k) (l : j ≠ 0) : (atBlock P j k).length = P.length + 4 := by rw [Bl_t _ _ _ h l]; simp [Bl, ren]
theorem T0_t (j : ℕ) : extendBase (epsStep 5) j = T 0 j := rfl
theorem Tnext_t (S : ℕ → Pat) (j : ℕ) (h : 2 ≤ j) : largeRows S j = S j ++ Bl [] j (j + (S j).length) ++ [([3,4,j,j+(S j).length+2,j+(S j).length+4,j+(S j).length+5],3), node j (j + (S j).length + 5)] := by
  have a : (Product.attach (atBlock []) S j).length = (S j).length + 4 := by
    change (S j ++ _).length = _; rw [List.length_append, Bl_len _ _ _ (by omega) (by omega)]; rfl
  have b : (Product.attach pairAt S j).length = (S j).length + 2 := by
    change (S j ++ _).length = _; rw [List.length_append]; rfl
  have m : movePosition S j = (S j ++ atBlock [] j (j+(S j).length)) ++ [([3,4,j,j+(S j).length+2,j+(S j).length+4,j+(S j).length+5],3)] := by
    change Product.attach (atBlock []) S j ++ [readAt j (j+(Product.attach pairAt S j).length) (j+(Product.attach (atBlock []) S j).length)] = _
    rw [a, b]; rfl
  change movePosition S j ++ [nodeRow j (j + (movePosition S j).length)] = _
  rw [m, node_t _ _ (by omega), Bl_t _ _ _ (by omega) (by omega)]
  simp [Bl, ren, List.length_append, Nat.add_assoc]
theorem nextBase_t (S : ℕ → Pat) (j : ℕ) : nextBase S j = largeRows (fun _ => S j) j := rfl
/-- the bases of the parser are the T_k, for places at least 2. -/
def itr : ℕ → ℕ → Pat | 0 => extendBase (epsStep 5) | k+1 => largeRows (itr k)
theorem T_t (k j : ℕ) (h : 2 ≤ j) : itr k j = T k j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [itr, Tnext_t _ _ h, ih]; rfl

theorem slot_t (U : Pat) : Product.slot U = U.length + 4 := by
  change (Product.stem ++ U).length + 1 = _
  rw [List.length_append, show Product.stem.length = 3 from rfl]; omega
/-- L(j) of the text for a base S. -/
def L (S : ℕ → Pat) (P Q : Pat) (j : ℕ) : Pat := S j ++ dbl Q (Bl P j (j + (S j).length)) (j + (S j).length)
theorem L_t (S : ℕ → Pat) (P Q : Pat) (j : ℕ) (h : 2 ≤ j) : baseStep S P Q j = L S P Q j := by
  change S j ++ (atBlock P j (j+(S j).length) ++ relabel (j+(S j).length-3) (j+(S j).length-4+(atBlock P j (j+(S j).length)).length) Q) = _
  rw [rel_t, Bl_t _ _ _ (by omega) (by omega)]; rfl
/-- the rows appended for the letters of w; xs = lengths of the pieces so far. -/
def app (La : Pat) (o d : ℕ) (R : ℕ → Pat) : List ℕ → Word → Pat
  | _, [] => []
  | xs, i :: w => let r := if i < d then up o xs.sum (dbl (R i) La o) else [node (o + (xs.take (i - d)).sum) (o + xs.sum)]
    r ++ app La o d R (xs ++ [r.length]) w
theorem write_t (S Lb : ℕ → Pat) (o d : ℕ) (K : Fin d → Mixed) (l : o ≠ 0) (u w : Word) :
    write o (data S Lb o K) d u w = app (Lb o) o d (fill [] (fun i => (K i).rows S)) (u.map (cost (data S Lb o K) d)) w := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih =>
    have e : emit o (data S Lb o K) d u i = if i < d then up o (u.map (cost (data S Lb o K) d)).sum (dbl (fill [] (fun i => (K i).rows S) i) (Lb o) o)
        else [node (o + ((u.map (cost (data S Lb o K) d)).take (i - d)).sum) (o + (u.map (cost (data S Lb o K) d)).sum)] := by
      unfold emit
      split
      · unfold data placed; rw [rel_t]; rfl
      · rw [node_t _ _ (by unfold addr; omega), addr, Stack.width, Stack.width, List.map_take]
    rw [write, ih, app, ← e, emit_len, List.map_append]; rfl
theorem rows_t (S : ℕ → Pat) (p q t : Mixed) (d : ℕ) (K : Fin d → Mixed) (w : Word) :
    Mixed.seed.rows S = factorRows ∧ (Mixed.raise t).rows S = t.rows (largeRows S) ∧
    (Mixed.move p q d K w).rows S = (let P := p.rows S; let Q := q.rows S; let U := P ++ L S P Q (slot P); let o := slot U
      U ++ app (L S P Q o) o d (fill [] (fun i => (K i).rows S)) [] w) := by
  refine ⟨rfl, rfl, ?_⟩
  have e : ∀ X : Pat, 2 ≤ slot X := fun X => by rw [slot_t]; omega
  have h : (Mixed.move p q d K w).rows S = firstRows S (p.rows S) (q.rows S) ++
      write (slot (firstRows S (p.rows S) (q.rows S))) (data S (baseStep S (p.rows S) (q.rows S)) (slot (firstRows S (p.rows S) (q.rows S))) K) d [] w := rfl
  rw [h, write_t _ _ _ _ _ (by have := e (firstRows S (p.rows S) (q.rows S)); omega)]
  simp only [firstRows, L_t _ _ _ _ (e _)]; rfl

/-! ### The parser -/
def unrel (n i : ℕ) := if i < 3 then i else if i < 4 + n then 3 else i - n
def dn (o W i : ℕ) := if i < o then i else i - W
/-- the stream: links first, in increasing order, then kids, in increasing length. -/
def St (R : Pat → Option Mixed) (La : Pat) (o : ℕ) : ℕ → List ℕ → Pat → Option Events
  | 0, _, U => if U = [] then some [] else none
  | n+1, xs, U => if U = [] then some [] else
    let next := fun (e : Event) (V : Pat) => (St R La o n (xs ++ [U.length - V.length]) V).map (e :: ·)
    ((List.range xs.length).findSome? fun l => if U.take 1 = [node (o + (xs.take l).sum) (o + xs.sum)] then next (.link l) (U.drop 1) else none) <|>
    (let B := up o xs.sum La
     if U.take B.length = B then
       let W := U.drop B.length
       (List.range (W.length + 1)).findSome? fun m =>
         let Q := ren (unrel (o - 4 + La.length)) (ren (dn o xs.sum) (W.take m))
         if up o xs.sum (ren (rel (o - 3) (o - 4 + La.length)) Q) = W.take m then (R Q).bind fun p => next (.kid p) (W.drop m) else none
     else none)
def Mv (S : ℕ → Pat) (R : Pat → Option Mixed) (P : Pat) : Option Mixed :=
  (List.range P.length).findSome? fun i =>
    let P1 := P.take i; let j := slot P1; let k := j + (S j).length; let A := P1 ++ (S j ++ Bl P1 j k)
    if P.take A.length = A then (R P1).bind fun p =>
      let W := P.drop A.length
      let n := k - 4 + (Bl P1 j k).length
      (List.range (W.length + 1)).findSome? fun m =>
        let Q := ren (unrel n) (W.take m)
        if ren (rel (k - 3) n) Q = W.take m then (R Q).bind fun q =>
          let V := W.drop m
          let U := p.rows S ++ L S (p.rows S) (q.rows S) (slot (p.rows S))
          (St R (L S (p.rows S) (q.rows S) (slot U)) (slot U) V.length [] V).map fun s =>
            .move p q s.length (fun i => match s[i] with | .kid p => p | .link _ => .seed) (s.mapIdx fun i a => match a with | .kid _ => i | .link l => s.length + l)
        else none
    else none
def Dp : ℕ → ℕ → Pat → Option Mixed
  | 0, _, P => if P = factorRows then some .seed else none
  | m+1, k, P => if P = factorRows then some .seed
    else if ¬ P.take 5 = factorRows ∨ P.length < (T k 5).length + 19 then none
    else match Mv (T k) (Dp m k) P with | some x => some x | none => (Dp m (k+1) P).map .raise
theorem St_t (R : Pat → Option Mixed) (Lb : ℕ → Pat) (o : ℕ) (l : o ≠ 0) (n : ℕ) (xs : List ℕ) (U : Pat) : readStream R Lb o n xs U = St R (Lb o) o n xs U := by
  induction n generalizing xs U with
  | zero => rfl
  | succ n ih =>
    simp only [readStream, St, ih]
    split
    · rfl
    have nd : ∀ a b, nodeRow (o + a) b = node (o + a) b := fun a b => node_t _ _ (by omega)
    simp only [readLine, nd, Placement.read, Placement.child, rel_t]
    rfl
theorem St_congr (R R' : Pat → Option Mixed) (h : ∀ P, R P = R' P) : R = R' := funext h
theorem Mv_t (S S' : ℕ → Pat) (h : ∀ j, 2 ≤ j → S j = S' j) (hr : ∀ p : Mixed, p.rows S = p.rows S') (R : Pat → Option Mixed) (P : Pat) : readMove S R P = Mv S' R P := by
  have e : ∀ X : Pat, 2 ≤ slot X := fun X => by rw [slot_t]; omega
  have b : ∀ (P : Pat) (j n : ℕ), 2 ≤ j → atBlock P j (j + n) = Bl P j (j + n) := fun P j n h => Bl_t _ _ _ (by omega) (by omega)
  have hL : ∀ (P Q X : Pat), baseStep S P Q (slot X) = L S' P Q (slot X) := fun P Q X => by rw [L_t _ _ _ _ (e _), L, L, h _ (e _)]
  have st : ∀ (Lb : ℕ → Pat) (X : Pat) n xs U, readStream R Lb (slot X) n xs U = St R (Lb (slot X)) (slot X) n xs U := fun Lb X n xs U => St_t _ _ _ (by have := e X; omega) _ _ _
  have f : ∀ X : Pat, (Placement.start S X).fixed = X ++ (S' (slot X) ++ Bl X (slot X) (slot X + (S' (slot X)).length)) := by
    intro X
    change X ++ (S (slot X) ++ (atBlock X (slot X) _ ++ relabel _ _ [])) = _
    rw [b _ _ _ (e _), h _ (e _)]; simp [relabel]
  simp only [readMove, Mv]
  congr 1; funext i
  rw [f]
  split
  · congr 1; funext p
    simp only [Placement.read, f]
    rename_i g
    rw [if_pos g]
    simp only [Placement.start, b _ _ _ (e _), h _ (e _), finish, st, firstRows, hL, hr, rel_t]
    rfl
  · rfl
theorem rows_agree (S S' : ℕ → Pat) (h : ∀ j, 4 < j → S j = S' j) (p : Mixed) : p.rows S = p.rows S' := Agree.rows (fun j k => h j k) p
theorem Dp_t (m k : ℕ) (P : Pat) : descend m (itr k) P = Dp m k P := by
  induction m generalizing k P with
  | zero => rfl
  | succ m ih =>
    rw [descend, Dp, T_t k 5 (by omega)]
    split
    · rfl
    by_cases h : P.take 5 = factorRows ∧ (T k 5).length + 19 ≤ P.length
    · rw [if_pos h, if_neg (by rintro (g | g); exacts [g h.1, by omega])]
      rw [nextBase_eq, show largeRows (itr k) = itr (k+1) from rfl, ih (k+1), show descend m (itr k) = Dp m k from funext (ih k),
        Mv_t (itr k) (T k) (T_t k) (rows_agree _ _ fun j h => T_t k j (by omega))]
      cases Mv (T k) (Dp m k) P <;> rfl
    · rw [if_neg h, if_pos (by by_contra g; exact h ⟨by tauto, by omega⟩)]
theorem parse_t (U : Pat) : decode (epsStep 5) U = if U.take 3 = stem then Dp ((U.drop 3).length - 20) 0 (U.drop 3) else none := by
  change (if U.take 3 = stem then descend ((U.drop 3).length - ((extendBase (epsStep 5) 5).length + 18)) (itr 0) (U.drop 3) else none) = _
  simp only [Dp_t]; rfl

/-! ### Codes, order, covering -/
theorem print_t (p : Mixed) : emitTape (epsStep 5) p = stem ++ (canonical p).rows (T 0) := rfl
theorem code_t (U : Pat) : standard (epsStep 5) U ↔ ∃ p, decode (epsStep 5) U = some p ∧ emitTape (epsStep 5) p = U := by
  unfold standard rewriteTape; exact Option.map_eq_some_iff
theorem before_t (u v : QiCode) : before u v ↔ cmpExpr ((canonical (source (epsStep 5) u.val)).toExpr 0) ((canonical (source (epsStep 5) v.val)).toExpr 0) = .lt := Iff.rfl
theorem src_t (U : Pat) : source (epsStep 5) U = (decode (epsStep 5) U).getD .seed := rfl
theorem cov_t (U V : Pat) : RoadFiniteProof.Reduce.Covers U V ↔ (decode (epsStep 5) U).isSome = true ∧ (decode (epsStep 5) V).isSome = true ∧ Four.check (source (epsStep 5) U).shape (source (epsStep 5) V).shape = true := by
  rw [Four.check_iff]; exact covers_iff
theorem legal_t (d : ℕ) (p q t : Mixed) (K : Fin d → Mixed) (w : Word) : Mixed.seed.legal ∧ ((Mixed.raise t).legal ↔ t.legal) ∧
    ((Mixed.move p q d K w).legal ↔ p.legal ∧ q.legal ∧ (∀ i, (K i).legal) ∧ ∀ k (h : k < w.length), w[k] < d + k) := by
  refine ⟨trivial, Iff.rfl, ?_⟩
  change (_ ∧ _ ∧ _ ∧ Allowed (lower d w)) ↔ _
  rw [← scoped_iff]; rfl
theorem F_t : factorRows = [([0,1,2,3,4,5],3), ([3,4,5,6],1), ([3,4,5,6,7],2), ([5,6,7,8],1), ([0,1,2,6,8,9],3)] := by decide
theorem stem_t : stem = [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2)] := by decide

end LogicUnity.CrossRepo.TapeText
