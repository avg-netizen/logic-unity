import LogicUnity.CrossRepo.RoadFiniteProofSec
import LogicUnity.CrossRepo.RoadFiniteProofAudNota

/-! Third reading: each definition of PROOF.md, section 2 (and the tests of section 7), written out anew from the text and compared with the library.
Nothing here is a step of the proof. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Words LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open Diagram (baseStep following fill)
open GeminiFiniteProofL2 (cmpCnf cmpCnfExpr cmpCnf_cons_cons cmpCnfExpr_eq_cmpCnf cmpExpr_move_unfold valN ordFour headExpr ChainSorted)

namespace Third

/-! scripts -/
theorem live_t (p : ℕ) (s t a : Script) : Script.live .nil = false ∧ (Script.say p).live = true ∧ (Script.seq s t).live = (s.live || t.live) ∧ (Script.loop s a).live = s.live := ⟨rfl, rfl, rfl, rfl⟩
/-- x ⊙ f on notations: x for f = 0, 0 for x = 0, else ω^(e+f). -/
def pm : ONote → ONote → ONote
  | x, .zero => x
  | .zero, _ => .zero
  | .oadd e _ _, f => .oadd (e + f) 1 .zero
theorem pm_eq (x f : NONote) : (x * pow f).val = pm x.val f.val := by
  change x.val * RoadFiniteProof.Nota.pw f.val = _
  rcases x with ⟨x, hx⟩; rcases f with ⟨f, hf⟩
  cases f with
  | zero => cases x <;> exact RoadFiniteProof.Nota.mul_one _
  | oadd g m b =>
    cases x with
    | zero => exact RoadFiniteProof.Nota.zero_mul _
    | oadd e n a => exact RoadFiniteProof.Nota.mul_pw e n a (by rintro ⟨⟩)
theorem cnf_t (p : ℕ) (s t a : Script) : cnf .nil = 0 ∧ (cnf (.say p)).val = .oadd .zero 1 .zero ∧ cnf (.seq s t) = cnf s + cnf t ∧ (cnf (.loop s a)).val = pm (cnf s).val (cnf a).val := ⟨rfl, rfl, rfl, pm_eq _ _⟩
/-- + on notations through ins. -/
def ins (e : ONote) (n : ℕ+) : ONote → ONote
  | .zero => .oadd e n .zero
  | .oadd g m r => match ONote.cmp e g with
    | .lt => .oadd g m r
    | .eq => .oadd e (n + m) r
    | .gt => .oadd e n (.oadd g m r)
theorem ins_eq (e : ONote) (n : ℕ+) (x : ONote) : ONote.addAux e n x = ins e n x := by
  cases x with
  | zero => rfl
  | oadd g m r => simp only [ONote.addAux, ins]; cases ONote.cmp e g <;> rfl
theorem plus_t (e : ONote) (n : ℕ+) (r b : ONote) : .zero + b = b ∧ .oadd e n r + b = ins e n (r + b) := ⟨rfl, ins_eq _ _ _⟩

def sel (i : ℕ) : Script → Script | .nil => .nil | .say p => if p = i then .say p else .nil | .seq s t => .seq (sel i s) (sel i t) | .loop s a => .loop (sel i s) a
def sen (i : ℕ) : Script → Script | .nil => .nil | .say p => if p = i then .nil else .say p | .seq s t => .seq (sen i s) (sen i t) | .loop s a => .loop (sen i s) a
theorem sel_eq (i : ℕ) (s : Script) : Script.select i true s = sel i s := by
  induction s with | nil => rfl | say p => simp [Script.select, sel] | seq s t h k => simp [Script.select, sel, h, k] | loop s a h _ => simp [Script.select, sel, h]
theorem sen_eq (i : ℕ) (s : Script) : Script.select i false s = sen i s := by
  induction s with | nil => rfl | say p => by_cases h : p = i <;> simp [Script.select, sen, h] | seq s t h k => simp [Script.select, sen, h, k] | loop s a h _ => simp [Script.select, sen, h]
theorem process_t (i p : ℕ) (x s t a : Script) : Script.process i x .nil = x ∧ Script.process i x (.say p) = (if p = i then .loop x (.say 0) else .seq x (.say p)) ∧
    Script.process i x (.seq s t) = Script.process i (Script.process i x s) t ∧
    Script.process i x (.loop s a) = (if a.live then (if (sel i s).live then .loop (.seq x (sen i s)) (.loop (sel i s) a) else .seq x (.loop (sen i s) a)) else Script.process i x s) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [Script.process, sel_eq, sen_eq]
theorem read_t (d p : ℕ) (w : Word) : Script.read d [] = .nil ∧ Script.read d (p :: w) = Script.process d (.say p) (Script.read (d + 1) w) := ⟨rfl, rfl⟩

/-! comparator: the three scans of the text and the clauses -/
def s3 (c : Cnf) (x : Expr) := cmpCnf c [(some x, 0)]
def s2 (q : Expr) (c : Cnf) (x : Expr) := match cmpExpr q x with | .gt => Ordering.gt | .lt => s3 c x | .eq => if c = [] then .eq else .gt
def s1 (p q : Expr) (c : Cnf) (x : Expr) := if cmpExpr p x = .lt then s2 q c x else .gt
theorem nilOrd (c : Cnf) : cnfIsNilOrd c = if c = [] then .eq else .gt := by cases c <;> simp [cnfIsNilOrd]
theorem cmp_t (n n' : ℕ) (p q p' q' : Expr) (c c' : Cnf) :
    let u := Expr.move n p q c; let v := Expr.move n' p' q' c'
    cmpExpr u v = if n < n' then s1 p q c v else if n > n' then (s1 p' q' c' u).swap else
      match cmpExpr p p' with
      | .lt => s2 q c v
      | .gt => (s2 q' c' u).swap
      | .eq => match cmpExpr q q' with | .lt => s3 c v | .gt => (s3 c' u).swap | .eq => cmpCnf c c' := by
  intro u v
  rw [cmpExpr_move_unfold]
  simp only [cmpCnfExpr_eq_cmpCnf, nilOrd, s1, s2, s3, u, v, gt_iff_lt]
  by_cases h : n < n'
  · simp only [h, ↓reduceIte]; cases cmpExpr p _ <;> cases cmpExpr q _ <;> simp
  by_cases k : n' < n
  · simp only [h, k, ↓reduceIte]; cases cmpExpr p' _ <;> cases cmpExpr q' _ <;> simp
  simp only [h, k, ↓reduceIte]
  cases cmpExpr p p' <;> cases cmpExpr q q' <;> cases cmpExpr q (Expr.move n' p' q' c') <;> cases cmpExpr q' (Expr.move n p q c) <;> rfl
theorem cmp_seed (n : ℕ) (p q : Expr) (c : Cnf) : cmpExpr .seed .seed = .eq ∧ cmpExpr .seed (.move n p q c) = .lt ∧ cmpExpr (.move n p q c) .seed = .gt := ⟨rfl, rfl, rfl⟩
theorem cmp_term (a b : Expr) (e f : NONote) : cmpOptExp none e none f = cmpNONote e f ∧ cmpOptExp none e (some b) f = .lt ∧ cmpOptExp (some a) e none f = .gt ∧
    cmpOptExp (some a) e (some b) f = (cmpExpr a b).then (cmpNONote e f) := by
  refine ⟨rfl, rfl, rfl, ?_⟩; simp only [cmpOptExp, cmpHead]; cases cmpExpr a b <;> rfl
theorem cmp_note (a b : NONote) : cmpNONote a b = ONote.cmp a.val b.val := by
  have h := RoadFiniteProof.Nota.lt_iff a b; have k := RoadFiniteProof.Nota.lt_iff b a
  have s := RoadFiniteProof.Nota.cmp_swap a.val b.val
  unfold RoadFiniteProof.Nota.Lt at h k
  unfold cmpNONote
  cases e : ONote.cmp a.val b.val <;> rw [e] at h s <;> rw [s] at k <;> simp_all
theorem cmp_sum (x y : Option Expr × NONote) (s t : Cnf) : cmpCnf [] [] = .eq ∧ cmpCnf [] (y :: t) = .lt ∧ cmpCnf (x :: s) [] = .gt ∧
    cmpCnf (x :: s) (y :: t) = (cmpOptExp x.1 x.2 y.1 y.2).then (cmpCnf s t) := by
  refine ⟨rfl, rfl, rfl, ?_⟩; rw [cmpCnf_cons_cons]; cases cmpOptExp x.1 x.2 y.1 y.2 <;> rfl
/-- the terms of x before its first term below t. -/
def cut (t : Option Expr × NONote) : Cnf → Cnf | [] => [] | h :: r => if cmpOptExp h.1 h.2 t.1 t.2 = .lt then [] else h :: cut t r
theorem add_t (x r : Cnf) (t : Option Expr × NONote) : cnfAdd x [] = x ∧ cnfAdd x (t :: r) = cut t x ++ t :: r := by
  refine ⟨rfl, ?_⟩
  change cnfAddOnto t.1 t.2 (t :: r) x = _
  induction x with
  | nil => rfl
  | cons h x ih =>
    obtain ⟨o, e⟩ := h
    simp only [cnfAddOnto, cut]
    cases k : cmpOptExp o e t.1 t.2 <;> simp [ih]
theorem mul_t (o : Option Expr) (e f : NONote) (r : Cnf) : cnfMulPow [] f = [] ∧ cnfMulPow ((o, e) :: r) 0 = (o, e) :: r ∧ (0 < f → cnfMulPow ((o, e) :: r) f = [(o, e + f)]) := by
  refine ⟨rfl, ?_, fun h => ?_⟩
  · simp [cnfMulPow]
  · simp only [cnfMulPow, if_pos h]
theorem sum_t (d : ℕ) (K : Fin d → Expr) (p : ℕ) (s t a : Script) : scriptToCnf d K .nil = [] ∧ scriptToCnf d K (.say p) = (if h : p < d then [(some (K ⟨p, h⟩), 0)] else [(none, 0)]) ∧
    scriptToCnf d K (.seq s t) = cnfAdd (scriptToCnf d K s) (scriptToCnf d K t) ∧ scriptToCnf d K (.loop s a) = cnfMulPow (scriptToCnf d K s) (cnf a) := ⟨rfl, rfl, rfl, rfl⟩
theorem compile_t (n d : ℕ) (p q t : Mixed) (K : Fin d → Mixed) (w : Word) : Mixed.seed.toExpr n = .seed ∧ (Mixed.raise t).toExpr n = t.toExpr (n + 1) ∧
    (Mixed.move p q d K w).toExpr n = .move n (p.toExpr n) (q.toExpr n) (scriptToCnf d (fun i => (K i).toExpr n) (Script.read d w)) := ⟨rfl, rfl, rfl⟩
theorem legal_t (d : ℕ) (p q t : Mixed) (K : Fin d → Mixed) (w : Word) : Mixed.seed.legal ∧ ((Mixed.raise t).legal ↔ t.legal) ∧
    ((Mixed.move p q d K w).legal ↔ p.legal ∧ q.legal ∧ (∀ i, (K i).legal) ∧ ∀ k (h : k < w.length), w[k] < d + k) := by
  refine ⟨trivial, Iff.rfl, ?_⟩
  change (_ ∧ _ ∧ _ ∧ Allowed (lower d w)) ↔ _
  rw [← scoped_iff]; rfl

/-! shape -/
def E : Script → Four | .nil => .atom 0 | .say _ => .atom 1 | .seq s t => .branch 0 (E s) (E t) (.atom 0) | .loop s t => if s.live then .branch 1 (E s) (E t) (.atom 0) else .atom 0
def A (d : ℕ) (K : Fin d → Four) : Script → Four
  | .nil => .atom 0
  | .say i => if h : i < d then K ⟨i, h⟩ else .atom 1
  | .seq s t => .branch 0 (A d K s) (A d K t) (.atom 0)
  | .loop s t => if s.live then .branch 1 (A d K s) (E t) (.atom 0) else .atom 0
theorem E_eq (a : Four) (s : Script) : Four.plug (Stack.expand a (fun _ => (1, a)) s) = E s := by
  induction s with
  | nil | say => rfl
  | seq s t h k => simp only [Stack.expand, Four.plug, h, k, E]; rfl
  | loop s t h k => simp only [Stack.expand, E]; split <;> simp only [Four.plug, h, k] <;> rfl
theorem A_eq (a : Four) (d : ℕ) (K : Fin d → Four) (s : Script) : Four.plug (Stack.expand a (symbols d (fill (.atom 0) K)) s) = A d K s := by
  induction s with
  | nil => rfl
  | say p => simp only [Stack.expand, symbols, fill, A]; split <;> rfl
  | seq s t h k => simp only [Stack.expand, Four.plug, h, k, A]; rfl
  | loop s t h k => simp only [Stack.expand, A]; split <;> simp only [Four.plug, h, E_eq] <;> rfl
theorem shape_t (d : ℕ) (p q t : Mixed) (K : Fin d → Mixed) (w : Word) : Mixed.seed.shape = .atom 2 ∧ (Mixed.raise t).shape = .branch 3 (.atom 0) (.atom 0) t.shape ∧
    (Mixed.move p q d K w).shape = .branch 2 p.shape q.shape (A d (fun i => (K i).shape) (Script.read d w)) := by
  refine ⟨rfl, rfl, ?_⟩; simp only [Mixed.shape, weighted, A_eq]

/-! tidy and print -/
theorem tidy_t (i : ℕ) (a b : Expr) (c : Cnf) : tidy .seed = .seed ∧ tidy (.move i a b c) = (let w := Expr.move i (tidy a) (tidy b) (tidySum c)
    if cmpExpr w (tidy b) = .eq then tidy b else if cmpExpr w (headExpr (tidySum c)) = .eq then headExpr (tidySum c) else w) := by
  refine ⟨rfl, ?_⟩
  have : ∀ s, headExpr s = leading s := by intro s; rcases s with _ | ⟨⟨_ | _, _⟩, _⟩ <;> rfl
  simp only [tidy, collapse, this]
theorem tidySum_t (c : Cnf) : tidySum c = c.map fun t => (t.1.map tidy, t.2) := by
  induction c with | nil => rfl | cons h c ih => obtain ⟨_ | _, _⟩ := h <;> simp [tidySum, ih]
def join3 (w z : Word) : Word := w ++ z.map fun p => if p < 3 then p else p + w.length
def hi (p : ℕ) := if p = 0 then 3 else p + 1
theorem copies_t (w : Word) (k : ℕ) : Normal.copies w 0 = [] ∧ Normal.copies w (k + 1) = join3 (Normal.copies w k) w := ⟨rfl, rfl⟩
theorem allowed_pw (f : ONote) : Allowed (powerWord f) := (powerWord_val f).ok
theorem pw_t (a b : ONote) (k : ℕ+) : powerWord .zero = [] ∧ powerWord (.oadd a k b) = join3 (Normal.copies (0 :: (powerWord a).map hi) k) (powerWord b) := by
  refine ⟨rfl, ?_⟩
  have : rise 4 (powerWord a) = (powerWord a).map hi := by
    refine List.map_congr_left fun p h => ?_
    obtain ⟨j, l, rfl⟩ := List.getElem_of_mem h
    have := allowed_pw a j l
    unfold high hi; split_ifs <;> omega
  change PointerCover.join (Normal.copies (0 :: rise 4 _) k.val) _ = _
  rw [this]; rfl
def tg (d p : ℕ) := if p < 3 then d else d + 1 + (p - 3)
def shd (d n : ℕ) (w : Word) : Word := w.map fun p => if p < d then p else p + n
theorem digits_t (d i : ℕ) (o : Option Expr) (f : NONote) (s : Cnf) : digits d i [] = [] ∧ digits d i ((o, f) :: s) = (i :: (powerWord f.val).map (tg d)) ++ shd d (i :: (powerWord f.val).map (tg d)).length (digits d (i + 1) s) := ⟨rfl, rfl⟩
theorem real_t (i j : ℕ) (a b : Expr) (s : Cnf) : realize i .seed = .seed ∧ realize i (.move j a b s) = Mixed.raise^[j - i] (.move (realize j a) (realize j b) s.length (fun k => (s[k].1.elim .seed (realize j))) (digits s.length 0 s)) := by
  refine ⟨rfl, ?_⟩
  have r : ∀ (p : Mixed) n, raises p n = Mixed.raise^[n] p := by
    intro p n; induction n with | zero => rfl | succ n h => rw [Function.iterate_succ_apply', ← h]; rfl
  have k : ∀ (s : Cnf) (k : ℕ) (h : k < s.length), realizeKid j s k = s[k].1.elim .seed (realize j) := by
    intro s; induction s with
    | nil => intro k h; exact absurd h (Nat.not_lt_zero _)
    | cons x s ih => obtain ⟨_ | x, _⟩ := x <;> rintro (_ | k) h <;> first | rfl | exact ih k _
  rw [realize, r]; congr 2; funext m; exact k s m m.isLt
theorem canon_t (p : Mixed) : canonical p = realize 0 (tidy (p.toExpr 0)) := rfl

/-! tapes -/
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

/-! parser -/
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

/-! codes, order, covering, trees -/
theorem print_t (p : Mixed) : emitTape (epsStep 5) p = stem ++ (canonical p).rows (T 0) := rfl
theorem code_t (U : Pat) : standard (epsStep 5) U ↔ ∃ p, decode (epsStep 5) U = some p ∧ emitTape (epsStep 5) p = U := by
  unfold standard rewriteTape; exact Option.map_eq_some_iff
theorem before_t (u v : QiCode) : before u v ↔ cmpExpr ((canonical (source (epsStep 5) u.val)).toExpr 0) ((canonical (source (epsStep 5) v.val)).toExpr 0) = .lt := Iff.rfl
theorem src_t (U : Pat) : source (epsStep 5) U = (decode (epsStep 5) U).getD .seed := rfl
theorem cov_t (U V : Pat) : RoadFiniteProof.Reduce.Covers U V ↔ (decode (epsStep 5) U).isSome = true ∧ (decode (epsStep 5) V).isSome = true ∧ Four.check (source (epsStep 5) U).shape (source (epsStep 5) V).shape = true := by
  rw [Four.check_iff]; exact covers_iff
theorem val_t (n : ℕ) (x y z : Four) : valN n (.atom 0) = [] ∧ valN n (.atom 3) = [] ∧ valN n (.atom 1) = [(none, 0)] ∧ valN n (.atom 2) = [(some .seed, 0)] ∧
    valN n (.branch 0 x y z) = cnfAdd (valN n x) (valN n y) ∧ valN n (.branch 1 x y z) = cnfMulPow (valN n x) (ordFour y) ∧
    valN n (.branch 2 x y z) = [(some (.move n (headExpr (valN n x)) (headExpr (valN n y)) (valN n z)), 0)] ∧ valN n (.branch 3 x y z) = valN (n+1) z := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- the hypothesis of (REN): the quantifier-free form against the one in Lean. -/
theorem ren_t (f : ℕ → ℕ) (d j p : ℕ) : (∀ m, f p = j + m ↔ p = d + m) ↔ (p < d ∧ f p < j ∨ d ≤ p ∧ f p = j + (p - d)) := by
  constructor
  · intro h
    by_cases l : p < d
    · refine .inl ⟨l, ?_⟩; by_contra g; have := (h (f p - j)).mp (by omega); omega
    · exact .inr ⟨by omega, (h (p - d)).mpr (by omega)⟩
  · rintro (h | h) m <;> omega
/-- "first atom" and "atom of the first term" differ on a sum that is not sorted. -/
theorem hd_unsorted : headExpr [(none, 0), (some (.move 0 .seed .seed []), 0)] = .seed := rfl
theorem F_t : factorRows = [([0,1,2,3,4,5],3), ([3,4,5,6],1), ([3,4,5,6,7],2), ([5,6,7,8],1), ([0,1,2,6,8,9],3)] := by decide
theorem stem_t : stem = [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2)] := by decide
#print axioms cmp_t
#print axioms shape_t
#print axioms real_t
#print axioms rows_t
#print axioms parse_t
#print axioms ren_t
end Third
