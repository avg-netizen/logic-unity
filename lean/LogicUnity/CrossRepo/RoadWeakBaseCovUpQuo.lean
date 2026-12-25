import LogicUnity.CrossRepo.RoadWeakBaseCovUpTree

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side, part 5: membership and quotient

After `cover-order/PROOF.md`, section 3. In every model of RCA₀, one program with four parts; the value 0 says "not a member", and otherwise the value is the new name + 1.
* `qT t T`: a label tree t and a set T of label trees; the new name T/t is for the trees x of T with t ≰ x.
* `qW w X`: a word w and a list X of parts; the first part with w is replaced.
* `qC t M`: the segments M after the cut by t = K(P,b) at r = rd b; the value 0 also if P is not in F(r). `qM t M`: each set F of M with P in F is replaced by F/P.
**`Mem t T`** and **`quo t T`** are the membership and the quotient for the names with boxes. The members of E (T = 0) are the label trees (`lab_zero`, `lab_K`).
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k m n p q r s t u w x y z a b c d X Y Z M T S : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### One step of the program, for given earlier values -/

/-- The number d is below the bound n. -/
theorem sig_bl : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Bl (v 0) (v 1) := by unfold Bl; tdd
/-- b is a part or a tree name of the kind i. -/
def Kd (i : ℕ) (b : 𝔐.N) : Prop := b ≠ 0 ∧ lb b = sc i
theorem sig_kd (i : ℕ) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Kd i (v 0) := by
  have : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => lb (v 0) = sc i := by generalize (sc i : 𝔐.N) = c; tdd
  have z : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 = 0 := by tdd
  exact z.not.and this
theorem Kd.uniq {i j : ℕ} (h : Kd i b) (k : Kd j b) : i = j := sc_inj.mp (h.2.symm.trans k.2)

section
variable (T W C M' : 𝔐.N → 𝔐.N → 𝔐.N) (s1 s2 s3 : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N)
open Classical in
/-- A part b of a list, with the word w: the new parts in front of r, + 1. -/
noncomputable def pW (w b r X : 𝔐.N) : 𝔐.N :=
  if Kd 0 b then (if s1 w (t1 b) (t2 b) = 0 then 0 else
    cons (nC (pd (W (fst (pd (s1 w (t1 b) (t2 b)))) (t1 b))) (t2 b)) (cons (nC (t1 b) (pd (W (snd (pd (s1 w (t1 b) (t2 b)))) (t2 b)))) r) + 1) else
  if Kd 1 b then (if w = 0 then r + 1 else 0) else
  if Kd 2 b then (if w = cons (pair 1 (snd (hd w))) 0 ∧ ¬ T (snd (hd w)) (t1 b) = 0 then cons (nL (pd (T (snd (hd w)) (t1 b)))) r + 1 else 0) else
  if Kd 3 b then (if w = cons (pair 0 (snd (hd w))) 0 ∧ ¬ T (snd (hd w)) (t1 b) = 0 ∧ Bl (rd (snd (hd w))) (t2 b) then
    cons (nB (pd (T (snd (hd w)) (t1 b))) (t2 b)) (cons (nB (t1 b) (rd (snd (hd w)) + 1)) r) + 1 else 0) else
  if Kd 4 b ∧ cons (nW (t1 b)) 0 < X + 1 then (if w = 0 then r + 1 else if s2 w (t1 b) 0 = 0 then 0 else
    cons (nW (pd (W (fst (pd (s2 w (t1 b) 0))) (t1 b)))) (cons (nC (cons (nW (pd (W (fst (pd (s2 w (t1 b) 0))) (t1 b)))) 0) (cons (nC (t1 b) (pd (W (snd (pd (s2 w (t1 b) 0))) (cons (nW (t1 b)) 0)))) 0)) r) + 1) else 0
open Classical in
noncomputable def pL (w X : 𝔐.N) : 𝔐.N :=
  if X = 0 then 0 else if pW T W s1 s2 w (hd X) (tl X) X = 0 then (if W w (tl X) = 0 then 0 else cons (hd X) (pd (W w (tl X))) + 1) else pW T W s1 s2 w (hd X) (tl X) X
open Classical in
/-- F ∖ P: the quotient, if P is a member, and F itself if not. -/
noncomputable def sb (P F : 𝔐.N) : 𝔐.N := if T P F = 0 then F else pd (T P F)
open Classical in
noncomputable def pC (t X : 𝔐.N) : 𝔐.N :=
  if X = 0 ∨ ¬ Kd 3 (hd X) then 0 else
  if ¬ tl X = 0 ∧ rd (kr t) + 1 < t2 (hd (tl X)) then (if C t (tl X) = 0 then 0 else cons (nB (sb T (kl t) (t1 (hd X))) (t2 (hd X))) (pd (C t (tl X))) + 1) else
  if Bl (rd (kr t)) (t2 (hd X)) ∧ ¬ T (kl t) (t1 (hd X)) = 0 then cons (nB (pd (T (kl t) (t1 (hd X)))) (t2 (hd X))) (cons (nB (t1 (hd X)) (rd (kr t) + 1)) (tl X)) + 1 else 0
open Classical in
noncomputable def pM (t X : 𝔐.N) : 𝔐.N :=
  if X = 0 then 0 else cons (if Kd 3 (hd X) then nB (sb T (kl t) (t1 (hd X))) (t2 (hd X)) else hd X) (M' t (tl X))
open Classical in
noncomputable def pT (t X : 𝔐.N) : 𝔐.N :=
  if X = 0 then (if t = 0 then nD 0 + 1 else if ¬ t = Kp (kl t) (kr t) ∨ T (kr t) 0 = 0 ∨ T (kl t) 0 = 0 then 0 else nq (pd (T (kr t) 0)) (nS (rd (kr t)) (cons (nB (pd (T (kl t) 0)) 0) 0)) + 1) else
  if Kd 5 X then (if s3 t (t1 X) 0 = 0 then 0 else nD (pd (W (pd (s3 t (t1 X) 0)) (t1 X))) + 1) else
  if Kd 6 X then (if t = 0 then nD 0 + 1 else if ¬ t = Kp (kl t) (kr t) ∨ T (kr t) X = 0 ∨ T (kl t) X = 0 then 0 else
    if rd (kr t) < t1 X then nq (pd (T (kr t) X)) (nS (rd (kr t)) (ap (M' t (t2 X)) (cons (nB (pd (T (kl t) X)) (t1 X + 1)) 0))) + 1 else
    if C t (t2 X) = 0 then 0 else nq (pd (T (kr t) X)) (nS (t1 X) (pd (C t (t2 X)))) + 1) else 0
end

/-! ### The searches -/

/-- The three searches: a word is cut into two, a word over X begins with a member of X, a tree has a reading in X. -/
theorem srch3 : ∃ s1 s2 s3 : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N,
    (∀ {n : ℕ} {f g h k : (Fin n → 𝔐.N) → 𝔐.N}, Fn f → Fn g → Fn h → Fn k → Fn (fun v => s1 (f v) (g v) (h v) (k v)) ∧ Fn (fun v => s2 (f v) (g v) (h v) (k v)) ∧ Fn (fun v => s3 (f v) (g v) (h v) (k v))) ∧
    (∀ s w X Y, (s1 s w X Y = 0 → ∀ u v, ap u v = w → u ≤ w → ¬ (fst (snd (ent s (pair u X))) ≠ 0 ∧ fst (snd (ent s (pair v Y))) ≠ 0)) ∧
      (s1 s w X Y ≠ 0 → fst (pd (s1 s w X Y)) ≤ w ∧ ap (fst (pd (s1 s w X Y))) (snd (pd (s1 s w X Y))) = w ∧ fst (snd (ent s (pair (fst (pd (s1 s w X Y))) X))) ≠ 0 ∧ fst (snd (ent s (pair (snd (pd (s1 s w X Y))) Y))) ≠ 0)) ∧
    (∀ s w X Y, (s2 s w X Y = 0 → ∀ u v, ap u v = w → u ≤ w → u ≠ 0 → ¬ (fst (snd (ent s (pair u X))) ≠ 0 ∧ fst (snd (ent s (pair v (cons (nW X) 0)))) ≠ 0)) ∧
      (s2 s w X Y ≠ 0 → fst (pd (s2 s w X Y)) ≤ w ∧ ap (fst (pd (s2 s w X Y))) (snd (pd (s2 s w X Y))) = w ∧ fst (pd (s2 s w X Y)) ≠ 0 ∧ fst (snd (ent s (pair (fst (pd (s2 s w X Y))) X))) ≠ 0 ∧ fst (snd (ent s (pair (snd (pd (s2 s w X Y))) (cons (nW X) 0)))) ≠ 0)) ∧
    (∀ s t X Y, (s3 s t X Y = 0 → ∀ w, w ≤ t → dc w = t → fst (snd (ent s (pair w X))) = 0) ∧
      (s3 s t X Y ≠ 0 → pd (s3 s t X Y) ≤ t ∧ dc (pd (s3 s t X Y)) = t ∧ fst (snd (ent s (pair (pd (s3 s t X Y)) X))) ≠ 0)) := by
  have nw1 : Fn fun v : Fin 1 → 𝔐.N => cons (nW (v 0)) 0 := by unfold nW; generalize (sc 4 : 𝔐.N) = c; tdd
  obtain ⟨S1, h1, e1⟩ := srch_ex (𝔐 := 𝔐) (R := fun c p => fst p < fst (snd c) + 1 ∧ ap (fst p) (snd p) = fst (snd c) ∧ ¬ fst (snd (ent (fst c) (pair (fst p) (fst (snd (snd c)))))) = 0 ∧ ¬ fst (snd (ent (fst c) (pair (snd p) (snd (snd (snd c)))))) = 0) (by tdd [fn_ap.app2])
  obtain ⟨S2, h2, e2⟩ := srch_ex (𝔐 := 𝔐) (R := fun c p => fst p < fst (snd c) + 1 ∧ ap (fst p) (snd p) = fst (snd c) ∧ ¬ fst p = 0 ∧ ¬ fst (snd (ent (fst c) (pair (fst p) (fst (snd (snd c)))))) = 0 ∧ ¬ fst (snd (ent (fst c) (pair (snd p) (cons (nW (fst (snd (snd c)))) 0)))) = 0) (by tdd [fn_ap.app2, nw1.app1])
  obtain ⟨S3, h3, e3⟩ := srch_ex (𝔐 := 𝔐) (R := fun c p => p < fst (snd c) + 1 ∧ dc p = fst (snd c) ∧ ¬ fst (snd (ent (fst c) (pair p (fst (snd (snd c)))))) = 0) (by tdd [fn_dc.app1])
  have bd {u v w : 𝔐.N} (h : ap u v = w) (l : u ≤ w) : pair u v < pair w w + 1 := (lt_succ_le _ _).mpr (pair_mono l (h ▸ (ap_le u v).1))
  refine ⟨fun s w X Y => S1 (pair s (pair w (pair X Y))) (pair w w), fun s w X Y => S2 (pair s (pair w (pair X Y))) (pair w w), fun s w X Y => S3 (pair s (pair w (pair X Y))) w, fun a b c d => ⟨h1.app2 (.pair a (.pair b (.pair c d))) (.pair b b), h2.app2 (.pair a (.pair b (.pair c d))) (.pair b b), h3.app2 (.pair a (.pair b (.pair c d))) b⟩,
    fun s w X Y => ⟨fun h u v e l k => ?_, fun h => ?_⟩, fun s w X Y => ⟨fun h u v e l u0 k => ?_, fun h => ?_⟩, fun s w X Y => ⟨fun h u l e => ?_, fun h => ?_⟩⟩
  · have := (e1 _ _).1 h (pair u v) (bd e l); simp only [fst_pair, snd_pair] at this; exact this ⟨(lt_succ_le _ _).mpr l, e, k.1, k.2⟩
  · have := (e1 _ _).2 h; simp only [fst_pair, snd_pair] at this; exact ⟨(lt_succ_le _ _).mp this.1, this.2⟩
  · have := (e2 _ _).1 h (pair u v) (bd e l); simp only [fst_pair, snd_pair] at this; exact this ⟨(lt_succ_le _ _).mpr l, e, u0, k.1, k.2⟩
  · have := (e2 _ _).2 h; simp only [fst_pair, snd_pair] at this; exact ⟨(lt_succ_le _ _).mp this.1, this.2⟩
  · have := (e3 _ _).1 h u ((lt_succ_le _ _).mpr l); simp only [fst_pair, snd_pair] at this; by_contra k; exact this ⟨(lt_succ_le _ _).mpr l, e, k⟩
  · have := (e3 _ _).2 h; simp only [fst_pair, snd_pair] at this; exact ⟨(lt_succ_le _ _).mp this.1, this.2.1, this.2.2⟩

/-! ### The program -/

section
variable {n : ℕ} {f g h : (Fin n → 𝔐.N) → 𝔐.N}
theorem fn_nd (i : ℕ) (hf : Fn f) (hg : Fn g) (hh : Fn h) : Fn fun x => node (sc i) (f x) (g x) (h x) := by
  unfold node; exact .cons (.const _) (.cons hf (.cons hg hh))
theorem fn_nC (hf : Fn f) (hg : Fn g) : Fn fun x => nC (f x) (g x) := fn_nd 0 hf hg (.const _)
theorem fn_nL (hf : Fn f) : Fn fun x => nL (f x) := fn_nd 2 hf (.const _) (.const _)
theorem fn_nB (hf : Fn f) (hg : Fn g) : Fn fun x => nB (f x) (g x) := fn_nd 3 hf hg (.const _)
theorem fn_nW (hf : Fn f) : Fn fun x => nW (f x) := fn_nd 4 hf (.const _) (.const _)
theorem fn_nD (hf : Fn f) : Fn fun x => nD (f x) := fn_nd 5 hf (.const _) (.const _)
theorem fn_nS (hf : Fn f) (hg : Fn g) : Fn fun x => nS (f x) (g x) := fn_nd 6 hf hg (.const _)
theorem fn_nq (hf : Fn f) (hg : Fn g) : Fn fun x => nq (f x) (g x) := by
  have z : Fn fun _ : Fin n → 𝔐.N => (0 : 𝔐.N) := .const _
  have l := fn_nW (Fn.cons (fn_nL hg) z)
  exact fn_nD (.cons (fn_nC (.cons (fn_nW (.cons (fn_nC (.cons l z) (.cons (fn_nB hf z) z)) z)) z) (.cons l z)) z)
end

/-- What the searches give, for a membership W of words. -/
def Sch (W : 𝔐.N → 𝔐.N → 𝔐.N) (s1 s2 s3 : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) (w Z : 𝔐.N) : Prop :=
  (∀ X Y, X < Z → Y < Z → (s1 w X Y = 0 → ∀ u v, ap u v = w → u ≤ w → ¬ (W u X ≠ 0 ∧ W v Y ≠ 0)) ∧
    (s1 w X Y ≠ 0 → fst (pd (s1 w X Y)) ≤ w ∧ ap (fst (pd (s1 w X Y))) (snd (pd (s1 w X Y))) = w ∧ W (fst (pd (s1 w X Y))) X ≠ 0 ∧ W (snd (pd (s1 w X Y))) Y ≠ 0)) ∧
  (∀ X, X < Z → cons (nW X) 0 ≤ Z → (s2 w X 0 = 0 → ∀ u v, ap u v = w → u ≤ w → u ≠ 0 → ¬ (W u X ≠ 0 ∧ W v (cons (nW X) 0) ≠ 0)) ∧
    (s2 w X 0 ≠ 0 → fst (pd (s2 w X 0)) ≤ w ∧ ap (fst (pd (s2 w X 0))) (snd (pd (s2 w X 0))) = w ∧ fst (pd (s2 w X 0)) ≠ 0 ∧ W (fst (pd (s2 w X 0))) X ≠ 0 ∧ W (snd (pd (s2 w X 0))) (cons (nW X) 0) ≠ 0)) ∧
  (∀ X, X < Z → (s3 w X 0 = 0 → ∀ u, u ≤ w → dc u = w → W u X = 0) ∧
    (s3 w X 0 ≠ 0 → pd (s3 w X 0) ≤ w ∧ dc (pd (s3 w X 0)) = w ∧ W (pd (s3 w X 0)) X ≠ 0))

theorem hx_lt (h : X ≠ 0) : t1 (hd X) < X := (Wob.t1_le _).trans_lt (hd_lt h)
theorem hy_lt (h : X ≠ 0) : t2 (hd X) < X := (Wob.t2_le _).trans_lt (hd_lt h)

/-- **The program**, with its four parts as the components of one table. -/
theorem prog_ex : ∃ T W C M' : 𝔐.N → 𝔐.N → 𝔐.N, (Fn (fun v : Fin 2 → 𝔐.N => T (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => W (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => C (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => M' (v 0) (v 1))) ∧
    ∀ t X, ∃ s1 s2 s3 : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Sch W s1 s2 s3 t X ∧ T t X = pT T W C M' s3 t X ∧ W t X = pL T W s1 s2 t X ∧ C t X = pC T C t X ∧ M' t X = pM T M' t X := by
  classical
  obtain ⟨s1, s2, s3, fs, e1, e2, e3⟩ := srch3 (𝔐 := 𝔐)
  let T (s a b : 𝔐.N) : 𝔐.N := fst (ent s (pair a b))
  let W (s a b : 𝔐.N) : 𝔐.N := fst (snd (ent s (pair a b)))
  let C (s a b : 𝔐.N) : 𝔐.N := fst (snd (snd (ent s (pair a b))))
  let M' (s a b : 𝔐.N) : 𝔐.N := snd (snd (snd (ent s (pair a b))))
  have x0 : Fn fun v : Fin 3 → 𝔐.N => v 0 := .var 0
  have x1 : Fn fun v : Fin 3 → 𝔐.N => v 1 := .var 1
  have x2 : Fn fun v : Fin 3 → 𝔐.N => v 2 := .var 2
  have z (c : 𝔐.N) : Fn fun _ : Fin 3 → 𝔐.N => c := .const _
  have aT {f g : (Fin 3 → 𝔐.N) → 𝔐.N} (hf : Fn f) (hg : Fn g) : Fn fun v => T (v 2) (f v) (g v) := by simp only [T]; tdd [hf, hg]
  have aW {f g : (Fin 3 → 𝔐.N) → 𝔐.N} (hf : Fn f) (hg : Fn g) : Fn fun v => W (v 2) (f v) (g v) := by simp only [W]; tdd [hf, hg]
  have aC {f g : (Fin 3 → 𝔐.N) → 𝔐.N} (hf : Fn f) (hg : Fn g) : Fn fun v => C (v 2) (f v) (g v) := by simp only [C]; tdd [hf, hg]
  have aM {f g : (Fin 3 → 𝔐.N) → 𝔐.N} (hf : Fn f) (hg : Fn g) : Fn fun v => M' (v 2) (f v) (g v) := by simp only [M']; tdd [hf, hg]
  have e {f g : (Fin 3 → 𝔐.N) → 𝔐.N} (hf : Fn f) (hg : Fn g) : Sig0 𝔐 fun v => f v = g v := Fn.eqF hf hg
  have hX : Fn fun v : Fin 3 → 𝔐.N => hd (v 1) := by tdd
  have tX : Fn fun v : Fin 3 → 𝔐.N => tl (v 1) := by tdd
  have h1 : Fn fun v : Fin 3 → 𝔐.N => t1 (hd (v 1)) := by tdd
  have h2 : Fn fun v : Fin 3 → 𝔐.N => t2 (hd (v 1)) := by tdd
  have y1 : Fn fun v : Fin 3 → 𝔐.N => t1 (v 1) := by tdd
  have y2 : Fn fun v : Fin 3 → 𝔐.N => t2 (v 1) := by tdd
  have sw : Fn fun v : Fin 3 → 𝔐.N => snd (hd (v 0)) := by tdd
  have kl0 : Fn fun v : Fin 3 → 𝔐.N => kl (v 0) := fn_kl.app1 x0
  have kr0 : Fn fun v : Fin 3 → 𝔐.N => kr (v 0) := fn_kr.app1 x0
  have r0 : Fn fun v : Fin 3 → 𝔐.N => rd (kr (v 0)) := fn_rd.app1 kr0
  have su {f : (Fin 3 → 𝔐.N) → 𝔐.N} (hf : Fn f) : Fn fun v => f v + 1 := by tdd [hf]
  have pp {f : (Fin 3 → 𝔐.N) → 𝔐.N} (hf : Fn f) : Fn fun v => pd (f v) := by tdd [hf]
  have fp {f : (Fin 3 → 𝔐.N) → 𝔐.N} (hf : Fn f) : Fn fun v => fst (pd (f v)) := by tdd [hf]
  have sp {f : (Fin 3 → 𝔐.N) → 𝔐.N} (hf : Fn f) : Fn fun v => snd (pd (f v)) := by tdd [hf]
  have S1 := (fs x2 x0 h1 h2).1
  have S2 := (fs x2 x0 h1 (z 0)).2.1
  have S3 := (fs x2 x0 y1 (z 0)).2.2
  have K {f : (Fin 3 → 𝔐.N) → 𝔐.N} (i : ℕ) (hf : Fn f) : Sig0 𝔐 fun v => Kd i (f v) := (sig_kd i).ap1 hf
  have FW : Fn fun v : Fin 3 → 𝔐.N => pL (T (v 2)) (W (v 2)) (s1 (v 2)) (s2 (v 2)) (v 0) (v 1) := by
    have P : Fn fun v : Fin 3 → 𝔐.N => pW (T (v 2)) (W (v 2)) (s1 (v 2)) (s2 (v 2)) (v 0) (hd (v 1)) (tl (v 1)) (v 1) := by
      unfold pW
      have g4 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => cons (nW (t1 (hd (v 1)))) 0 < v 1 + 1 := by tdd [fn_nW h1]
      have g2 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => v 0 = cons (pair 1 (snd (hd (v 0)))) 0 := by tdd
      have g3 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => v 0 = cons (pair 0 (snd (hd (v 0)))) 0 := by tdd
      have w4 := fn_nW (pp (aW (fp S2) h1))
      exact .ite (K 0 hX) (.ite (e S1 (z 0)) (z 0) (su (.cons (fn_nC (pp (aW (fp S1) h1)) h2) (.cons (fn_nC h1 (pp (aW (sp S1) h2))) tX))))
        (.ite (K 1 hX) (.ite (e x0 (z 0)) (su tX) (z 0))
        (.ite (K 2 hX) (.ite (g2.and (e (aT sw h1) (z 0)).not) (su (.cons (fn_nL (pp (aT sw h1))) tX)) (z 0))
        (.ite (K 3 hX) (.ite (g3.and ((e (aT sw h1) (z 0)).not.and (sig_bl.ap2 (fn_rd.app1 sw) h2))) (su (.cons (fn_nB (pp (aT sw h1)) h2) (.cons (fn_nB h1 (su (fn_rd.app1 sw))) tX))) (z 0))
        (.ite ((K 4 hX).and g4) (.ite (e x0 (z 0)) (su tX) (.ite (e S2 (z 0)) (z 0)
          (su (.cons w4 (.cons (fn_nC (.cons w4 (z 0)) (.cons (fn_nC h1 (pp (aW (sp S2) (.cons (fn_nW h1) (z 0))))) (z 0))) tX))))) (z 0)))))
    unfold pL
    exact .ite (e x1 (z 0)) (z 0) (.ite (e P (z 0)) (.ite (e (aW x0 tX) (z 0)) (z 0) (su (.cons hX (pp (aW x0 tX))))) P)
  have FS {f g : (Fin 3 → 𝔐.N) → 𝔐.N} (hf : Fn f) (hg : Fn g) : Fn fun v => sb (T (v 2)) (f v) (g v) := by
    unfold sb; exact .ite (e (aT hf hg) (z 0)) hg (pp (aT hf hg))
  have FC : Fn fun v : Fin 3 → 𝔐.N => pC (T (v 2)) (C (v 2)) (v 0) (v 1) := by
    unfold pC
    have g1 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => rd (kr (v 0)) + 1 < t2 (hd (tl (v 1))) := by tdd [r0]
    exact .ite ((e x1 (z 0)).or (K 3 hX).not) (z 0) (.ite ((e tX (z 0)).not.and g1) (.ite (e (aC x0 tX) (z 0)) (z 0) (su (.cons (fn_nB (FS kl0 h1) h2) (pp (aC x0 tX)))))
      (.ite ((sig_bl.ap2 r0 h2).and (e (aT kl0 h1) (z 0)).not) (su (.cons (fn_nB (pp (aT kl0 h1)) h2) (.cons (fn_nB h1 (su r0)) tX))) (z 0)))
  have FM : Fn fun v : Fin 3 → 𝔐.N => pM (T (v 2)) (M' (v 2)) (v 0) (v 1) := by
    unfold pM; exact .ite (e x1 (z 0)) (z 0) (.cons (.ite (K 3 hX) (fn_nB (FS kl0 h1) h2) hX) (aM x0 tX))
  have FT : Fn fun v : Fin 3 → 𝔐.N => pT (T (v 2)) (W (v 2)) (C (v 2)) (M' (v 2)) (s3 (v 2)) (v 0) (v 1) := by
    unfold pT
    have g1 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => rd (kr (v 0)) < t1 (v 1) := by tdd [r0]
    have gK : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => ¬ v 0 = Kp (kl (v 0)) (kr (v 0)) := (e x0 (fn_Kp.app2 kl0 kr0)).not
    exact .ite (e x1 (z 0)) (.ite (e x0 (z 0)) (z _) (.ite (gK.or ((e (aT kr0 (z 0)) (z 0)).or (e (aT kl0 (z 0)) (z 0)))) (z 0) (su (fn_nq (pp (aT kr0 (z 0))) (fn_nS r0 (.cons (fn_nB (pp (aT kl0 (z 0))) (z 0)) (z 0)))))))
      (.ite (K 5 x1) (.ite (e S3 (z 0)) (z 0) (su (fn_nD (pp (aW (pp S3) y1)))))
      (.ite (K 6 x1) (.ite (e x0 (z 0)) (z _) (.ite (gK.or ((e (aT kr0 x1) (z 0)).or (e (aT kl0 x1) (z 0)))) (z 0)
        (.ite g1 (su (fn_nq (pp (aT kr0 x1)) (fn_nS r0 (fn_ap.app2 (aM x0 y2) (.cons (fn_nB (pp (aT kl0 x1)) (su y1)) (z 0))))))
        (.ite (e (aC x0 y2) (z 0)) (z 0) (su (fn_nq (pp (aT kr0 x1)) (fn_nS y1 (pp (aC x0 y2))))))))) (z 0)))
  obtain ⟨G, hG, eq⟩ := rec_sum (𝔐 := 𝔐) (H := fun t X s => pair (pT (T s) (W s) (C s) (M' s) (s3 s) t X) (pair (pL (T s) (W s) (s1 s) (s2 s) t X) (pair (pC (T s) (C s) t X) (pM (T s) (M' s) t X)))) (.pair FT (.pair FW (.pair FC FM)))
  refine ⟨fun a b => fst (G a b), fun a b => fst (snd (G a b)), fun a b => fst (snd (snd (G a b))), fun a b => snd (snd (snd (G a b))), ⟨by tdd [hG.app2], by tdd [hG.app2], by tdd [hG.app2], by tdd [hG.app2]⟩, fun t X => ?_⟩
  obtain ⟨s, hs, val⟩ := eq t X
  have vT {a b : 𝔐.N} (l : a + b < t + X) : T s a b = fst (G a b) := by simp only [T]; rw [val _ _ l]
  have vW {a b : 𝔐.N} (l : a + b < t + X) : W s a b = fst (snd (G a b)) := by simp only [W]; rw [val _ _ l]
  have vC {a b : 𝔐.N} (l : a + b < t + X) : C s a b = fst (snd (snd (G a b))) := by simp only [C]; rw [val _ _ l]
  have vM {a b : 𝔐.N} (l : a + b < t + X) : M' s a b = snd (snd (snd (G a b))) := by simp only [M']; rw [val _ _ l]
  have le1 {a b : 𝔐.N} (h : a ≤ t) (k : b < X) : a + b < t + X := add_lt_add_of_le_of_lt h k
  have le2 {a b : 𝔐.N} (h : a < t) (k : b ≤ X) : a + b < t + X := add_lt_add_of_lt_of_le h k
  have klt : kl t ≤ t := (fst_le _).trans (tl_le _)
  have krt : kr t ≤ t := (snd_le _).trans (tl_le _)
  have sch : Sch (fun a b => fst (snd (G a b))) (s1 s) (s2 s) (s3 s) t X := by
    have vt {u v : 𝔐.N} (h : ap u v = t) : v ≤ t ∧ (u ≠ 0 → v < t) := h ▸ ap_le u v
    refine ⟨fun Y Z hY hZ => ⟨fun h u v a l k => (e1 s t Y Z).1 h u v a l ?_, fun h => ?_⟩, fun Y hY hZ => ⟨fun h u v a l u0 k => (e2 s t Y 0).1 h u v a l u0 ?_, fun h => ?_⟩, fun Y hY => ⟨fun h u l a => ?_, fun h => ?_⟩⟩
    · rw [val _ _ (le1 l hY), val _ _ (le1 (vt a).1 hZ)]; exact k
    · obtain ⟨a, b, c, d⟩ := (e1 s t Y Z).2 h
      rw [val _ _ (le1 a hY)] at c; rw [val _ _ (le1 (vt b).1 hZ)] at d; exact ⟨a, b, c, d⟩
    · rw [val _ _ (le1 l hY), val _ _ (le2 ((vt a).2 u0) hZ)]; exact k
    · obtain ⟨a, b, u0, c, d⟩ := (e2 s t Y 0).2 h
      rw [val _ _ (le1 a hY)] at c; rw [val _ _ (le2 ((vt b).2 u0) hZ)] at d; exact ⟨a, b, u0, c, d⟩
    · have := (e3 s t Y 0).1 h u l a; rwa [val _ _ (le1 l hY)] at this
    · obtain ⟨a, b, c⟩ := (e3 s t Y 0).2 h
      rw [val _ _ (le1 a hY)] at c; exact ⟨a, b, c⟩
  refine ⟨s1 s, s2 s, s3 s, sch, ?_, ?_, ?_, ?_⟩ <;> beta_reduce <;> rw [hs]
  · rw [fst_pair]
    by_cases X0 : X = 0
    · by_cases t0 : t = 0
      · rw [pT, pT, if_pos X0, if_pos X0, if_pos t0, if_pos t0]
      · rw [pT, pT, if_pos X0, if_pos X0, if_neg t0, if_neg t0, vT (le2 (kr_lt t0) _root_.zero_le), vT (le2 (kl_lt t0) _root_.zero_le)]
    by_cases k5 : Kd 5 X
    · rw [pT, pT, if_neg X0, if_neg X0, if_pos k5, if_pos k5]
      by_cases σ : s3 s t (t1 X) 0 = 0
      · rw [if_pos σ, if_pos σ]
      · rw [if_neg σ, if_neg σ, vW (le1 ((sch.2.2 _ (t1_lt X0)).2 σ).1 (t1_lt X0))]
    by_cases k6 : Kd 6 X
    · rw [pT, pT, if_neg X0, if_neg X0, if_neg k5, if_neg k5, if_pos k6, if_pos k6]
      by_cases t0 : t = 0
      · rw [if_pos t0, if_pos t0]
      · rw [if_neg t0, if_neg t0, vT (le2 (kr_lt t0) le_rfl), vT (le2 (kl_lt t0) le_rfl), vC (le1 le_rfl (t2_lt X0)), vM (le1 le_rfl (t2_lt X0))]
    · rw [pT, pT, if_neg X0, if_neg X0, if_neg k5, if_neg k5, if_neg k6, if_neg k6]
  · rw [snd_pair, fst_pair]
    by_cases X0 : X = 0
    · rw [pL, pL, if_pos X0, if_pos X0]
    have P : pW (T s) (W s) (s1 s) (s2 s) t (hd X) (tl X) X = pW (fun a b => fst (G a b)) (fun a b => fst (snd (G a b))) (s1 s) (s2 s) t (hd X) (tl X) X := by
      have a := vT (le1 (a := snd (hd t)) (b := t1 (hd X)) ((snd_le _).trans (hd_le _)) (hx_lt X0))
      by_cases k0 : Kd 0 (hd X)
      · rw [pW, pW, if_pos k0, if_pos k0]
        by_cases σ : s1 s t (t1 (hd X)) (t2 (hd X)) = 0
        · rw [if_pos σ, if_pos σ]
        · obtain ⟨l, e, -⟩ := (sch.1 _ _ (hx_lt X0) (hy_lt X0)).2 σ
          have l' := (ap_le (fst (pd (s1 s t (t1 (hd X)) (t2 (hd X))))) (snd (pd (s1 s t (t1 (hd X)) (t2 (hd X)))))).1
          rw [e] at l'
          rw [if_neg σ, if_neg σ, vW (le1 l (hx_lt X0)), vW (le1 l' (hy_lt X0))]
      by_cases k1 : Kd 1 (hd X)
      · rw [pW, pW, if_neg k0, if_neg k0, if_pos k1, if_pos k1]
      by_cases k2 : Kd 2 (hd X)
      · rw [pW, pW, if_neg k0, if_neg k0, if_neg k1, if_neg k1, if_pos k2, if_pos k2, a]
      by_cases k3 : Kd 3 (hd X)
      · rw [pW, pW, if_neg k0, if_neg k0, if_neg k1, if_neg k1, if_neg k2, if_neg k2, if_pos k3, if_pos k3, a]
      by_cases k4 : Kd 4 (hd X) ∧ cons (nW (t1 (hd X))) 0 < X + 1
      · rw [pW, pW, if_neg k0, if_neg k0, if_neg k1, if_neg k1, if_neg k2, if_neg k2, if_neg k3, if_neg k3, if_pos k4, if_pos k4]
        have g := (lt_succ_le _ _).mp k4.2
        by_cases σ : s2 s t (t1 (hd X)) 0 = 0
        · rw [if_pos σ, if_pos σ]
        · obtain ⟨l, e, u0, -⟩ := (sch.2.1 _ (hx_lt X0) g).2 σ
          have l' := (ap_le (fst (pd (s2 s t (t1 (hd X)) 0))) (snd (pd (s2 s t (t1 (hd X)) 0)))).2 u0
          rw [e] at l'
          rw [if_neg σ, if_neg σ, vW (le1 l (hx_lt X0)), vW (le2 l' g)]
      · rw [pW, pW, if_neg k0, if_neg k0, if_neg k1, if_neg k1, if_neg k2, if_neg k2, if_neg k3, if_neg k3, if_neg k4, if_neg k4]
    rw [pL, pL, if_neg X0, if_neg X0, P, vW (le1 le_rfl (tl_lt X0))]
  · rw [snd_pair, snd_pair, fst_pair]
    by_cases X0 : X = 0
    · rw [pC, pC, if_pos (.inl X0), if_pos (.inl X0)]
    · simp only [pC, sb, vT (le1 klt (hx_lt X0)), vC (le1 le_rfl (tl_lt X0))]
  · rw [snd_pair, snd_pair, snd_pair]
    by_cases X0 : X = 0
    · rw [pM, pM, if_pos X0, if_pos X0]
    · simp only [pM, sb, vT (le1 klt (hx_lt X0)), vM (le1 le_rfl (tl_lt X0))]

noncomputable def qT : 𝔐.N → 𝔐.N → 𝔐.N := prog_ex.choose
noncomputable def qW : 𝔐.N → 𝔐.N → 𝔐.N := prog_ex.choose_spec.choose
noncomputable def qC : 𝔐.N → 𝔐.N → 𝔐.N := prog_ex.choose_spec.choose_spec.choose
noncomputable def qM : 𝔐.N → 𝔐.N → 𝔐.N := prog_ex.choose_spec.choose_spec.choose_spec.choose
theorem fn_qT : Fn fun v : Fin 2 → 𝔐.N => qT (v 0) (v 1) := prog_ex.choose_spec.choose_spec.choose_spec.choose_spec.1.1
theorem fn_qW : Fn fun v : Fin 2 → 𝔐.N => qW (v 0) (v 1) := prog_ex.choose_spec.choose_spec.choose_spec.choose_spec.1.2.1
theorem fn_qC : Fn fun v : Fin 2 → 𝔐.N => qC (v 0) (v 1) := prog_ex.choose_spec.choose_spec.choose_spec.choose_spec.1.2.2.1
theorem fn_qM : Fn fun v : Fin 2 → 𝔐.N => qM (v 0) (v 1) := prog_ex.choose_spec.choose_spec.choose_spec.choose_spec.1.2.2.2
/-- **The clauses of the program.** -/
theorem prog (t X : 𝔐.N) : ∃ s1 s2 s3 : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Sch qW s1 s2 s3 t X ∧ qT t X = pT qT qW qC qM s3 t X ∧ qW t X = pL qT qW s1 s2 t X ∧ qC t X = pC qT qC t X ∧ qM t X = pM qT qM t X :=
  prog_ex.choose_spec.choose_spec.choose_spec.choose_spec.2 t X
/-- **The label tree t is in the set T.** -/
def Mem (t T : 𝔐.N) : Prop := qT t T ≠ 0
theorem sig_mem : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Mem (v 0) (v 1) := by have := fn_qT (𝔐 := 𝔐); unfold Mem; simp only [ne_eq]; tdd [this.app2]
/-- **The quotient T/t.** -/
noncomputable def quo (t T : 𝔐.N) : 𝔐.N := pd (qT t T)
theorem fn_quo : Fn fun v : Fin 2 → 𝔐.N => quo (v 0) (v 1) := by have := fn_qT (𝔐 := 𝔐); unfold quo; tdd [this.app2]
/-- **The members of E are the label trees**: 0, and K(P,b) for label trees P and b. -/
theorem lab_zero : Mem (0 : 𝔐.N) 0 := by
  obtain ⟨s1, s2, s3, _, h, _⟩ := prog (0 : 𝔐.N) (0 : 𝔐.N)
  rw [Mem, h, pT, if_pos rfl, if_pos rfl]; exact succ_ne_zero _
theorem mem_E (t0 : t ≠ 0) : Mem t 0 ↔ t = Kp (kl t) (kr t) ∧ Mem (kr t) 0 ∧ Mem (kl t) 0 := by
  obtain ⟨s1, s2, s3, _, h, _⟩ := prog t (0 : 𝔐.N)
  rw [Mem, h, pT, if_pos rfl, if_neg t0]; split_ifs with c
  · exact iff_of_false (fun h => h rfl) fun h => c.elim (fun k => k h.1) fun k => k.elim h.2.1 h.2.2
  · obtain ⟨a, b⟩ := not_or.mp c; obtain ⟨b, c⟩ := not_or.mp b
    exact iff_of_true (succ_ne_zero _) ⟨not_not.mp a, b, c⟩
theorem lab_K (P b : 𝔐.N) : Mem (Kp P b) 0 ↔ Mem P 0 ∧ Mem b 0 := by rw [mem_E (Kp_ne _ _)]; simp only [kl_K, kr_K, true_and]; exact and_comm

/-! ### The least values -/

/-- T is the name of a set of label trees: E, or of the kinds `nD`, `nS`. -/
def TN (T : 𝔐.N) : Prop := T = 0 ∨ Kd 5 T ∨ Kd 6 T
theorem kd_v (h : Kd 5 T) : v T = H 0 (V (t1 T)) := by rw [v_eq, sv, if_neg h.1]; simp [h.2, sc_inj]
theorem kd_v6 (h : Kd 6 T) : v T = H (Nj (t1 T + 1)) (V (t2 T)) := by rw [v_eq, sv, if_neg h.1]; simp [h.2, sc_inj]
/-- **v(T) > G([]) for each name T of a set of labels**, also of the empty set. -/
theorem v_low (h : TN T) : cE (gE 0) (v T) = .lt := by
  rw [gE_F]
  rcases h with rfl | h | h
  · rw [v_E, ell_F]; exact F_less (cE_seed (F_ne _ _)) (Wob.bd_nil _)
  · rw [kd_v h, H, F_same]; exact cC_zero (Wob.ins_ne _ _)
  · rw [kd_v6 h, H]; exact F_less (cE_seed (nj_ne _)) (Wob.bd_nil _)

/-- The quotient of a name is a name. -/
theorem tn_quo (h : Mem t T) : TN (quo t T) := by
  have n5 (X : 𝔐.N) : TN (nD X) := .inr (.inl ⟨node_ne _ _ _ _, by rw [nD, lb_node]⟩)
  obtain ⟨s1, s2, s3, _, e, _⟩ := prog t T
  rw [Mem, e] at h; rw [quo, e]
  unfold pT at h ⊢
  split_ifs at h ⊢ <;> first | exact absurd rfl h | (rw [pd_succ]; exact n5 _)

end LogicUnity.CrossRepo.WeakBase.Cup
