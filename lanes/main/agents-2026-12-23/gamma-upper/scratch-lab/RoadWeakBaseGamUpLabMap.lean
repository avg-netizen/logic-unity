import LogicUnity.CrossRepo.RoadWeakBaseGamUpLabVal

/-!
# WEAK BASE, the well-order for the terms behind all recognized tapes, upper side: the sets of labels, part 3: the map into a quotient

After `nt-order/PROOF.md`, section 3. In every model of RCA₀, by recursion on codes.
* `fp t b x`, `Ft t X x`: for t, x in a part b, or a list X, with not t ≤ x: the code of x in b/t (the list `qq t b`), in X/t (`Qt t X`). For a product: x with the first place that fails. For words: the letters up to the first one that is ≥ the first letter of t. For T(A,C) and the labels: the outermost nodes that match the root of t change.
* **`map_in`**: the code of x is an element of the quotient: nothing is lost.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup.Rk
variable {𝔐 : Model.{0}} [RCA0 𝔐] {k l m n p q r s t u v w x y z a b c d e x' y' A C X Y Z T T' X' Y' : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Cup (sc sc_inj)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### One step, for given earlier values -/

/-- One more letter l in front, for a code of a word in the quotient of a set of words. -/
noncomputable def cf0 (l r : 𝔐.N) : 𝔐.N := nd 0 (nd 2 l (t1 r)) 0
noncomputable def cf1 (l r : 𝔐.N) : 𝔐.N := nd 1 (nd 0 (nd 0 (nd 0 (nd 2 l (t1 (t1 (t1 (t1 r))))) 0) (t2 (t1 (t1 r)))) 0) 0
/-- One more letter l in front, for a word with a constant. -/
noncomputable def cw (l r : 𝔐.N) : 𝔐.N := nd 0 (nd 0 (nd 0 (nd 2 l (t1 (t1 (t1 r)))) 0) (t2 (t1 r))) 0
/-- The three kinds of letters for T(A,C)/b(u,w). -/
def l1 (b : 𝔐.N) : 𝔐.N := nd 0 (nd 0 b o0) 0
def l2 (r : 𝔐.N) : 𝔐.N := nd 1 (nd 0 (nd 0 r o0) 0) 0
def l3 (r : 𝔐.N) : 𝔐.N := nd 1 (nd 1 (nd 0 (nd 0 r o0) 0) 0) 0
section
variable (f F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N)
open Classical in
noncomputable def mP (t T x : 𝔐.N) : 𝔐.N :=
  if Le (t1 t) (t1 x) then nd 1 (nd 0 (nd 0 (t1 x) (F (t2 t) (t2 T) (t2 x))) 0) 0 else nd 0 (nd 0 (F (t1 t) (t1 T) (t1 x)) (t2 x)) 0
open Classical in
noncomputable def mW (t T x : 𝔐.N) : 𝔐.N :=
  if x = 0 then nd 0 0 0 else if Le (t1 t) (t1 x) then nd 1 (nd 0 (nd 0 o0 (nd 0 (nd 0 (t1 x) (f (t2 t) T (t2 x))) 0)) 0) 0 else
  if lb (f t T (t2 x)) = sc 0 then cf0 (F (t1 t) (t1 T) (t1 x)) (f t T (t2 x)) else cf1 (F (t1 t) (t1 T) (t1 x)) (f t T (t2 x))
open Classical in
noncomputable def mT0 (t T x : 𝔐.N) : 𝔐.N :=
  if lb x = sc 2 then nd 0 (nd 2 (t1 x) (t1 (f t T (t2 x)))) 0 else if lb x = sc 3 then nd 0 (nd 3 (t1 (f t T (t1 x))) (t1 (f t T (t2 x)))) 0 else
  nd 0 (nd 0 (F (t1 t) (t2 T) (t1 x)) 0) 0
open Classical in
noncomputable def mT2 (t T x : 𝔐.N) : 𝔐.N :=
  if lb x = sc 2 then (if Le (t2 t) (t2 x) then nd 0 (nd 2 (F (t1 t) (t1 T) (t1 x)) (t1 (f t T (t2 x)))) 0 else nd 0 (nd 0 (nd 0 (nd 0 (t1 x) (f (t2 t) T (t2 x))) 0) 0) 0) else
  if lb x = sc 3 then nd 0 (nd 3 (t1 (f t T (t1 x))) (t1 (f t T (t2 x)))) 0 else nd 0 (nd 0 (nd 1 (t1 x) 0) 0) 0
open Classical in
noncomputable def mT3 (t T x : 𝔐.N) : 𝔐.N :=
  if lb x = sc 2 then cw (l1 (t1 x)) (f t T (t2 x)) else
  if lb x = sc 3 then (if Le (t1 t) (t1 x) then cw (l3 (f (t2 t) T (t2 x))) (f t T (t1 x)) else cw (l2 (f (t1 t) T (t1 x))) (f t T (t2 x))) else nd 0 (nd 0 o0 (t1 x)) 0
open Classical in
noncomputable def mL (t T x : 𝔐.N) : 𝔐.N :=
  if x = 0 then nd 0 (nd 0 o0 0) 0 else
  if lb x = lb t then (if Le (t1 t) (t1 x) then nd 0 (nd 2 (l2 (f (t2 t) T (t2 x))) (t1 (f t T (t1 x)))) 0 else nd 0 (nd 2 (l1 (f (t1 t) T (t1 x))) (t1 (f t T (t2 x)))) 0) else
  nd 0 (nd 3 (t1 (f t T (t1 x))) (t1 (f t T (t2 x)))) 0
open Classical in
noncomputable def mA (t T x : 𝔐.N) : 𝔐.N :=
  if lb T = sc 2 then mP F t T x else if lb T = sc 3 then mW f F t T x else
  if lb T = sc 4 then (if lb t = sc 0 then mT0 f F t T x else if lb t = sc 2 then mT2 f F t T x else mT3 f t T x) else mL f t T x
open Classical in
noncomputable def mB (t X x : 𝔐.N) : 𝔐.N :=
  if lb t = sc 0 then (if lb x = sc 0 then f (t1 t) (hd X) (t1 x) else nd 1 x 0) else (if lb x = sc 0 then x else nd 1 (F (t1 t) (tl X) (t1 x)) 0)
end
theorem fst0 : fst (0 : 𝔐.N) = 0 := le_antisymm (fst_le _) _root_.zero_le
theorem snd0 : snd (0 : 𝔐.N) = 0 := le_antisymm (snd_le _) _root_.zero_le
section
attribute [local irreducible] sc
/-- The earlier values, from a table s. -/
noncomputable def g1 (s t T x : 𝔐.N) : 𝔐.N := fst (ent s (pair t (pair T x)))
noncomputable def g2 (s t T x : 𝔐.N) : 𝔐.N := snd (ent s (pair t (pair T x)))
theorem fn_g1 : Fn fun v : Fin 4 → 𝔐.N => g1 (v 0) (v 1) (v 2) (v 3) := by unfold g1; tdd
theorem fn_g2 : Fn fun v : Fin 4 → 𝔐.N => g2 (v 0) (v 1) (v 2) (v 3) := by unfold g2; tdd
open Classical in
theorem fn_map_step : Fn fun v : Fin 3 → 𝔐.N => if v 0 = 0 then (0 : 𝔐.N) else pair (mA (g1 (v 2)) (g2 (v 2)) (v 0) (fst (v 1)) (snd (v 1))) (mB (g1 (v 2)) (g2 (v 2)) (v 0) (fst (v 1)) (snd (v 1))) := by
  have vt : Fn fun v : Fin 3 → 𝔐.N => v 0 := .var 0
  have vT : Fn fun v : Fin 3 → 𝔐.N => fst (v 1) := by tdd
  have vx : Fn fun v : Fin 3 → 𝔐.N => snd (v 1) := by tdd
  have N (i : ℕ) {a b : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) (k : Fn b) : Fn fun x => nd i (a x) (b x) := (fn_nd i).app2 h k
  have c (a : 𝔐.N) : Fn fun _ : Fin 3 → 𝔐.N => a := .const a
  have G1 {a b d : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) (k : Fn b) (l : Fn d) : Fn fun x => g1 (x 2) (a x) (b x) (d x) := by unfold g1; tdd [h, k, l]
  have G2 {a b d : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) (k : Fn b) (l : Fn d) : Fn fun x => g2 (x 2) (a x) (b x) (d x) := by unfold g2; tdd [h, k, l]
  have L (i : ℕ) {a : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) : Sig0 𝔐 fun x => lb (a x) = sc i := by generalize (sc i : 𝔐.N) = c; tdd [h]
  have E {a b : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) (k : Fn b) : Sig0 𝔐 fun x => Le (a x) (b x) := sig_le.ap2 h k
  have Z {a : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) : Sig0 𝔐 fun x => a x = 0 := by tdd [h]
  have xx : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => lb (snd (v 1)) = lb (v 0) := by tdd
  have CW {a b : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) (k : Fn b) : Fn fun x => cw (a x) (b x) := by
    unfold cw; exact N 0 (N 0 (N 0 (N 2 h k.t1.t1.t1) (c _)) k.t1.t2) (c _)
  have C0 {a b : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) (k : Fn b) : Fn fun x => cf0 (a x) (b x) := by unfold cf0; exact N 0 (N 2 h k.t1) (c _)
  have C1 {a b : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) (k : Fn b) : Fn fun x => cf1 (a x) (b x) := by
    unfold cf1; exact N 1 (N 0 (N 0 (N 0 (N 2 h k.t1.t1.t1.t1) (c _)) k.t1.t1.t2) (c _)) (c _)
  have L1 {a : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) : Fn fun x => l1 (a x) := by unfold l1; exact N 0 (N 0 h (c _)) (c _)
  have L2 {a : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) : Fn fun x => l2 (a x) := by unfold l2; exact N 1 (N 0 (N 0 h (c _)) (c _)) (c _)
  have L3 {a : (Fin 3 → 𝔐.N) → 𝔐.N} (h : Fn a) : Fn fun x => l3 (a x) := by unfold l3; exact N 1 (N 1 (N 0 (N 0 h (c _)) (c _)) (c _)) (c _)
  have r2 := G1 vt vT vx.t2
  have r1 := G1 vt vT vx.t1
  have e1 := E vt.t1 vx.t1
  have b3 := N 0 (N 3 r1.t1 r2.t1) (c 0)
  unfold mA mB mP mW mT0 mT2 mT3 mL
  refine .ite (Z vt) (c _) (.pair (.ite (L 2 vT) (.ite e1 (N 1 (N 0 (N 0 vx.t1 (G2 vt.t2 vT.t2 vx.t2)) (c _)) (c _)) (N 0 (N 0 (G2 vt.t1 vT.t1 vx.t1) vx.t2) (c _)))
    (.ite (L 3 vT) (.ite (Z vx) (c _) (.ite e1 (N 1 (N 0 (N 0 (c _) (N 0 (N 0 vx.t1 (G1 vt.t2 vT vx.t2)) (c _))) (c _)) (c _)) (.ite (L 0 r2) (C0 (G2 vt.t1 vT.t1 vx.t1) r2) (C1 (G2 vt.t1 vT.t1 vx.t1) r2))))
    (.ite (L 4 vT) (.ite (L 0 vt) (.ite (L 2 vx) (N 0 (N 2 vx.t1 r2.t1) (c _)) (.ite (L 3 vx) b3 (N 0 (N 0 (G2 vt.t1 vT.t2 vx.t1) (c _)) (c _))))
      (.ite (L 2 vt) (.ite (L 2 vx) (.ite (E vt.t2 vx.t2) (N 0 (N 2 (G2 vt.t1 vT.t1 vx.t1) r2.t1) (c _)) (N 0 (N 0 (N 0 (N 0 vx.t1 (G1 vt.t2 vT vx.t2)) (c _)) (c _)) (c _))) (.ite (L 3 vx) b3 (N 0 (N 0 (N 1 vx.t1 (c _)) (c _)) (c _))))
      (.ite (L 2 vx) (CW (L1 vx.t1) r2) (.ite (L 3 vx) (.ite e1 (CW (L3 (G1 vt.t2 vT vx.t2)) r1) (CW (L2 (G1 vt.t1 vT vx.t1)) r2)) (N 0 (N 0 (c _) vx.t1) (c _))))))
      (.ite (Z vx) (c _) (.ite xx (.ite e1 (N 0 (N 2 (L2 (G1 vt.t2 vT vx.t2)) r1.t1) (c _)) (N 0 (N 2 (L1 (G1 vt.t1 vT vx.t1)) r2.t1) (c _))) b3)))))
    (.ite (L 0 vt) (.ite (L 0 vx) (G1 vt.t1 ?_ vx.t1) (N 1 vx (c _))) (.ite (L 0 vx) vx (N 1 (G2 vt.t1 ?_ vx.t1) (c _)))))
  · tdd
  · tdd
end
theorem pair_lt2 {x' : 𝔐.N} (h : T' ≤ T) (k : x' < x) : pair T' x' < pair T x :=
  lt_of_le_of_ne (pair_mono h k.le) fun e => k.ne (pair_inj e).2
theorem map_ex : ∃ f F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => f (v 0) (v 1) (v 2)) ∧ Fn (fun v : Fin 3 → 𝔐.N => F (v 0) (v 1) (v 2)) ∧
    ∀ t T x, t ≠ 0 → f t T x = mA f F t T x ∧ F t T x = mB f F t T x := by
  classical
  obtain ⟨G, hG, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun t p s => if t = 0 then (0 : 𝔐.N) else pair (mA (g1 s) (g2 s) t (fst p) (snd p)) (mB (g1 s) (g2 s) t (fst p) (snd p))) fn_map_step
  refine ⟨fun t T x => fst (G t (pair T x)), fun t T x => snd (G t (pair T x)), by rdd [hG.app2], by rdd [hG.app2], fun t T x t0 => ?_⟩
  obtain ⟨s, h, val⟩ := e t (pair T x)
  rw [if_neg t0, fst_pair, snd_pair] at h
  have a {t' S y : 𝔐.N} (l : t' < t) (m : S ≤ T) (n : y ≤ x) := val t' (pair S y) (add_lt_add_of_lt_of_le l (pair_mono m n))
  have b {y : 𝔐.N} (l : y < x) := val t (pair T y) (add_lt_add_of_le_of_lt (le_refl t) (pair_lt2 (le_refl T) l))
  have l1' := t1_lt t0; have l2' := t2_lt t0
  have x1 := t1_le x; have x2 := t2_le x
  have T1 := t1_le T; have T2 := t2_le T
  by_cases x0 : x = 0
  · have n2 : ¬ lb x = sc 2 := by rw [x0]; simp [sc_inj]
    have n3 : ¬ lb x = sc 3 := by rw [x0]; simp [sc_inj]
    simp only [h, fst_pair, snd_pair, mA, mB, mP, mW, mT0, mT2, mT3, mL, if_pos x0, if_neg n2, if_neg n3, g1, g2, a l1' T1 x1, a l1' T2 x1, a l2' T2 x2, a l1' (hd_le T) x1, a l1' (tl_le T) x1, and_self]
  · simp only [h, fst_pair, snd_pair, mA, mB, mP, mW, mT0, mT2, mT3, mL, g1, g2, a l1' T1 x1, a l1' T2 x1, a l2' T2 x2, a l1' (hd_le T) x1, a l1' (tl_le T) x1, a l1' (le_refl T) x1, a l2' (le_refl T) x2, b (t1_lt x0), b (t2_lt x0), and_self]
/-- **The code of x in b/t.** -/
noncomputable def fp (t b x : 𝔐.N) : 𝔐.N := map_ex.choose t b x
/-- **The code of x in X/t.** -/
noncomputable def Ft (t X x : 𝔐.N) : 𝔐.N := map_ex.choose_spec.choose t X x
theorem fn_fp : Fn fun v : Fin 3 → 𝔐.N => fp (v 0) (v 1) (v 2) := map_ex.choose_spec.choose_spec.1
theorem fn_Ft : Fn fun v : Fin 3 → 𝔐.N => Ft (v 0) (v 1) (v 2) := map_ex.choose_spec.choose_spec.2.1
theorem fp_eq (t0 : t ≠ 0) (T x : 𝔐.N) : fp t T x = mA fp Ft t T x := (map_ex.choose_spec.choose_spec.2.2 t T x t0).1
theorem Ft_eq (t0 : t ≠ 0) (T x : 𝔐.N) : Ft t T x = mB fp Ft t T x := (map_ex.choose_spec.choose_spec.2.2 t T x t0).2

/-! ### The clauses -/

section
variable {i j : ℕ}
@[simp] theorem Ft_00 (u w b X x y : 𝔐.N) : Ft (nd 0 u w) (cons b X) (nd 0 x y) = fp u b x := by rw [Ft_eq (nd_ne _ _ _), mB]; simp
@[simp] theorem Ft_01 (u w b X x y : 𝔐.N) : Ft (nd 0 u w) (cons b X) (nd 1 x y) = nd 1 (nd 1 x y) 0 := by rw [Ft_eq (nd_ne _ _ _), mB]; simp [sc_inj]
@[simp] theorem Ft_10 (u w b X x y : 𝔐.N) : Ft (nd 1 u w) (cons b X) (nd 0 x y) = nd 0 x y := by rw [Ft_eq (nd_ne _ _ _), mB]; simp [sc_inj]
@[simp] theorem Ft_11 (u w b X x y : 𝔐.N) : Ft (nd 1 u w) (cons b X) (nd 1 x y) = nd 1 (Ft u X x) 0 := by rw [Ft_eq (nd_ne _ _ _), mB]; simp [sc_inj]
open Classical in
theorem fp_P (u w X Y x y : 𝔐.N) : fp (nd 0 u w) (pP X Y) (nd 0 x y) = if Le u x then nd 1 (nd 0 (nd 0 x (Ft w Y y)) 0) 0 else nd 0 (nd 0 (Ft u X x) y) 0 := by
  rw [fp_eq (nd_ne _ _ _), mA, mP]; simp [pP]
theorem fp_W0 (u w X : 𝔐.N) : fp (nd 2 u w) (pW X) 0 = nd 0 0 0 := by rw [fp_eq (nd_ne _ _ _), mA, mW]; simp [pW, sc_inj]
theorem fp_Wl (h : Le u b) (w X y : 𝔐.N) : fp (nd 2 u w) (pW X) (nd 2 b y) = nd 1 (nd 0 (nd 0 o0 (nd 0 (nd 0 b (fp w (pW X) y)) 0)) 0) 0 := by
  rw [fp_eq (nd_ne _ _ _), mA, mW]; simp [pW, sc_inj, h]
theorem fp_Wa (h : ¬ Le u b) (w X y : 𝔐.N) (k : fp (nd 2 u w) (pW X) y = nd 0 a 0) : fp (nd 2 u w) (pW X) (nd 2 b y) = nd 0 (nd 2 (Ft u X b) a) 0 := by
  rw [fp_eq (nd_ne _ _ _), mA, mW]; simp only [t2_nd, k]; simp [pW, sc_inj, h, cf0]
theorem fp_Wb (h : ¬ Le u b) (w X y : 𝔐.N) (k : fp (nd 2 u w) (pW X) y = nd 1 (nd 0 (nd 0 (nd 0 a 0) e) 0) 0) :
    fp (nd 2 u w) (pW X) (nd 2 b y) = nd 1 (nd 0 (nd 0 (nd 0 (nd 2 (Ft u X b) a) 0) e) 0) 0 := by
  rw [fp_eq (nd_ne _ _ _), mA, mW]; simp only [t2_nd, k]; simp [pW, sc_inj, h, cf1]
theorem fp_T00 (u w A C x y : 𝔐.N) : fp (nd 0 u w) (pT A C) (nd 0 x y) = nd 0 (nd 0 (Ft u C x) 0) 0 := by rw [fp_eq (nd_ne _ _ _), mA, mT0]; simp [pT, sc_inj]
theorem fp_T02 (u w A C x y : 𝔐.N) : fp (nd 0 u w) (pT A C) (nd 2 x y) = nd 0 (nd 2 x (t1 (fp (nd 0 u w) (pT A C) y))) 0 := by rw [fp_eq (nd_ne _ _ _), mA, mT0]; simp [pT, sc_inj]
theorem fp_T03 (u w A C x y : 𝔐.N) : fp (nd 0 u w) (pT A C) (nd 3 x y) = nd 0 (nd 3 (t1 (fp (nd 0 u w) (pT A C) x)) (t1 (fp (nd 0 u w) (pT A C) y))) 0 := by
  rw [fp_eq (nd_ne _ _ _), mA, mT0]; simp [pT, sc_inj]
theorem fp_T20 (u w A C x y : 𝔐.N) : fp (nd 2 u w) (pT A C) (nd 0 x y) = nd 0 (nd 0 (nd 1 x 0) 0) 0 := by rw [fp_eq (nd_ne _ _ _), mA, mT2]; simp [pT, sc_inj]
open Classical in
theorem fp_T22 (u w A C x y : 𝔐.N) : fp (nd 2 u w) (pT A C) (nd 2 x y) = if Le w y then nd 0 (nd 2 (Ft u A x) (t1 (fp (nd 2 u w) (pT A C) y))) 0 else nd 0 (nd 0 (nd 0 (nd 0 x (fp w (pT A C) y)) 0) 0) 0 := by
  rw [fp_eq (nd_ne _ _ _), mA, mT2]; simp [pT, sc_inj]
theorem fp_T23 (u w A C x y : 𝔐.N) : fp (nd 2 u w) (pT A C) (nd 3 x y) = nd 0 (nd 3 (t1 (fp (nd 2 u w) (pT A C) x)) (t1 (fp (nd 2 u w) (pT A C) y))) 0 := by
  rw [fp_eq (nd_ne _ _ _), mA, mT2]; simp [pT, sc_inj]
theorem fp_T30 (u w A C x y : 𝔐.N) : fp (nd 3 u w) (pT A C) (nd 0 x y) = nd 0 (nd 0 o0 x) 0 := by rw [fp_eq (nd_ne _ _ _), mA, mT3]; simp [pT, sc_inj]
theorem fp_T32 (u w A C x y : 𝔐.N) : fp (nd 3 u w) (pT A C) (nd 2 x y) = cw (l1 x) (fp (nd 3 u w) (pT A C) y) := by rw [fp_eq (nd_ne _ _ _), mA, mT3]; simp [pT, sc_inj]
open Classical in
theorem fp_T33 (u w A C x y : 𝔐.N) : fp (nd 3 u w) (pT A C) (nd 3 x y) = if Le u x then cw (l3 (fp w (pT A C) y)) (fp (nd 3 u w) (pT A C) x) else cw (l2 (fp u (pT A C) x)) (fp (nd 3 u w) (pT A C) y) := by
  rw [fp_eq (nd_ne _ _ _), mA, mT3]; simp [pT, sc_inj]
theorem fp_L0 (u w : 𝔐.N) : fp (nd i u w) pL 0 = nd 0 (nd 0 o0 0) 0 := by rw [fp_eq (nd_ne _ _ _), mA, mL]; simp [pL, sc_inj]
theorem fp_Ln (h : j ≠ i) (u w x y : 𝔐.N) : fp (nd i u w) pL (nd j x y) = nd 0 (nd 3 (t1 (fp (nd i u w) pL x)) (t1 (fp (nd i u w) pL y))) 0 := by
  rw [fp_eq (nd_ne _ _ _), mA, mL]; simp [pL, sc_inj, h]
open Classical in
theorem fp_Le (u w x y : 𝔐.N) : fp (nd i u w) pL (nd i x y) = if Le u x then nd 0 (nd 2 (l2 (fp w pL y)) (t1 (fp (nd i u w) pL x))) 0 else nd 0 (nd 2 (l1 (fp u pL x)) (t1 (fp (nd i u w) pL y))) 0 := by
  rw [fp_eq (nd_ne _ _ _), mA, mL]; simp [pL, sc_inj]
@[simp] theorem cw_eq (l v c : 𝔐.N) : cw l (nd 0 (nd 0 (nd 0 v 0) c) 0) = nd 0 (nd 0 (nd 0 (nd 2 l v) 0) c) 0 := by simp [cw]
end

/-! ### Nothing is lost -/

/-- The empty word, and the label c, are below each element. -/
theorem zero_W (h : Ip x (pW X)) : Le 0 x := by
  refine strong1 (R := fun x => Ip x (pW X) → Le 0 x) (by rdd [sig_ip.ap2, sig_le.ap2]) (fun x ih h => ?_) x h
  rcases ip_W.mp h with rfl | ⟨u, w, rfl, -, b⟩
  · simp
  · rw [le_z2]; exact ih _ (lt_nd2 _ _ _) b
theorem zero_L (h : Ip x pL) : Le 0 x := by
  refine strong1 (R := fun x => Ip x pL → Le 0 x) (by rdd [sig_ip.ap2, sig_le.ap2]) (fun x ih h => ?_) x h
  rcases ip_L.mp h with rfl | ⟨u, w, rfl, -, b⟩ | ⟨u, w, rfl, -, b⟩
  · simp
  · rw [le_z3]; exact .inr (ih _ (lt_nd2 _ _ _) b)
  · rw [le_z4]; exact .inr (ih _ (lt_nd2 _ _ _) b)
theorem il_one (h : Il x (cons b (cons 0 0))) : ∃ a, x = nd 0 a 0 ∧ Ip a b := by
  obtain ⟨b', Y, e, ⟨u, rfl, a⟩ | ⟨u, rfl, a⟩⟩ := il_cases h
  · rw [(cons_inj.mp e).1]; exact ⟨u, rfl, a⟩
  · rw [← (cons_inj.mp e).2] at a
    obtain ⟨b2, Y2, e2, ⟨u, rfl, a2⟩ | ⟨u, rfl, a2⟩⟩ := il_cases a
    · rw [← (cons_inj.mp e2).1] at a2; exact absurd a2 not_ip
    · rw [← (cons_inj.mp e2).2] at a2; exact absurd a2 not_il
theorem il_two (h : Il x (cons b (cons c 0))) : (∃ a, x = nd 0 a 0 ∧ Ip a b) ∨ ∃ a, x = nd 1 (nd 0 a 0) 0 ∧ Ip a c := by
  obtain ⟨b', Y, e, ⟨u, rfl, a⟩ | ⟨u, rfl, a⟩⟩ := il_cases h
  · rw [(cons_inj.mp e).1]; exact .inl ⟨u, rfl, a⟩
  · rw [← (cons_inj.mp e).2] at a
    obtain ⟨b2, Y2, e2, ⟨u, rfl, a2⟩ | ⟨u, rfl, a2⟩⟩ := il_cases a
    · rw [(cons_inj.mp e2).1]; exact .inr ⟨u, rfl, a2⟩
    · rw [← (cons_inj.mp e2).2] at a2; exact absurd a2 not_il
theorem il_o0 : Il (o0 : 𝔐.N) (cons (pW X) Y) := il_0.mpr (ip_W.mpr (.inl rfl))
theorem il_oL : Il (o0 : 𝔐.N) oL := il_0.mpr (ip_U.mpr rfl)
theorem ip_bx (h : Il x X) : Ip (nd 0 x o0) (bx X) := ip_P.mpr ⟨_, _, rfl, h, il_oL⟩
theorem ip_T0 (h : Il u C) : Ip (nd 0 u 0) (pT A C) := ip_T.mpr (.inl ⟨u, rfl, h⟩)
theorem ip_T2 (h : Il u A) (k : Ip w (pT A C)) : Ip (nd 2 u w) (pT A C) := ip_T.mpr (.inr (.inl ⟨u, w, rfl, h, k⟩))
theorem ip_T3 (h : Ip u (pT A C)) (k : Ip w (pT A C)) : Ip (nd 3 u w) (pT A C) := ip_T.mpr (.inr (.inr ⟨u, w, rfl, h, k⟩))
theorem ip_W2 (h : Il u X) (k : Ip w (pW X)) : Ip (nd 2 u w) (pW X) := ip_W.mpr (.inr ⟨u, w, rfl, h, k⟩)
/-- A word with a constant. -/
theorem il_wc (h : Il x (qq (nd 3 u w) (pT A C))) : ∃ v c, x = nd 0 (nd 0 (nd 0 v 0) c) 0 ∧ Ip v (pW (lt3 u w A C)) ∧ Il c C := by
  rw [qq, q1_T3, q2_T] at h
  obtain ⟨a, rfl, k⟩ := il_one h
  obtain ⟨p, c, rfl, k1, k2⟩ := ip_P.mp k
  obtain ⟨b', Y, e, ⟨v, rfl, a⟩ | ⟨v, rfl, a⟩⟩ := il_cases k1
  · rw [← (cons_inj.mp e).1] at a; exact ⟨v, c, rfl, a, k2⟩
  · rw [← (cons_inj.mp e).2] at a; exact absurd a not_il
/-- The two forms of a code in the quotient of a set of words. -/
theorem il_ww (h : Il x (qq (nd 2 u w) (pW X))) : (∃ a, x = nd 0 a 0 ∧ Ip a (pW (Qt u X))) ∨ ∃ a e, x = nd 1 (nd 0 (nd 0 (nd 0 a 0) e) 0) 0 ∧ Ip a (pW (Qt u X)) ∧ Il e (cons (pP X (qq w (pW X))) 0) := by
  rw [qq, q1_W, q2_W] at h
  refine (il_two h).imp id fun ⟨a, e, k⟩ => ?_
  obtain ⟨p, c, rfl, k1, k2⟩ := ip_P.mp k
  obtain ⟨b', Y, e', ⟨v, rfl, a⟩ | ⟨v, rfl, a⟩⟩ := il_cases k1
  · rw [← (cons_inj.mp e').1] at a; exact ⟨v, c, e, a, k2⟩
  · rw [← (cons_inj.mp e').2] at a; exact absurd a not_il

/-- **The code of x is in the quotient.** -/
theorem map_all (t x T : 𝔐.N) : (Ip t T → Ip x T → ¬ Le t x → Il (fp t T x) (qq t T)) ∧ (Il t T → Il x T → ¬ Le t x → Il (Ft t T x) (Qt t T)) := by
  have hR : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => (Ip (v 0) (v 2) → Ip (v 1) (v 2) → ¬ Le (v 0) (v 1) → Il (fp (v 0) (v 2) (v 1)) (qq (v 0) (v 2))) ∧ (Il (v 0) (v 2) → Il (v 1) (v 2) → ¬ Le (v 0) (v 1) → Il (Ft (v 0) (v 2) (v 1)) (Qt (v 0) (v 2))) := by
    unfold qq; tdd [sig_ip.ap2, sig_il.ap2, sig_le.ap2, fn_fp.app3, fn_Ft.app3, fn_q1.app2, fn_q2.app2, fn_Qt.app2]
  refine strong3 (R := fun t x T => (Ip t T → Ip x T → ¬ Le t x → Il (fp t T x) (qq t T)) ∧ (Il t T → Il x T → ¬ Le t x → Il (Ft t T x) (Qt t T))) hR (fun t iht x T => ?_) t x T
  refine strong2 (R := fun x T => (Ip t T → Ip x T → ¬ Le t x → Il (fp t T x) (qq t T)) ∧ (Il t T → Il x T → ¬ Le t x → Il (Ft t T x) (Qt t T)))
    (by unfold qq; tdd [sig_ip.ap2, sig_il.ap2, sig_le.ap2, fn_fp.app3, fn_Ft.app3, fn_q1.app2, fn_q2.app2, fn_Qt.app2]) (fun x ihx T => ⟨fun ht hx n => ?_, fun ht hx n => ?_⟩) x T
  · rcases ip_form ht with ⟨rfl, rfl⟩ | ⟨X, Y, rfl⟩ | ⟨X, rfl⟩ | ⟨A, C, rfl⟩ | rfl
    · rw [ip_U.mp hx] at n; exact absurd (le_nil.mpr rfl) n
    · obtain ⟨u, w, rfl, a1, a2⟩ := ip_P.mp ht
      obtain ⟨x, y, rfl, b1, b2⟩ := ip_P.mp hx
      rw [le_00] at n
      rw [fp_P, qq, q1_P, q2_P]
      split_ifs with c
      · exact il_1.mpr (il_0.mpr (ip_P.mpr ⟨_, _, rfl, b1, (iht w (lt_nd2 _ _ _) y Y).2 a2 b2 fun h => n ⟨rfl, c, h⟩⟩))
      · exact il_0.mpr (ip_P.mpr ⟨_, _, rfl, (iht u (lt_nd1 _ _ _) x X).2 a1 b1 c, b2⟩)
    · rcases ip_W.mp ht with rfl | ⟨u, w, rfl, a1, a2⟩
      · exact absurd (zero_W hx) n
      rcases ip_W.mp hx with rfl | ⟨b, y, rfl, b1, b2⟩
      · rw [fp_W0, qq, q1_W]; exact il_0.mpr (ip_W.mpr (.inl rfl))
      rw [le_n2] at n
      by_cases c : Le u b
      · rw [fp_Wl c, qq, q1_W, q2_W]
        exact il_1.mpr (il_0.mpr (ip_P.mpr ⟨_, _, rfl, il_o0, il_0.mpr (ip_P.mpr ⟨_, _, rfl, b1, (iht w (lt_nd2 _ _ _) y (pW X)).1 a2 b2 fun h => n (.inr ⟨rfl, c, h⟩)⟩)⟩))
      · have i := (iht u (lt_nd1 _ _ _) b X).2 a1 b1 c
        rcases il_ww ((ihx y (lt_nd2 _ _ _) (pW X)).1 ht b2 fun h => n (.inl h)) with ⟨a, e, k⟩ | ⟨a, e, h, k, k'⟩
        · rw [fp_Wa c w X y e, qq, q1_W]; exact il_0.mpr (ip_W2 i k)
        · rw [fp_Wb c w X y h, qq, q1_W, q2_W]; exact il_1.mpr (il_0.mpr (ip_P.mpr ⟨_, _, rfl, il_0.mpr (ip_W2 i k), k'⟩))
    · rcases ip_T.mp ht with ⟨u, rfl, a1⟩ | ⟨u, w, rfl, a1, a2⟩ | ⟨u, w, rfl, a1, a2⟩
      · have J {y : 𝔐.N} (l : y < x) (h : Ip y (pT A C)) (m : ¬ Le (nd 0 u 0) y) : Ip (t1 (fp (nd 0 u 0) (pT A C) y)) (pT A (Qt u C)) := by
          have := (ihx y l (pT A C)).1 ht h m
          rw [qq, q1_T0, q2_T] at this
          obtain ⟨a, e, k⟩ := il_one this
          rw [e, t1_nd]; exact k
        rw [qq, q1_T0, q2_T]
        rcases ip_T.mp hx with ⟨c, rfl, b1⟩ | ⟨b, y, rfl, b1, b2⟩ | ⟨y, z, rfl, b1, b2⟩
        · rw [le_00] at n
          rw [fp_T00]; exact il_0.mpr (ip_T0 ((iht u (lt_nd1 _ _ _) c C).2 a1 b1 fun h => n ⟨rfl, h, le_nil.mpr rfl⟩))
        · rw [le_n2] at n
          rw [fp_T02]; exact il_0.mpr (ip_T2 b1 (J (lt_nd2 _ _ _) b2 fun h => n (.inl h)))
        · rw [le_n3] at n
          rw [fp_T03]; exact il_0.mpr (ip_T3 (J (lt_nd1 _ _ _) b1 fun h => n (.inl h)) (J (lt_nd2 _ _ _) b2 fun h => n (.inr (.inl h))))
      · have J {y : 𝔐.N} (l : y < x) (h : Ip y (pT A C)) (m : ¬ Le (nd 2 u w) y) : Ip (t1 (fp (nd 2 u w) (pT A C) y)) (pT (Qt u A) (cons (pP A (qq w (pT A C))) C)) := by
          have := (ihx y l (pT A C)).1 ht h m
          rw [qq, q1_T2, q2_T] at this
          obtain ⟨a, e, k⟩ := il_one this
          rw [e, t1_nd]; exact k
        rw [qq, q1_T2, q2_T]
        rcases ip_T.mp hx with ⟨c, rfl, b1⟩ | ⟨b, y, rfl, b1, b2⟩ | ⟨y, z, rfl, b1, b2⟩
        · rw [fp_T20]; exact il_0.mpr (ip_T0 (il_1.mpr b1))
        · rw [le_n2] at n
          rw [fp_T22]; split_ifs with c
          · exact il_0.mpr (ip_T2 ((iht u (lt_nd1 _ _ _) b A).2 a1 b1 fun h => n (.inr ⟨rfl, h, c⟩)) (J (lt_nd2 _ _ _) b2 fun h => n (.inl h)))
          · exact il_0.mpr (ip_T0 (il_0.mpr (ip_P.mpr ⟨_, _, rfl, b1, (iht w (lt_nd2 _ _ _) y (pT A C)).1 a2 b2 c⟩)))
        · rw [le_n3] at n
          rw [fp_T23]; exact il_0.mpr (ip_T3 (J (lt_nd1 _ _ _) b1 fun h => n (.inl h)) (J (lt_nd2 _ _ _) b2 fun h => n (.inr (.inl h))))
      · have K {l y : 𝔐.N} (k : y < x) (h : Ip y (pT A C)) (m : ¬ Le (nd 3 u w) y) (hl : Il l (lt3 u w A C)) : Il (cw l (fp (nd 3 u w) (pT A C) y)) (qq (nd 3 u w) (pT A C)) := by
          obtain ⟨v, c, e, e1, e2⟩ := il_wc ((ihx y k (pT A C)).1 ht h m)
          rw [e, cw_eq, qq, q1_T3]; exact il_0.mpr (ip_P.mpr ⟨_, _, rfl, il_0.mpr (ip_W2 hl e1), e2⟩)
        rcases ip_T.mp hx with ⟨c, rfl, b1⟩ | ⟨b, y, rfl, b1, b2⟩ | ⟨y, z, rfl, b1, b2⟩
        · rw [fp_T30, qq, q1_T3]; exact il_0.mpr (ip_P.mpr ⟨_, _, rfl, il_o0, b1⟩)
        · rw [le_n2] at n
          rw [fp_T32]; exact K (lt_nd2 _ _ _) b2 (fun h => n (.inl h)) (il_0.mpr (ip_bx b1))
        · rw [le_n3] at n
          rw [fp_T33]; split_ifs with c
          · exact K (lt_nd1 _ _ _) b1 (fun h => n (.inl h)) (il_1.mpr (il_1.mpr (il_0.mpr (ip_bx ((iht w (lt_nd2 _ _ _) z (pT A C)).1 a2 b2 fun h => n (.inr (.inr ⟨rfl, c, h⟩)))))))
          · exact K (lt_nd2 _ _ _) b2 (fun h => n (.inr (.inl h))) (il_1.mpr (il_0.mpr (ip_bx ((iht u (lt_nd1 _ _ _) y (pT A C)).1 a1 b1 c))))
    · have key {i : ℕ} (hi : i = 3 ∨ i = 4) {u w : 𝔐.N} (et : t = nd i u w) (a1 : Ip u pL) (a2 : Ip w pL) : Il (fp t pL x) (qq t pL) := by
        subst et
        have J {y : 𝔐.N} (l : y < x) (h : Ip y pL) (m : ¬ Le (nd i u w) y) : Ip (t1 (fp (nd i u w) pL y)) (pT (cons (bx (qq u pL)) (cons (bx (qq w pL)) 0)) oL) := by
          have := (ihx y l pL).1 ht h m
          rw [qq, q1_L, q2_L] at this
          obtain ⟨a, e, k⟩ := il_one this
          rw [e, t1_nd]; exact k
        rw [qq, q1_L, q2_L]
        have N {j : ℕ} {y z : 𝔐.N} (hj : j = 3 ∨ j = 4) (ex : x = nd j y z) (b1 : Ip y pL) (b2 : Ip z pL) : Il (fp (nd i u w) pL x) (cons (pT (cons (bx (qq u pL)) (cons (bx (qq w pL)) 0)) oL) (cons 0 0)) := by
          subst ex
          have n1 : ¬ Le (nd i u w) y := fun h => n (by rcases hj with rfl | rfl <;> simp [h])
          have n2 : ¬ Le (nd i u w) z := fun h => n (by rcases hj with rfl | rfl <;> simp [h])
          by_cases ij : j = i
          · subst ij
            have n3 : ¬ (Le u y ∧ Le w z) := fun h => n (by rcases hj with rfl | rfl <;> simp [h])
            rw [fp_Le]; split_ifs with c
            · exact il_0.mpr (ip_T2 (il_1.mpr (il_0.mpr (ip_bx ((iht w (lt_nd2 _ _ _) z pL).1 a2 b2 fun h => n3 ⟨c, h⟩)))) (J (lt_nd1 _ _ _) b1 n1))
            · exact il_0.mpr (ip_T2 (il_0.mpr (ip_bx ((iht u (lt_nd1 _ _ _) y pL).1 a1 b1 c))) (J (lt_nd2 _ _ _) b2 n2))
          · rw [fp_Ln ij]; exact il_0.mpr (ip_T3 (J (lt_nd1 _ _ _) b1 n1) (J (lt_nd2 _ _ _) b2 n2))
        rcases ip_L.mp hx with x0 | ⟨y, z, e, b1, b2⟩ | ⟨y, z, e, b1, b2⟩
        · rw [x0, fp_L0]; exact il_0.mpr (ip_T0 il_oL)
        · exact N (.inl rfl) e b1 b2
        · exact N (.inr rfl) e b1 b2
      rcases ip_L.mp ht with t0 | ⟨u, w, e, a, b⟩ | ⟨u, w, e, a, b⟩
      · rw [t0] at n; exact absurd (zero_L hx) n
      · exact key (.inl rfl) e a b
      · exact key (.inr rfl) e a b
  · obtain ⟨b, Y, rfl, ⟨u, rfl, a⟩ | ⟨u, rfl, a⟩⟩ := il_cases ht
    · obtain ⟨b', Y', e, ⟨y, rfl, a'⟩ | ⟨y, rfl, a'⟩⟩ := il_cases hx <;> obtain ⟨rfl, rfl⟩ := cons_inj.mp e
      · rw [le_00] at n
        have i := (iht u (lt_nd1 _ _ _) y b).1 a a' fun h => n ⟨rfl, h, le_nil.mpr rfl⟩
        rw [Ft_00, Qt_inl]
        rcases il_two i with ⟨a, e, k⟩ | ⟨a, e, k⟩ <;> rw [e]
        · exact il_0.mpr k
        · exact il_1.mpr (il_0.mpr k)
      · rw [Ft_01, Qt_inl]; exact il_1.mpr (il_1.mpr a')
    · obtain ⟨b', Y', e, ⟨y, rfl, a'⟩ | ⟨y, rfl, a'⟩⟩ := il_cases hx <;> obtain ⟨rfl, rfl⟩ := cons_inj.mp e
      · rw [Ft_10, Qt_inr]; exact il_0.mpr a'
      · rw [le_11] at n
        rw [Ft_11, Qt_inr]; exact il_1.mpr ((iht u (lt_nd1 _ _ _) y Y).2 a a' fun h => n ⟨rfl, h, le_nil.mpr rfl⟩)
theorem map_in (ht : Il t X) (hx : Il x X) (n : ¬ Le t x) : Il (Ft t X x) (Qt t X) := (map_all t x X).2 ht hx n

end LogicUnity.CrossRepo.WeakBase.Gup.Rk
