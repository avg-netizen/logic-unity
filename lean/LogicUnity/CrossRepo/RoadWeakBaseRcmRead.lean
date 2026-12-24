import LogicUnity.CrossRepo.RoadWeakBaseRcmTree

/-!
# WEAK BASE, covering by the rows, part 2: the tree read from the rows by pointers, in every model of RCA₀

Row i of a tape stands at the place i+4. Three numbers are read from a row: its shape `Sh` (0: the first entry is 0; else 1, 2, 3 for at most four, five, more entries), the place `Nm` that it names, and its first entry `Fe`.
* `It`: a row of shape 1 that names a row of shape 0 and is followed by one. `Kd`: moreover a later row begins with its place. `Pc`: the other items, the pieces.
* The pointers `P1`, `P2`, `Nx`, `K1`, `K2`, `L1`, `L2`: each is the first or the last row with a property.
* **`Rd T q h t`**: t is the tree read from the row q of T at the level h. No stack and no parser is used.
* **`Reg.read`**: if the rows of W stand in T as a region that no other row points into, a tree read in W is read in T.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {i j k m n o p q r s t e f h x y z a b c d T W : 𝔐.N}

/-! ### Rows -/

open Classical in
/-- The row at the place y. -/
noncomputable def pl (T y : 𝔐.N) : 𝔐.N := if y < nu 4 then 0 else nth T (mns y (nu 4))
/-- The second and the third entry of a row. -/
noncomputable def e2 (r : 𝔐.N) : 𝔐.N := hd (tl (hd r))
noncomputable def e3 (r : 𝔐.N) : 𝔐.N := hd (tl (tl (hd r)))
open Classical in
/-- The shape of a row; 4 for no row. -/
noncomputable def shp (r : 𝔐.N) : 𝔐.N := if r = 0 then nu 4 else if fe r = 0 then 0 else if leng (hd r) ≤ nu 4 then 1 else if leng (hd r) = nu 5 then 1 + 1 else 1 + 1 + 1
open Classical in
/-- The place named by the row r, if r stands at the place y. -/
noncomputable def nmd (y r : 𝔐.N) : 𝔐.N := if fe r = 0 then ff r else if e3 r < y then e3 r else e2 r
noncomputable def Sh (T y : 𝔐.N) : 𝔐.N := shp (pl T y)
noncomputable def Nm (T y : 𝔐.N) : 𝔐.N := nmd y (pl T y)
noncomputable def Fe (T y : 𝔐.N) : 𝔐.N := fe (pl T y)
theorem fn_pl : Fn fun v : Fin 2 → 𝔐.N => pl (v 0) (v 1) := by unfold pl; rdd [fn_nth.app2, fn_mns.app2]
theorem fn_shp : Fn fun v : Fin 1 → 𝔐.N => shp (v 0) := by unfold shp fe; tdd [fn_leng.app1]
theorem fn_nmd : Fn fun v : Fin 2 → 𝔐.N => nmd (v 0) (v 1) := by unfold nmd fe ff e3 e2; tdd
theorem fn_Sh : Fn fun v : Fin 2 → 𝔐.N => Sh (v 0) (v 1) := by unfold Sh; rdd [fn_shp.app1, fn_pl.app2]
theorem fn_Nm : Fn fun v : Fin 2 → 𝔐.N => Nm (v 0) (v 1) := by unfold Nm; rdd [fn_nmd.app2, fn_pl.app2]
theorem fn_Fe : Fn fun v : Fin 2 → 𝔐.N => Fe (v 0) (v 1) := by unfold Fe fe; tdd [fn_pl.app2]

/-! ### Items and pointers -/

def It (T x : 𝔐.N) : Prop := Sh T x = 1 ∧ Sh T (Nm T x) = 0 ∧ Sh T (x + 1) = 0
def Kd (T x : 𝔐.N) : Prop := It T x ∧ ∃ y, y < slo T ∧ x < y ∧ Fe T y = x
def Pc (T x : 𝔐.N) : Prop := It T x ∧ ¬ Kd T x
theorem sig_It : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => It (v 0) (v 1) := by unfold It; rdd [fn_Sh.app2, fn_Nm.app2]
theorem sig_Kd : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Kd (v 0) (v 1) := by unfold Kd; rdd [sig_It.ap2, fn_Fe.app2, fn_slo.app1]
theorem sig_Pc : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Pc (v 0) (v 1) := by unfold Pc; rdd [sig_It.ap2, sig_Kd.ap2]

/-- The properties. -/
def cLv (T x y : 𝔐.N) : Prop := Sh T y = 1 + 1 + 1 ∧ Nm T y = x
def cP1 (T x y : 𝔐.N) : Prop := y < x ∧ Pc T y ∧ Nm T y = Nm T x
def cP2 (T x y : 𝔐.N) : Prop := Pc T y ∧ Sh T (Nm T (Nm T y)) = 1 + 1 ∧ Nm T (Nm T (Nm T y)) = x
def cNx (T x y : 𝔐.N) : Prop := x < y ∧ It T y ∧ Nm T y = Nm T x
def cK1 (T x y : 𝔐.N) : Prop := Pc T y ∧ Nm T (Nm T y) = x ∧ Fe T (Nm T y + 1) = x
def cK2 (T x y : 𝔐.N) : Prop := Sh T y = 0 ∧ Nm T y = x ∧ ∃ z, z < y ∧ Sh T z = 0 ∧ Nm T z = x ∧ Fe T (z + 1) = x
def cL1 (T x y : 𝔐.N) : Prop := Sh T y = 0 ∧ Nm T y = x
def cL2 (T x y : 𝔐.N) : Prop := x < y ∧ Sh T y = 0 ∧ Nm T y = Nm T x
/-- The last and the first row with the property C. -/
def Lst (T : 𝔐.N) (C : 𝔐.N → Prop) (q : 𝔐.N) : Prop := C q ∧ ∀ y, y < slo T → C y → y ≤ q
def Fst (T : 𝔐.N) (C : 𝔐.N → Prop) (q : 𝔐.N) : Prop := C q ∧ ∀ y, y < slo T → C y → q ≤ y
/-- **The pointers.** -/
def P1 (T x q : 𝔐.N) : Prop := Lst T (cP1 T x) q
def P2 (T x q : 𝔐.N) : Prop := Lst T (cP2 T x) q
def Nx (T x q : 𝔐.N) : Prop := Fst T (cNx T x) q ∧ Kd T q
def K1 (T x q : 𝔐.N) : Prop := Lst T (cK1 T x) q
def K2 (T x q : 𝔐.N) : Prop := Fst T (cK2 T x) q
def L1 (T x q : 𝔐.N) : Prop := Fst T (cL1 T x) q
def L2 (T x q : 𝔐.N) : Prop := Fst T (cL2 T x) q
/-- The level of x is h: the last row of shape 3 that names x stands at x+h. -/
def Lv (T x h : 𝔐.N) : Prop := x + h < slo T ∧ Lst T (cLv T x) (x + h)
theorem sig_P1 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => P1 (v 0) (v 1) (v 2) := by unfold P1 Lst cP1; rdd [sig_Pc.ap2, fn_Nm.app2, fn_slo.app1]
theorem sig_P2 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => P2 (v 0) (v 1) (v 2) := by unfold P2 Lst cP2; rdd [sig_Pc.ap2, fn_Nm.app2, fn_Sh.app2, fn_slo.app1]
theorem sig_Nx : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Nx (v 0) (v 1) (v 2) := by unfold Nx Fst cNx; rdd [sig_It.ap2, sig_Kd.ap2, fn_Nm.app2, fn_slo.app1]
theorem sig_K1 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => K1 (v 0) (v 1) (v 2) := by unfold K1 Lst cK1; rdd [sig_Pc.ap2, fn_Nm.app2, fn_Fe.app2, fn_slo.app1]
theorem sig_K2 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => K2 (v 0) (v 1) (v 2) := by unfold K2 Fst cK2; rdd [fn_Sh.app2, fn_Nm.app2, fn_Fe.app2, fn_slo.app1]
theorem sig_L1 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => L1 (v 0) (v 1) (v 2) := by unfold L1 Fst cL1; rdd [fn_Sh.app2, fn_Nm.app2, fn_slo.app1]
theorem sig_L2 : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => L2 (v 0) (v 1) (v 2) := by unfold L2 Fst cL2; rdd [fn_Sh.app2, fn_Nm.app2, fn_slo.app1]
theorem sig_Lv : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Lv (v 0) (v 1) (v 2) := by unfold Lv Lst cLv; rdd [fn_Sh.app2, fn_Nm.app2, fn_slo.app1]

/-! ### The tree of a row -/

/-- The branch A of a tree: if the pointer P gives a row p, then A is read there; if there is none, A is the constant d. -/
def Op (T : 𝔐.N) (P R : 𝔐.N → Prop) (d A : 𝔐.N) : Prop := (∃ p, p < slo T ∧ P p ∧ R p) ∨ (∀ p, p < slo T → ¬ P p) ∧ A = d
/-- The clauses. -/
def RdC (T : 𝔐.N) (R : 𝔐.N → 𝔐.N → 𝔐.N → Prop) (q h t : 𝔐.N) : Prop :=
  (t = node (1 + 1 + 1) (atom 0) (atom 0) (t3 t) ∧ Sh T q = 1 ∧ R q (h + nu 6) (t3 t)) ∨
  (t = node (1 + 1) (t1 t) (t2 t) (t3 t) ∧ Pc T q ∧ Lv T q h ∧ Op T (P1 T q) (fun p => R p h (t1 t)) (atom (1 + 1)) (t1 t) ∧ Op T (P2 T q) (fun p => R p h (t2 t)) (atom (1 + 1)) (t2 t) ∧ Op T (Nx T q) (fun p => R p h (t3 t)) (atom 0) (t3 t)) ∨
  (t = node 1 (t1 t) (t2 t) (t3 t) ∧ Kd T q ∧ Lv T q h ∧ Op T (K1 T q) (fun p => R p h (t1 t)) (atom (1 + 1)) (t1 t) ∧ Op T (K2 T q) (fun p => R p h (t2 t)) (atom 0) (t2 t) ∧ Op T (Nx T q) (fun p => R p h (t3 t)) (atom 0) (t3 t)) ∨
  (t = node 0 (t1 t) (t2 t) (atom 0) ∧ Sh T q = 0 ∧ Op T (L1 T q) (fun p => R p h (t1 t)) (atom 0) (t1 t) ∧ Op T (L2 T q) (fun p => R p h (t2 t)) (atom 0) (t2 t))
theorem Op.mono {P P' R R' : 𝔐.N → Prop} (h : ∀ p, p < slo T → (P p ↔ P' p)) (h' : ∀ p, p < slo T → P p → R p → R' p) (k : Op T P R d a) : Op T P' R' d a := by
  rcases k with ⟨p, l, a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨p, l, (h p l).mp a, h' p l a b⟩
  · exact .inr ⟨fun p l c => a p l ((h p l).mpr c), b⟩
theorem RdC.mono {R R' : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (H : ∀ p h' a, p < q + slo T + 1 → h' < h + nu 6 + 1 → a < t → R p h' a → R' p h' a) (k : RdC T R q h t) : RdC T R' q h t := by
  have l6 : h + nu 6 < h + nu 6 + 1 := lt_succ_self _
  have l0 : h < h + nu 6 + 1 := le_self_add.trans_lt l6
  have lq {p : 𝔐.N} (l : p < slo T) : p < q + slo T + 1 := l.trans_le (le_add_self.trans le_self_add)
  have L {P : 𝔐.N → Prop} {d a : 𝔐.N} (la : a < t) (o : Op T P (fun p => R p h a) d a) : Op T P (fun p => R' p h a) d a := o.mono (fun _ _ => Iff.rfl) fun p l _ r => H p h a (lq l) l0 la r
  rcases k with ⟨e, s, k⟩ | ⟨e, a, b, k1, k2, k3⟩ | ⟨e, a, b, k1, k2, k3⟩ | ⟨e, a, k1, k2⟩
  · have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    exact .inl ⟨e, s, H _ _ _ (le_self_add.trans_lt (lt_succ_self _)) l6 (t3_lt t0) k⟩
  · have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    exact .inr (.inl ⟨e, a, b, L (t1_lt t0) k1, L (t2_lt t0) k2, L (t3_lt t0) k3⟩)
  · have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    exact .inr (.inr (.inl ⟨e, a, b, L (t1_lt t0) k1, L (t2_lt t0) k2, L (t3_lt t0) k3⟩))
  · have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    exact .inr (.inr (.inr ⟨e, a, L (t1_lt t0) k1, L (t2_lt t0) k2⟩))
theorem sig_RdC {R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hR : ∀ {l : ℕ} {a b c d e : (Fin l → 𝔐.N) → 𝔐.N}, Fn a → Fn b → Fn c → Fn d → Fn e → Sig0 𝔐 fun v => R (a v) (b v) (c v) (d v) (e v)) :
    Sig0 𝔐 fun v : Fin 5 → 𝔐.N => RdC (v 0) (R (v 0) (v 1)) (v 2) (v 3) (v 4) := by
  unfold RdC Op
  tdd [hR, sig_Pc.ap2, sig_Kd.ap2, sig_Lv.ap3, sig_P1.ap3, sig_P2.ap3, sig_Nx.ap3, sig_K1.ap3, sig_K2.ap3, sig_L1.ap3, sig_L2.ap3, fn_Sh.app2, fn_slo.app1]
open Classical in
theorem Rd_ex : ∃ R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 4 → 𝔐.N => R (v 0) (v 1) (v 2) (v 3)) ∧ ∀ T q h t, R T q h t ↔ RdC T (R T) q h t := by
  let μ (x : 𝔐.N) : 𝔐.N := snd (snd x)
  let bd (x : 𝔐.N) : 𝔐.N := pair (fst x) (pair (pair (fst (fst (snd x)) + slo (fst x) + 1) (snd (fst (snd x)) + nu 6 + 1)) (snd (snd x))) + 1
  let Q (T s q h t : 𝔐.N) : Prop := ent s (pair T (pair (pair q h) t)) = 1
  have hμ : Fn fun v : Fin 1 → 𝔐.N => μ (v 0) := by simp only [μ]; rdd
  have hb : Fn fun v : Fin 1 → 𝔐.N => bd (v 0) := by simp only [bd]; rdd [fn_slo.app1]
  have hQ : Sig0 𝔐 fun v : Fin 5 → 𝔐.N => RdC (v 0) (Q (v 0) (v 1)) (v 2) (v 3) (v 4) := sig_RdC (R := Q) fun ha hb hc hd he => by simp only [Q]; rdd
  obtain ⟨F, hF, e⟩ := rec_size (𝔐 := 𝔐) (μ := μ) (b := bd) (h := fun x s => if RdC (fst x) (Q (fst x) s) (fst (fst (snd x))) (snd (fst (snd x))) (snd (snd x)) then 1 else 0) hμ hb
    (.ite (hQ.fn (σ := ![fun v => fst (v 0), fun v => v 1, fun v => fst (fst (snd (v 0))), fun v => snd (fst (snd (v 0))), fun v => snd (snd (v 0))]) (by intro i; fin_cases i <;> simp <;> rdd)) (.const _) (.const _))
  refine ⟨fun T q h t => F (pair T (pair (pair q h) t)) = 1, by rdd [hF.app1], fun T q h t => ?_⟩
  beta_reduce
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  conv_lhs => rw [e]
  rw [key]
  simp only [fst_pair, snd_pair]
  have val {p h' a : 𝔐.N} (l1 : p < q + slo T + 1) (l2 : h' < h + nu 6 + 1) (l3 : a < t) : Q T (low μ bd F (pair T (pair (pair q h) t))) p h' a ↔ F (pair T (pair (pair p h') a)) = 1 := by
    simp only [Q]
    rw [ent_low hμ hF ?_ (by simpa [μ] using l3)]
    simp only [bd, fst_pair, snd_pair]
    exact (pair_mono le_rfl (pair_mono (pair_mono l1.le l2.le) l3.le)).trans_lt (lt_succ_self _)
  exact ⟨RdC.mono fun p h' a l1 l2 l3 => (val l1 l2 l3).mp, RdC.mono fun p h' a l1 l2 l3 => (val l1 l2 l3).mpr⟩
/-- **The tree t is read from the row q of T at the level h.** -/
def Rd (T q h t : 𝔐.N) : Prop := Rd_ex.choose T q h t
theorem sig_Rd : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => Rd (v 0) (v 1) (v 2) (v 3) := Rd_ex.choose_spec.1
theorem Rd_iff : Rd T q h t ↔ RdC T (Rd T) q h t := Rd_ex.choose_spec.2 T q h t
theorem _root_.LogicUnity.CrossRepo.WeakBase.Sig0.ap4 {l : ℕ} {P : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => P (v 0) (v 1) (v 2) (v 3)) {a b c d : (Fin l → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) :
    Sig0 𝔐 fun v => P (a v) (b v) (c v) (d v) := k.fn (σ := ![a, b, c, d]) (by intro i; fin_cases i; exacts [ha, hb, hc, hd])

/-- Reading the branch A at the level h. -/
abbrev Br (T : 𝔐.N) (P : 𝔐.N → Prop) (h d A : 𝔐.N) : Prop := Op T P (fun p => Rd T p h A) d A
theorem rd_n3 (s : Sh T q = 1) (h' : Rd T q (h + nu 6) t) : Rd T q h (node (1 + 1 + 1) (atom 0) (atom 0) t) := Rd_iff.mpr (.inl (by rw [t3_node]; exact ⟨rfl, s, h'⟩))
theorem rd_n2 (h0 : Pc T q) (l : Lv T q h) (h1 : Br T (P1 T q) h (atom (1 + 1)) a) (h2 : Br T (P2 T q) h (atom (1 + 1)) b) (h3 : Br T (Nx T q) h (atom 0) c) : Rd T q h (node (1 + 1) a b c) :=
  Rd_iff.mpr (.inr (.inl (by rw [t1_node, t2_node, t3_node]; exact ⟨rfl, h0, l, h1, h2, h3⟩)))
theorem rd_n1 (h0 : Kd T q) (l : Lv T q h) (h1 : Br T (K1 T q) h (atom (1 + 1)) a) (h2 : Br T (K2 T q) h (atom 0) b) (h3 : Br T (Nx T q) h (atom 0) c) : Rd T q h (node 1 a b c) :=
  Rd_iff.mpr (.inr (.inr (.inl (by rw [t1_node, t2_node, t3_node]; exact ⟨rfl, h0, l, h1, h2, h3⟩))))
theorem rd_n0 (h0 : Sh T q = 0) (h1 : Br T (L1 T q) h (atom 0) a) (h2 : Br T (L2 T q) h (atom 0) b) : Rd T q h (node 0 a b (atom 0)) :=
  Rd_iff.mpr (.inr (.inr (.inr (by rw [t1_node, t2_node]; exact ⟨rfl, h0, h1, h2⟩))))
theorem rd_ups (s : Sh T q = 1) (r : 𝔐.N) (h' : Rd T q (h + r * nu 6) t) : Rd T q h (ups t r) := by
  refine strong2 (R := fun r h => Rd T q (h + r * nu 6) t → Rd T q h (ups t r)) (by rdd [sig_Rd.ap4, fn_ups.app2]) (fun r ih h h' => ?_) r h h'
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [ups_zero]; rwa [show h + 0 * nu 6 = h by ring] at h'
  · rw [ups_succ]; exact rd_n3 s (ih r (lt_succ_self r) _ (by rw [show h + nu 6 + r * nu 6 = h + (r + 1) * nu 6 by ring]; exact h'))

/-! ### Regions -/

/-- What is needed of the rows W alone: names are smaller than the own place, only the first row names a place below 4, no row of shape 0 names the first row, the last row has the shape 0. -/
structure Wf (W : 𝔐.N) : Prop where
  ge : nu 5 ≤ slo W
  z : Sh W (nu 4) = 0
  z' : Nm W (nu 4) < nu 4
  nm : ∀ y, nu 5 ≤ y → y < slo W → nu 4 ≤ Nm W y ∧ Nm W y < y
  ln : ∀ y, nu 5 ≤ y → y < slo W → Sh W y = 0 → Nm W y ≠ nu 4
  la : ∀ y, y + 1 = slo W → Sh W y = 0
  fe : ∀ y, nu 4 ≤ y → y < slo W → Fe W y < nu 4 ∨ nu 4 < Fe W y ∧ Fe W y < y
/-- The rows of W stand in T from the place 4+d on, and no row outside points into this region, except that later rows may name its first row; but then the first such item is no kid. -/
structure Reg (W T d : 𝔐.N) : Prop where
  wf : Wf W
  le : slo W + d ≤ slo T
  sh : ∀ y, nu 4 ≤ y → y < slo W → Sh T (y + d) = Sh W y
  nm : ∀ y, nu 5 ≤ y → y < slo W → Nm T (y + d) = Nm W y + d
  nz : Nm T (nu 4 + d) < nu 4 + d
  fe : ∀ y, nu 4 ≤ y → y < slo W → nu 4 ≤ Fe W y → Fe T (y + d) = Fe W y + d
  fl : ∀ y, nu 4 ≤ y → y < slo W → Fe W y < nu 4 → Fe T (y + d) < nu 4 + d
  on : ∀ y, y < slo T → y < nu 4 + d ∨ slo W + d ≤ y → Nm T y < nu 4 + d ∨ slo W + d ≤ Nm T y ∨ Nm T y = nu 4 + d ∧ slo W + d ≤ y
  oe : ∀ y, y < slo T → y < nu 4 + d ∨ slo W + d ≤ y → Fe T y ≤ nu 4 + d ∨ slo W + d ≤ Fe T y
  cl : ∀ y, y < slo T → slo W + d ≤ y → It T y → Nm T y = nu 4 + d → ∃ y', y' ≤ y ∧ slo W + d ≤ y' ∧ It T y' ∧ Nm T y' = nu 4 + d ∧ ¬ Kd T y'

/-- A place of T is outside, or it is y+d for a place y of W. -/
theorem split (W d y : 𝔐.N) : (y < nu 4 + d ∨ slo W + d ≤ y) ∨ ∃ y', nu 4 ≤ y' ∧ y' < slo W ∧ y = y' + d := by
  rcases lt_or_ge y (nu 4 + d) with h | h
  · exact .inl (.inl h)
  rcases lt_or_ge y (slo W + d) with h' | h'
  · have e := mns_add (le_add_self.trans h)
    exact .inr ⟨mns y d, by rw [← e, add_comm] at h; exact le_of_add_le_add_left h, by rw [← e, add_comm] at h'; exact lt_of_add_lt_add_right h', by rw [add_comm]; exact e.symm⟩
  · exact .inl (.inr h')
theorem sh_out (h : slo T ≤ y) : Sh T y = nu 4 := by
  classical
  have : pl T y = 0 := by
    rw [pl]; split_ifs with h'
    · rfl
    · exact nth_none _ _ (by rw [slo] at h; have := mns_add (not_lt.mp h'); mo)
  rw [Sh, this, shp, if_pos rfl]
theorem nu4_ne : (nu 4 : 𝔐.N) ≠ 0 ∧ (nu 4 : 𝔐.N) ≠ 1 ∧ (nu 4 : 𝔐.N) ≠ 1 + 1 ∧ (nu 4 : 𝔐.N) ≠ 1 + 1 + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> mo
theorem It.lt (h : It T x) : x < slo T := by by_contra k; have := sh_out (not_lt.mp k); rw [h.1] at this; exact nu4_ne.2.1 this.symm

/-- The property C of T at x+d is the property C' of W at x. -/
def Tra (W T d : 𝔐.N) (C C' : 𝔐.N → Prop) : Prop := ∀ y, y < slo T → (C y ↔ ∃ y', nu 5 ≤ y' ∧ y' < slo W ∧ y = y' + d ∧ C' y')

namespace Reg
variable (g : Reg W T d)
include g
theorem lt (h' : y < slo W) : y + d < slo T := (add_lt_add_left h' d).trans_le g.le
theorem it (h : nu 5 ≤ x) (h' : x < slo W) : It T (x + d) ↔ It W x := by
  have k : nu 4 ≤ x := (nu_lt (by decide)).le.trans h
  obtain ⟨a, b⟩ := g.wf.nm x h h'
  unfold It
  rw [g.sh x k h', g.nm x h h', g.sh _ a (b.trans h')]
  refine and_congr_right fun e => and_congr_right fun _ => ?_
  have l : x + 1 < slo W := by
    rcases lt_or_eq_of_le ((succ_le _ _).mpr h') with l | l
    · exact l
    · have := g.wf.la x l; rw [e] at this; exact absurd this one_ne
  rw [add_right_comm, g.sh _ (k.trans le_self_add) l]
theorem kd (h : nu 5 ≤ x) (h' : x < slo W) : Kd T (x + d) ↔ Kd W x := by
  have k : nu 4 < x := (nu_lt (by decide)).trans_le h
  refine and_congr (g.it h h') ⟨fun ⟨y, l, a, b⟩ => ?_, fun ⟨y, l, a, b⟩ => ⟨y + d, g.lt l, add_lt_add_left a d, ?_⟩⟩
  · rcases split W d y with o | ⟨y, c, e, rfl⟩
    · rcases g.oe y l o with k' | k' <;> rw [b] at k'
      · exact absurd (le_of_add_le_add_right k') (not_le.mpr k)
      · exact absurd (le_of_add_le_add_right k') (not_le.mpr h')
    · refine ⟨y, e, lt_of_add_lt_add_right a, ?_⟩
      rcases lt_or_ge (Fe W y) (nu 4) with f | f
      · have := g.fl y c e f; rw [b] at this; exact absurd (lt_of_add_lt_add_right this) (not_lt.mpr k.le)
      · rw [g.fe y c e f] at b; exact add_right_cancel b
  · rw [g.fe y (k.le.trans a.le) l (by rw [b]; exact k.le), b]
theorem pc (h : nu 5 ≤ x) (h' : x < slo W) : Pc T (x + d) ↔ Pc W x := and_congr (g.it h h') (not_congr (g.kd h h'))

theorem ex {P P' : 𝔐.N → Prop} (h : Tra W T d P P') : (∀ p, p < slo T → ¬ P p) ↔ ∀ p, nu 5 ≤ p → p < slo W → ¬ P' p :=
  ⟨fun k p a b c => k (p + d) (g.lt b) ((h _ (g.lt b)).mpr ⟨p, a, b, rfl, c⟩), fun k p a b => by obtain ⟨p', x, y, -, z⟩ := (h p a).mp b; exact k p' x y z⟩
theorem last {C C' : 𝔐.N → Prop} (h : Tra W T d C C') (h4 : ∀ y, C' y → nu 5 ≤ y) : Tra W T d (Lst T C) (Lst W C') := fun y l => by
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨y, h1, h2, rfl, h3⟩ := (h y l).mp a
    exact ⟨y, h1, h2, rfl, h3, fun x l' c => le_of_add_le_add_right (b (x + d) (g.lt l') ((h _ (g.lt l')).mpr ⟨x, h4 x c, l', rfl, c⟩))⟩
  · rintro ⟨y, h1, h2, rfl, h3, b⟩
    refine ⟨(h _ l).mpr ⟨y, h1, h2, rfl, h3⟩, fun x l' c => ?_⟩
    obtain ⟨x, k1, k2, rfl, k3⟩ := (h x l').mp c
    exact add_le_add_left (b x k2 k3) d
theorem first {C C' : 𝔐.N → Prop} (h : Tra W T d C C') (h4 : ∀ y, C' y → nu 5 ≤ y) : Tra W T d (Fst T C) (Fst W C') := fun y l => by
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨y, h1, h2, rfl, h3⟩ := (h y l).mp a
    exact ⟨y, h1, h2, rfl, h3, fun x l' c => le_of_add_le_add_right (b (x + d) (g.lt l') ((h _ (g.lt l')).mpr ⟨x, h4 x c, l', rfl, c⟩))⟩
  · rintro ⟨y, h1, h2, rfl, h3, b⟩
    refine ⟨(h _ l).mpr ⟨y, h1, h2, rfl, h3⟩, fun x l' c => ?_⟩
    obtain ⟨x, k1, k2, rfl, k3⟩ := (h x l').mp c
    exact add_le_add_left (b x k2 k3) d

theorem named (l : y < slo T) (h : nu 4 ≤ a) (h' : a < slo W) (e : Nm T y = a + d) (c : nu 5 ≤ a ∨ y < slo W + d) : ∃ y', nu 5 ≤ y' ∧ y' < slo W ∧ y = y' + d ∧ Nm W y' = a := by
  rcases split W d y with o | ⟨y, i, j, rfl⟩
  · exfalso
    have := g.on y l o
    rw [e] at this
    clear g; clear e
    rcases this with k | k | ⟨k, k'⟩
    · exact absurd (lt_of_add_lt_add_right k) (not_lt.mpr h)
    · exact absurd (le_of_add_le_add_right k) (not_le.mpr h')
    · rcases c with c | c
      · rw [add_right_cancel k] at c; exact absurd c (not_le.mpr (nu_lt (by decide)))
      · exact absurd c (not_lt.mpr k')
  · rcases eq_or_lt_of_le i with rfl | i
    · have := g.nz; rw [e] at this; exact absurd (lt_of_add_lt_add_right this) (not_lt.mpr h)
    · have i : nu 5 ≤ y := (succ_le _ _).mpr i
      exact ⟨y, i, j, rfl, by rw [g.nm y i j] at e; exact add_right_cancel e⟩
theorem fe' (h : nu 4 ≤ x) (i : nu 4 ≤ y) (l : y < slo W) : Fe T (y + d) = x + d ↔ Fe W y = x := by
  rcases lt_or_ge (Fe W y) (nu 4) with f | f
  · have := g.fl y i l f
    exact iff_of_false (fun e => by rw [e] at this; exact absurd (lt_of_add_lt_add_right this) (not_lt.mpr h)) (fun e => by rw [e] at f; exact absurd f (not_lt.mpr h))
  · rw [g.fe y i l f]; exact ⟨fun e => add_right_cancel e, fun e => by rw [e]⟩
omit g in
theorem sh_lt (h : Sh T y ≠ nu 4) : y < slo T := by by_contra k; exact h (sh_out (not_lt.mp k))
omit g in
theorem f4 (h : nu 5 ≤ x) : nu 4 ≤ x := (nu_lt (by decide)).le.trans h
omit g in
/-- Facts about names in W. -/
theorem nm5 (w : Wf W) (h : nu 5 ≤ x) (l : y < slo W) (h4 : nu 4 ≤ y) (e : Nm W y = x) : nu 5 ≤ y := by
  rcases eq_or_lt_of_le h4 with rfl | i
  · have := w.z'; rw [e] at this; exact absurd (f4 h) (not_le.mpr this)
  · exact (succ_le _ _).mpr i
variable (hx : nu 5 ≤ x) (hx' : x < slo W)
include hx hx'
theorem tLv : Tra W T d (cLv T (x + d)) (fun y => cLv W x y ∧ nu 5 ≤ y) := fun y l => by
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨y, i, j, rfl, e⟩ := g.named l (f4 hx) hx' b (.inl hx)
    exact ⟨y, i, j, rfl, ⟨by rw [← a, g.sh y (f4 i) j], e⟩, i⟩
  · rintro ⟨y, i, j, rfl, ⟨a, b⟩, -⟩
    exact ⟨by rw [g.sh y (f4 i) j, a], by rw [g.nm y i j, b]⟩
theorem tL1 : Tra W T d (cL1 T (x + d)) (fun y => cL1 W x y ∧ nu 5 ≤ y) := fun y l => by
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨y, i, j, rfl, e⟩ := g.named l (f4 hx) hx' b (.inl hx)
    exact ⟨y, i, j, rfl, ⟨by rw [← a, g.sh y (f4 i) j], e⟩, i⟩
  · rintro ⟨y, i, j, rfl, ⟨a, b⟩, -⟩
    exact ⟨by rw [g.sh y (f4 i) j, a], by rw [g.nm y i j, b]⟩
theorem tL2 (h0 : Sh W x = 0) : Tra W T d (cL2 T (x + d)) (fun y => cL2 W x y ∧ nu 5 ≤ y) := fun y l => by
  obtain ⟨n1, n2⟩ := g.wf.nm x hx hx'
  have n3 : nu 5 ≤ Nm W x := (succ_le _ _).mpr (lt_of_le_of_ne n1 (g.wf.ln x hx hx' h0).symm)
  unfold cL2; rw [g.nm x hx hx']
  constructor
  · rintro ⟨a, b, c⟩
    obtain ⟨y, i, j, rfl, e⟩ := g.named l n1 (n2.trans hx') c (.inl n3)
    exact ⟨y, i, j, rfl, ⟨lt_of_add_lt_add_right a, by rw [← b, g.sh y (f4 i) j], e⟩, i⟩
  · rintro ⟨y, i, j, rfl, ⟨a, b, c⟩, -⟩
    exact ⟨add_lt_add_left a d, by rw [g.sh y (f4 i) j, b], by rw [g.nm y i j, c]⟩
theorem tP1 : Tra W T d (cP1 T (x + d)) (fun y => cP1 W x y ∧ nu 5 ≤ y) := fun y l => by
  obtain ⟨n1, n2⟩ := g.wf.nm x hx hx'
  unfold cP1; rw [g.nm x hx hx']
  constructor
  · rintro ⟨a, b, c⟩
    obtain ⟨y, i, j, rfl, e⟩ := g.named l n1 (n2.trans hx') c (.inr (a.trans (add_lt_add_left hx' d)))
    exact ⟨y, i, j, rfl, ⟨lt_of_add_lt_add_right a, (g.pc i j).mp b, e⟩, i⟩
  · rintro ⟨y, i, j, rfl, ⟨a, b, c⟩, -⟩
    exact ⟨add_lt_add_left a d, (g.pc i j).mpr b, by rw [g.nm y i j, c]⟩
theorem tP2 : Tra W T d (cP2 T (x + d)) (fun y => cP2 W x y ∧ nu 5 ≤ y) := fun y l => by
  constructor
  · rintro ⟨a, b, c⟩
    obtain ⟨v, i, j, ev, e⟩ := g.named (sh_lt (by rw [b]; exact nu4_ne.2.2.1.symm)) (f4 hx) hx' c (.inl hx)
    obtain ⟨u, i1, j1, eu, e1⟩ := g.named (sh_lt (by rw [a.1.2.1]; exact nu4_ne.1.symm)) (f4 i) j ev (.inl i)
    obtain ⟨y, i2, j2, rfl, e2⟩ := g.named l (f4 i1) j1 eu (.inl i1)
    exact ⟨y, i2, j2, rfl, ⟨(g.pc i2 j2).mp a, by rw [e2, e1, ← b, ev, g.sh v (f4 i) j], by rw [e2, e1, e]⟩, i2⟩
  · rintro ⟨y, i, j, rfl, ⟨a, b, c⟩, -⟩
    obtain ⟨n1, n2⟩ := g.wf.nm y i j
    have n3 : nu 5 ≤ Nm W y := by
      rcases eq_or_lt_of_le n1 with k | k
      · rw [← k] at c b
        have l4 : Nm W (nu 4) < nu 4 := g.wf.z'
        exfalso
        have : Sh W (Nm W (nu 4)) = nu 4 := by classical rw [Sh, pl, if_pos l4, shp, if_pos rfl]
        rw [this] at b; exact nu4_ne.2.2.1 b
      · exact (succ_le _ _).mpr k
    have n4 := n2.trans j
    obtain ⟨m1, m2⟩ := g.wf.nm _ n3 n4
    have m3 := g.wf.ln _ n3 n4 a.1.2.1
    have m4 : nu 5 ≤ Nm W (Nm W y) := (succ_le _ _).mpr (lt_of_le_of_ne m1 m3.symm)
    refine ⟨(g.pc i j).mpr a, ?_, ?_⟩
    · rw [g.nm y i j, g.nm _ n3 n4, g.sh _ m1 (m2.trans n4), b]
    · rw [g.nm y i j, g.nm _ n3 n4, g.nm _ m4 (m2.trans n4), c]
theorem tK1 : Tra W T d (cK1 T (x + d)) (fun y => cK1 W x y ∧ nu 5 ≤ y) := fun y l => by
  constructor
  · rintro ⟨a, b, c⟩
    obtain ⟨u, i1, j1, eu, e1⟩ := g.named (sh_lt (by rw [a.1.2.1]; exact nu4_ne.1.symm)) (f4 hx) hx' b (.inl hx)
    obtain ⟨y, i2, j2, rfl, e2⟩ := g.named l (f4 i1) j1 eu (.inl i1)
    have l1 : u + 1 < slo W := ((succ_le _ _).mpr (by have := (g.wf.nm y i2 j2).2; rwa [e2] at this)).trans_lt j2
    exact ⟨y, i2, j2, rfl, ⟨(g.pc i2 j2).mp a, by rw [e2, e1], by rw [e2]; rw [eu, add_right_comm, g.fe' (f4 hx) ((f4 i1).trans le_self_add) l1] at c; exact c⟩, i2⟩
  · rintro ⟨y, i, j, rfl, ⟨a, b, c⟩, -⟩
    obtain ⟨n1, n2⟩ := g.wf.nm y i j
    have n3 : nu 5 ≤ Nm W y := nm5 g.wf hx (n2.trans j) n1 b
    have l1 : Nm W y + 1 < slo W := ((succ_le _ _).mpr n2).trans_lt j
    exact ⟨(g.pc i j).mpr a, by rw [g.nm y i j, g.nm _ n3 (n2.trans j), b], by rw [g.nm y i j, add_right_comm, g.fe' (f4 hx) (n1.trans le_self_add) l1, c]⟩
theorem tK2 : Tra W T d (cK2 T (x + d)) (fun y => cK2 W x y ∧ nu 5 ≤ y) := fun y l => by
  constructor
  · rintro ⟨a, b, z, l', a', b', c'⟩
    obtain ⟨y, i, j, rfl, e⟩ := g.named l (f4 hx) hx' b (.inl hx)
    obtain ⟨z, i1, j1, rfl, e1⟩ := g.named (l'.trans l) (f4 hx) hx' b' (.inl hx)
    have l2 := lt_of_add_lt_add_right l'
    rw [add_right_comm, g.fe' (f4 hx) ((f4 i1).trans le_self_add) (((succ_le _ _).mpr l2).trans_lt j)] at c'
    exact ⟨y, i, j, rfl, ⟨by rw [← a, g.sh y (f4 i) j], e, z, l2, by rw [← a', g.sh z (f4 i1) j1], e1, c'⟩, i⟩
  · rintro ⟨y, i, j, rfl, ⟨a, b, z, l', a', b', c'⟩, -⟩
    have i4 : nu 4 ≤ z := by
      by_contra k
      have : Sh W z = nu 4 := by classical rw [Sh, pl, if_pos (not_le.mp k), shp, if_pos rfl]
      rw [a'] at this; exact nu4_ne.1 this.symm
    have i1 := nm5 g.wf hx (l'.trans j) i4 b'
    refine ⟨by rw [g.sh y (f4 i) j, a], by rw [g.nm y i j, b], z + d, add_lt_add_left l' d, by rw [g.sh z i4 (l'.trans j), a'], by rw [g.nm z i1 (l'.trans j), b'], ?_⟩
    rw [add_right_comm, g.fe' (f4 hx) (i4.trans le_self_add) (((succ_le _ _).mpr l').trans_lt j)]; exact c'
theorem tNx : Tra W T d (Nx T (x + d)) (Nx W x) := fun q l => by
  obtain ⟨n1, n2⟩ := g.wf.nm x hx hx'
  unfold Nx Fst cNx; rw [g.nm x hx hx']
  constructor
  · rintro ⟨⟨⟨a, b, c⟩, f⟩, k⟩
    rcases lt_or_ge q (slo W + d) with o | o
    · obtain ⟨q, i, j, rfl, e⟩ := g.named l n1 (n2.trans hx') c (.inr o)
      refine ⟨q, i, j, rfl, ⟨⟨lt_of_add_lt_add_right a, (g.it i j).mp b, e⟩, fun y l' ⟨u, v, w⟩ => ?_⟩, (g.kd i j).mp k⟩
      have i' := hx.trans u.le
      exact le_of_add_le_add_right (f (y + d) (g.lt l') ⟨add_lt_add_left u d, (g.it i' l').mpr v, by rw [g.nm y i' l', w]⟩)
    · exfalso
      have e4 : Nm W x = nu 4 := by
        by_contra e4
        obtain ⟨q', i, j, e, -⟩ := g.named l n1 (n2.trans hx') c (.inl ((succ_le _ _).mpr (lt_of_le_of_ne n1 (Ne.symm e4))))
        rw [e] at o; exact absurd (le_of_add_le_add_right o) (not_le.mpr j)
      rw [e4] at c f
      obtain ⟨y, l1, l2, v, w, z⟩ := g.cl q l o b c
      have := f y (l1.trans_lt l) ⟨(add_lt_add_left hx' d).trans_le l2, v, w⟩
      rw [le_antisymm l1 this] at z; exact z k
  · rintro ⟨q, i, j, rfl, ⟨⟨a, b, c⟩, f⟩, k⟩
    refine ⟨⟨⟨add_lt_add_left a d, (g.it i j).mpr b, by rw [g.nm q i j, c]⟩, fun y l' ⟨u, v, w⟩ => ?_⟩, (g.kd i j).mpr k⟩
    rcases lt_or_ge y (slo W + d) with o | o
    · obtain ⟨y, i1, j1, rfl, e⟩ := g.named l' n1 (n2.trans hx') w (.inr o)
      exact add_le_add_left (f y j1 ⟨lt_of_add_lt_add_right u, (g.it i1 j1).mp v, e⟩) d
    · exact (add_lt_add_left j d).le.trans o
omit g hx hx' in
theorem five (w : Wf W) (h : Sh W y ≠ nu 4) (h' : Sh W y ≠ 0 ∨ nu 4 ≤ Nm W y) : nu 5 ≤ y := by
  have a : nu 4 ≤ y := by
    by_contra k
    exact h (by classical rw [Sh, pl, if_pos (not_le.mp k), shp, if_pos rfl])
  rcases eq_or_lt_of_le a with rfl | k
  · rcases h' with h' | h'
    · exact absurd w.z h'
    · exact absurd h' (not_le.mpr w.z')
  · exact (succ_le _ _).mpr k
omit g hx hx' in
theorem It5 (w : Wf W) (h : It W y) : nu 5 ≤ y := five w (by rw [h.1]; exact nu4_ne.2.1.symm) (.inl (by rw [h.1]; exact one_ne))
omit g hx' in
theorem L15 (w : Wf W) (a : Sh W y = 0) (b : Nm W y = x) : nu 5 ≤ y := five w (by rw [a]; exact nu4_ne.1.symm) (.inr (by rw [b]; exact f4 hx))
omit g hx hx' in
theorem cut {P C : 𝔐.N → Prop} (h : Tra W T d P (fun y => C y ∧ nu 5 ≤ y)) (h5 : ∀ y, C y → nu 5 ≤ y) : Tra W T d P C := by
  rwa [show (fun y => C y ∧ nu 5 ≤ y) = C from funext fun y => propext (and_iff_left_of_imp (h5 y))] at h
theorem pLv : Lv W x h → Lv T (x + d) h := fun ⟨a, b⟩ => by
  have t := g.last (cut (g.tLv hx hx') fun _ c => five g.wf (by rw [c.1]; exact nu4_ne.2.2.2.symm) (.inl (by rw [c.1]; exact three_ne.1))) fun _ c => five g.wf (by rw [c.1]; exact nu4_ne.2.2.2.symm) (.inl (by rw [c.1]; exact three_ne.1))
  rw [Lv, add_right_comm]
  exact ⟨g.lt a, (t _ (g.lt a)).mpr ⟨_, hx.trans le_self_add, a, rfl, b⟩⟩
theorem pP1 : Tra W T d (P1 T (x + d)) (P1 W x) := g.last (cut (g.tP1 hx hx') fun _ c => It5 g.wf c.2.1.1) fun _ c => It5 g.wf c.2.1.1
theorem pP2 : Tra W T d (P2 T (x + d)) (P2 W x) := g.last (cut (g.tP2 hx hx') fun _ c => It5 g.wf c.1.1) fun _ c => It5 g.wf c.1.1
theorem pK1 : Tra W T d (K1 T (x + d)) (K1 W x) := g.last (cut (g.tK1 hx hx') fun _ c => It5 g.wf c.1.1) fun _ c => It5 g.wf c.1.1
theorem pK2 : Tra W T d (K2 T (x + d)) (K2 W x) := g.first (cut (g.tK2 hx hx') fun _ c => L15 hx g.wf c.1 c.2.1) fun _ c => L15 hx g.wf c.1 c.2.1
theorem pL1 : Tra W T d (L1 T (x + d)) (L1 W x) := g.first (cut (g.tL1 hx hx') fun _ c => L15 hx g.wf c.1 c.2) fun _ c => L15 hx g.wf c.1 c.2
theorem pL2 (h0 : Sh W x = 0) : Tra W T d (L2 T (x + d)) (L2 W x) := g.first (cut (g.tL2 hx hx' h0) fun _ c => hx.trans c.1.le) fun _ c => hx.trans c.1.le
omit hx hx' in
theorem op {P P' : 𝔐.N → Prop} {A : 𝔐.N} (t : Tra W T d P P') (h5 : ∀ y, P' y → nu 5 ≤ y) (ih : ∀ p, nu 5 ≤ p → p < slo W → Rd W p h A → Rd T (p + d) h A) (k : Br W P' h e A) : Br T P h e A := by
  rcases k with ⟨p, l, a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨p + d, g.lt l, (t _ (g.lt l)).mpr ⟨p, h5 p a, l, rfl, a⟩, ih p (h5 p a) l b⟩
  · exact .inr ⟨(g.ex t).mpr fun p _ l => a p l, b⟩
omit hx hx' in
/-- **A tree read in W is read in T.** -/
theorem read (hq : nu 5 ≤ q) (hq' : q < slo W) (k : Rd W q h t) : Rd T (q + d) h t := by
  refine strong3 (R := fun t q h => nu 5 ≤ q → q < slo W → Rd W q h t → Rd T (q + d) h t) (by rdd [sig_Rd.ap4, fn_slo.app1]) (fun t ih q h hq hq' k => ?_) t q h hq hq' k
  have w := g.wf
  have hN : ∀ y, Nx W q y → nu 5 ≤ y := fun y c => hq.trans c.1.1.1.le
  rcases Rd_iff.mp k with ⟨e, u, k⟩ | ⟨e, a, b, k1, k2, k3⟩ | ⟨e, a, b, k1, k2, k3⟩ | ⟨e, a, k1, k2⟩
  · have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    rw [e]; exact rd_n3 (by rw [g.sh q (f4 hq) hq', u]) (ih _ (t3_lt t0) _ _ hq hq' k)
  · have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    rw [e]
    exact rd_n2 ((g.pc hq hq').mpr a) (g.pLv hq hq' b) (g.op (g.pP1 hq hq') (fun _ c => It5 w c.1.2.1.1) (fun p i j => ih _ (t1_lt t0) p h i j) k1)
      (g.op (g.pP2 hq hq') (fun _ c => It5 w c.1.1.1) (fun p i j => ih _ (t2_lt t0) p h i j) k2) (g.op (g.tNx hq hq') hN (fun p i j => ih _ (t3_lt t0) p h i j) k3)
  · have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    rw [e]
    exact rd_n1 ((g.kd hq hq').mpr a) (g.pLv hq hq' b) (g.op (g.pK1 hq hq') (fun _ c => It5 w c.1.1.1) (fun p i j => ih _ (t1_lt t0) p h i j) k1)
      (g.op (g.pK2 hq hq') (fun _ c => L15 hq w c.1.1 c.1.2.1) (fun p i j => ih _ (t2_lt t0) p h i j) k2) (g.op (g.tNx hq hq') hN (fun p i j => ih _ (t3_lt t0) p h i j) k3)
  · have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    rw [e]
    exact rd_n0 (by rw [g.sh q (f4 hq) hq', a]) (g.op (g.pL1 hq hq') (fun _ c => L15 hq w c.1.1 c.1.2) (fun p i j => ih _ (t1_lt t0) p h i j) k1)
      (g.op (g.pL2 hq hq' a) (fun y c => hq.trans c.1.1.le) (fun p i j => ih _ (t2_lt t0) p h i j) k2)
end Reg
end

end LogicUnity.CrossRepo.WeakBase.Rcm
