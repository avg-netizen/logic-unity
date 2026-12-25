import LogicUnity.CrossRepo.RoadWeakBaseFinSepRed
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilIdn

/-!
# WEAK BASE, transfinite induction along all canonical codes with heights in M: rules for the derivations

A's calculus S + TI (`RoadWeakBaseTibCDv`) with the heights of `RoadWeakBaseFinSepSum`, in every model of RCA₀.

The function symbol χ gives 1 if the height of the first number is below that of the second (`kLt`); the number n + 1 stands for the canonical code n, the number 0 for a point above all codes. So transfinite induction up to 0 is induction along ALL canonical codes.
Made by a script (`finite-separation/scratch/mk.py`) from the module named, with the same names, in the namespace `Fsp.Tib`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fsp.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Gts (rel_ex2 sig_ap4)
open LogicUnity.CrossRepo.WeakBase.Gtz.Hil (mns_of mns_le mns_succ succ_le fst_lt snd_lt)
variable {𝔐 : Model.{0}} {n m : ℕ} [RCA0 𝔐] {V : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The rules -/

/-- **S + TI derives Γ, with the list V of further axioms**: some derivation has all formulas of its end sequent in Γ. -/
def DV (V : 𝔐.N) (Γ : Set 𝔐.N) : Prop := ∃ d, Der V d ∧ ∀ X, Mem X (need d) → X ∈ Γ

namespace DV
variable {Γ Δ : Set 𝔐.N} {A B C F T Y s t u v a : 𝔐.N}
theorem mono (h : DV V Γ) (k : Γ ⊆ Δ) : DV V Δ := by obtain ⟨d, h, m⟩ := h; exact ⟨d, h, fun X x => k (m X x)⟩
theorem ax (j : ℕ) (hj : Ix (L j : 𝔐.N)) (hs : Tm 0 s) (ht : Tm 0 t) (hu : Tm 0 u) (hv : Tm 0 v) (h : ∀ X, Mem X (axl (L j) s t u v) → X ∈ Γ) : DV V Γ :=
  ⟨dAx (L j) s t u v, der_ax.mpr ⟨hj, hs, ht, hu, hv⟩, fun X m => h X (by rwa [need_ax] at m)⟩
theorem xs (hs : Tm 0 s) (ht : Tm 0 t) (hY : St 0 0 Y) : DV V ({Ne' s t, Nl s Y, El t Y} : Set 𝔐.N) :=
  ⟨dXs s t Y, der_xs.mpr ⟨hs, ht, hY⟩, fun X m => by simpa using need_xs.mp m⟩
theorem orl (h : DV V (insert A Γ)) (f : Fm 0 0 (Or' A B)) : DV V (insert (Or' A B) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dOr 0 A B d, der_or.mpr ⟨.inl rfl, f, h⟩, fun X x => ?_⟩
  rcases need_or.mp x with e | ⟨x, n⟩
  · exact .inl e
  · rw [if_pos rfl] at n; exact .inr ((m X x).resolve_left n)
theorem orr (h : DV V (insert B Γ)) (f : Fm 0 0 (Or' A B)) : DV V (insert (Or' A B) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dOr 1 A B d, der_or.mpr ⟨.inr rfl, f, h⟩, fun X x => ?_⟩
  rcases need_or.mp x with e | ⟨x, n⟩
  · exact .inl e
  · rw [if_neg one_ne] at n; exact .inr ((m X x).resolve_left n)
theorem or (h : DV V (insert A (insert B Γ))) (f : Fm 0 0 (Or' A B)) : DV V (insert (Or' A B) Γ) :=
  (((h.orl f).mono (Set.insert_comm _ _ _).subset).orr f).mono (by simp)
theorem and (h : DV V (insert A Γ)) (k : DV V (insert B Γ)) (f : Fm 0 0 (An A B)) : DV V (insert (An A B) Γ) := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨e, k, n⟩ := k
  refine ⟨dAnd A B d e, der_and.mpr ⟨f, h, k⟩, fun X x => ?_⟩
  rcases need_and.mp x with e | ⟨x, q⟩ | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q), .inr ((n X x).resolve_left q)]
theorem exi (h : DV V (insert (ins false t 0 A) Γ)) (f : Fm 0 0 (Ex' A)) (ht : Tm 0 t) : DV V (insert (Ex' A) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dEx A t d, der_ex.mpr ⟨f, ht, h⟩, fun X x => ?_⟩
  rcases need_exi.mp x with e | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q)]
theorem all (h : DV V (insert (ins false (fv a) 0 A) Γ)) (f : Fm 0 0 (Al A)) (oA : ¬ Oc (fv a) A) (o : ∀ X ∈ Γ, ¬ Oc (fv a) X) : DV V (insert (Al A) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dAl A a d, der_all.mpr ⟨f, h, oA, fun X x q => o X ((m X x).resolve_left q)⟩, fun X x => ?_⟩
  rcases need_all.mp x with e | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q)]
theorem ind (h : DV V (insert (ins false (cst 0) 0 A) Γ)) (k : DV V (insert (ng (ins false (fv a) 0 A)) (insert (ins false (Sc (fv a)) 0 A) Γ))) (f : Fm 1 0 A) (ht : Tm 0 t) (oA : ¬ Oc (fv a) A)
    (o : ∀ X ∈ Γ, ¬ Oc (fv a) X) : DV V (insert (ins false t 0 A) Γ) := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨e, k, n⟩ := k
  refine ⟨dInd A a t d e, der_ind.mpr ⟨f, ht, h, k, oA, fun X x q q' => o X (((n X x).resolve_left q).resolve_left q')⟩, fun X x => ?_⟩
  rcases need_ind.mp x with e | ⟨x, q⟩ | ⟨x, q, q'⟩
  exacts [.inl e, .inr ((m X x).resolve_left q), .inr (((n X x).resolve_left q).resolve_left q')]
theorem cut (h : DV V (insert C Γ)) (k : DV V (insert (ng C) Γ)) (f : Fm 0 0 C) : DV V Γ := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨e, k, n⟩ := k
  refine ⟨dCut C d e, der_cut.mpr ⟨f, h, k⟩, fun X x => ?_⟩
  rcases need_cut.mp x with ⟨x, q⟩ | ⟨x, q⟩
  exacts [(m X x).resolve_left q, (n X x).resolve_left q]
/-- From A(t) to t ∈ {x : A}. -/
theorem me (h : DV V (insert (ins false t 0 A) Γ)) (f : Fm 0 0 (El t (Cm A))) : DV V (insert (El t (Cm A)) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dMe A t d, der_me.mpr ⟨f, h⟩, fun X x => ?_⟩
  rcases need_me.mp x with e | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q)]
/-- From ¬A(t) to t ∉ {x : A}. -/
theorem nm (h : DV V (insert (ng (ins false t 0 A)) Γ)) (f : Fm 0 0 (Nl t (Cm A))) : DV V (insert (Nl t (Cm A)) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dNm A t d, der_nm.mpr ⟨f, h⟩, fun X x => ?_⟩
  rcases need_nm.mp x with e | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q)]
/-- ∃ for sets. -/
theorem exs (h : DV V (insert (ins true T 0 F) Γ)) (f : Fm 0 0 (Es F)) (hT : St 0 0 T) : DV V (insert (Es F) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dEs F T d, der_es.mpr ⟨f, hT, h⟩, fun X x => ?_⟩
  rcases need_es.mp x with e | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q)]
/-- ∀ for sets. -/
theorem als (h : DV V (insert (ins true (fX a) 0 F) Γ)) (f : Fm 0 0 (As F)) (oA : ¬ Oc (fX a) F) (o : ∀ X ∈ Γ, ¬ Oc (fX a) X) : DV V (insert (As F) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dAs F a d, der_as.mpr ⟨f, h, oA, fun X x q => o X ((m X x).resolve_left q)⟩, fun X x => ?_⟩
  rcases need_as.mp x with e | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q)]
/-- A sequent of V. -/
theorem vx {G : 𝔐.N} (h : Mem G V) (k : ∀ X, Mem X G → X ∈ Γ) : DV V Γ := ⟨dVx G, der_vx.mpr h, fun X m => k X (by rwa [need_vx] at m)⟩
/-- **Transfinite induction along the notations below N**, N a notation: from ¬∀y≺a A(y), A(a) to ¬ t ≺ N, A(t). -/
theorem ti {N : 𝔐.N} (h : DV V (insert (ng (Pb A (fv a))) (insert (ins false (fv a) 0 A) Γ))) (f : Fm 1 0 A) (ht : Tm 0 t) (hN : Kn N) (oA : ¬ Oc (fv a) A) (o : ∀ X ∈ Γ, ¬ Oc (fv a) X) :
    DV V (insert (Nt' t (cst N)) (insert (ins false t 0 A) Γ)) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dTi A a t N d, der_ti.mpr ⟨f, ht, hN, h, oA, fun X x q q' => o X (((m X x).resolve_left q).resolve_left q')⟩, fun X x => ?_⟩
  rcases need_ti.mp x with e | e | ⟨x, q, q'⟩
  exacts [.inl e, .inr (.inl e), .inr (.inr (((m X x).resolve_left q).resolve_left q'))]
theorem empty (h : DV V (∅ : Set 𝔐.N)) : ∃ d : 𝔐.N, Der V d ∧ need d = 0 := by
  obtain ⟨d, h, m⟩ := h
  exact ⟨d, h, nil_iff.mpr fun X x => m X x⟩
/-- **More axioms.** -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.der_wk {W d : 𝔐.N} (h : ∀ G, Mem G V → Mem G W) : Der V d → Der W d := by
  refine strong1 (R := fun d => Der V d → Der W d) (by gdd [sig_der.ap2]) (fun x ih d => ?_) d
  have x0 : x ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp d)
  have a := ih _ (q4_lt x0)
  have b := ih _ (q5_lt x0)
  have s := der_iff.mp d
  rw [der_iff]
  unfold DerT at s ⊢
  rcases s with s | ⟨s, t, u, d⟩ | ⟨s, t, d, e⟩ | ⟨s, t, u, d⟩ | ⟨s, t, d, f⟩ | ⟨s, t, u, d, e, f⟩ | ⟨s, t, d, e⟩ | s | ⟨s, t, d⟩ | ⟨s, t, d⟩ | ⟨s, t, u, d⟩ | ⟨s, t, d, f⟩ | ⟨s, t, u, w, d, f⟩ | ⟨s, t⟩
  · exact .inl s
  · exact .inr (.inl ⟨s, t, u, a d⟩)
  · exact .inr (.inr (.inl ⟨s, t, a d, b e⟩))
  · exact .inr (.inr (.inr (.inl ⟨s, t, u, a d⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨s, t, a d, f⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, a d, b e, f⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d, b e⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, a d⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, a d, f⟩)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, t, u, w, a d, f⟩))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨s, h _ t⟩))))))))))))
theorem wk {W : 𝔐.N} (h : DV V Γ) (k : ∀ G, Mem G V → Mem G W) : DV W Γ := by obtain ⟨d, h, m⟩ := h; exact ⟨d, der_wk k h, m⟩
end DV

/-! ### Free variables -/

/-- The free variable number a of the sort b. -/
def vr (b : Bool) (a : 𝔐.N) : 𝔐.N := if b then fX a else fv a
section
variable {a s t X A B F i k j : 𝔐.N}
theorem oc_zero : ¬ Oc a 0 := fun h => (oc_iff.mp h).1 rfl
theorem oc_nd {j : ℕ} (h : Bin (L j : 𝔐.N)) : Oc a (nd j A B) ↔ Oc a A ∨ Oc a B := by
  have h' := bin_L.mp h
  have q : ¬ Qu (L j : 𝔐.N) := fun q => q.nbin h
  rw [oc_iff]; simp only [hd_nd, p1_nd, p2_nd, L_inj, h, q, true_and, false_and, or_false]
  have h1 : j ≠ 1 := by omega
  have h2 : j ≠ 13 := by omega
  simp [h1, h2, nd_ne]
theorem oc_qd {j : ℕ} (h : Qu (L j : 𝔐.N)) : Oc a (nd j F 0) ↔ Oc a F := by
  have h' := qu_L.mp h
  have q : ¬ Bin (L j : 𝔐.N) := h.nbin
  rw [oc_iff]; simp only [hd_nd, p1_nd, L_inj, h, q, true_and, false_and, false_or]
  have h1 : j ≠ 1 := by omega
  have h2 : j ≠ 13 := by omega
  simp [h1, h2, nd_ne]
@[simp] theorem oc_Sc : Oc a (Sc s) ↔ Oc a s := by rw [oc_nd (by simp)]; exact or_iff_left oc_zero
@[simp] theorem oc_Ad : Oc a (Ad A B) ↔ Oc a A ∨ Oc a B := oc_nd (by simp)
@[simp] theorem oc_Mu : Oc a (Mu A B) ↔ Oc a A ∨ Oc a B := oc_nd (by simp)
@[simp] theorem oc_Ch : Oc a (Ch A B) ↔ Oc a A ∨ Oc a B := oc_nd (by simp)
@[simp] theorem oc_Eq : Oc a (Eq' A B) ↔ Oc a A ∨ Oc a B := oc_nd (by simp)
@[simp] theorem oc_Ne : Oc a (Ne' A B) ↔ Oc a A ∨ Oc a B := oc_nd (by simp)
@[simp] theorem oc_An : Oc a (An A B) ↔ Oc a A ∨ Oc a B := oc_nd (by simp)
@[simp] theorem oc_Or : Oc a (Or' A B) ↔ Oc a A ∨ Oc a B := oc_nd (by simp)
@[simp] theorem oc_El : Oc a (El A B) ↔ Oc a A ∨ Oc a B := oc_nd (by simp)
@[simp] theorem oc_Nl : Oc a (Nl A B) ↔ Oc a A ∨ Oc a B := oc_nd (by simp)
@[simp] theorem oc_Al : Oc a (Al F) ↔ Oc a F := oc_qd (by simp)
@[simp] theorem oc_Ex : Oc a (Ex' F) ↔ Oc a F := oc_qd (by simp)
@[simp] theorem oc_Cm : Oc a (Cm F) ↔ Oc a F := oc_qd (by simp)
@[simp] theorem oc_As : Oc a (As F) ↔ Oc a F := oc_qd (by simp)
@[simp] theorem oc_Es : Oc a (Es F) ↔ Oc a F := oc_qd (by simp)
@[simp] theorem oc_cst : ¬ Oc a (cst i) := by rw [oc_iff]; simp
@[simp] theorem oc_bv : ¬ Oc a (bv i) := by rw [oc_iff]; simp
@[simp] theorem oc_bX : ¬ Oc a (bX i) := by rw [oc_iff]; simp
@[simp] theorem oc_fv : Oc a (fv i) ↔ fv i = a := by rw [oc_iff]; simp
@[simp] theorem oc_fX : Oc a (fX i) ↔ fX i = a := by rw [oc_iff]; simp
theorem vr_inj {b : Bool} : (fv i = vr b a → i = a ∧ b = false) ∧ (fX i = vr b a → i = a ∧ b = true) := by cases b <;> simp [vr]
/-- The number of a variable is less than each formula in which it occurs. -/
theorem oc_lt {b : Bool} {x : 𝔐.N} : Oc (vr b i) x → i < x := by
  refine sb_ind (R := fun x _ => Oc (vr b i) x → i < x) (by gdd [sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ x 0
  · intro _ h; exact absurd h oc_zero
  · intro x _ x0 h o
    rcases (oc_iff.mp o).2 with ⟨-, f⟩ | ⟨-, f⟩ | ⟨c, -⟩ | ⟨c, -⟩
    · rw [← (vr_inj.1 f).1]; exact p1_lt x0
    · rw [← (vr_inj.2 f).1]; exact p1_lt x0
    · exact absurd h c.nlf
    · exact absurd h c.nlf
  · intro x _ x0 h a b o
    rcases (oc_iff.mp o).2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, c | c⟩ | ⟨c, -⟩
    · exact absurd (by rw [e]; simp) h.nlf
    · exact absurd (by rw [e]; simp) h.nlf
    · exact (a c).trans (p1_lt x0)
    · exact (b c).trans (p2_lt x0)
    · exact absurd h c.nbin
  · intro x _ x0 h a o
    rcases (oc_iff.mp o).2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨c, -⟩ | ⟨-, c⟩
    · exact absurd (by rw [e]; simp) h.nlf
    · exact absurd (by rw [e]; simp) h.nlf
    · exact absurd c h.nbin
    · exact (a 0 c).trans (p1_lt x0)
  · intro x _ h1 h2 h3 o
    rcases (oc_iff.mp o).2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨c, -⟩ | ⟨c, -⟩
    · exact absurd (by rw [e]; simp) h1
    · exact absurd (by rw [e]; simp) h1
    · exact absurd c h2
    · exact absurd c h3
/-- **A variable with a large number does not occur.** -/
theorem oc_new (b : Bool) {x : 𝔐.N} (h : x ≤ i) : ¬ Oc (vr b i) x := fun o => ((oc_lt o).trans_le h).false
theorem oc_ng : ∀ A k j : 𝔐.N, Fm k j A → (Oc a (ng A) ↔ Oc a A) := by
  refine w_ind (R := fun A k j => Oc a (ng A) ↔ Oc a A) (by gdd [fn_ng.app1, sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_
  · intro k j s t _ _; simp
  · intro k j t X _ _ _; simp
  · intro k j A B _ _ a b; simp [a, b]
  · intro k j F _ a; simp [a]
  · intro k j F _ a; simp [a]
theorem tm_mono {t : 𝔐.N} (h : Tm k t) (l : k ≤ j) : Tm j t :=
  tm_ind (R := fun t k => k ≤ j → Tm j t) (by gdd [sig_tm.ap2]) (fun _ _ _ => tm_cst) (fun _ _ _ => tm_fv) (fun a k h l => tm_bv.mpr (h.trans_le l)) (fun _ _ _ a l => tm_Sc.mpr (a l))
    (fun _ _ _ _ _ a b => by rw [← forall_and, ← forall_and]; exact fun l => ⟨tm_Ad.mpr ⟨a l, b l⟩, tm_Mu.mpr ⟨a l, b l⟩, tm_Ch.mpr ⟨a l, b l⟩⟩) t k h l
end

/-! ### Operations that change bound variables of one sort -/

section
variable {G : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (hG : Fn fun v : Fin 3 → 𝔐.N => G (v 0) (v 1) (v 2)) (b : Bool) (q k s X A B F : 𝔐.N)
/-- G at the leaves; k grows by 1 below a node that binds a variable of the sort b. `ins` is of this kind. -/
noncomputable def sbo (x : 𝔐.N) : 𝔐.N := sbR hG fn_ndN (pair (vl b) q) k x
theorem fn_sbo : Fn fun v : Fin 3 → 𝔐.N => sbo hG b (v 0) (v 1) (v 2) := (fn_sbR (hG := hG) (hM := fn_ndN)).app3 (by rdd) (.var 1) (.var 2)
@[simp] theorem so_zero : sbo hG b q k 0 = 0 := sbR_zero
variable {hG b q k} in
theorem so_lf {x : 𝔐.N} (x0 : x ≠ 0) (h : Lf (hd x)) : sbo hG b q k x = G (pair (vl b) q) k x := sbR_lf x0 h
variable {hG b q k} in
theorem so_bin {x : 𝔐.N} (x0 : x ≠ 0) (h : Bin (hd x)) : sbo hG b q k x = ndN (hd x) (sbo hG b q k (p1 x)) (sbo hG b q k (p2 x)) := sbR_bin x0 h
variable {hG b q k} in
theorem so_qu {x : 𝔐.N} {j : ℕ} (x0 : x ≠ 0) (e : hd x = L j) (h : Qu (L j : 𝔐.N)) : sbo hG b q k x = nd j (sbo hG b q (k + ic b j) (p1 x)) 0 := by
  rw [sbo, sbR_qu x0 (by rwa [e]), e, dp_vl]; rfl
variable {hG b q k} in
theorem so_junk {x : 𝔐.N} (h : ¬ Lf (hd x)) (h' : ¬ Bin (hd x)) (h'' : ¬ Qu (hd x)) : sbo hG b q k x = 0 := sbR_junk h h' h''
theorem so_nd {j : ℕ} (h : Bin (L j : 𝔐.N)) : sbo hG b q k (nd j A B) = nd j (sbo hG b q k A) (sbo hG b q k B) := by rw [so_bin (nd_ne _ _ _) (by rwa [hd_nd])]; simp
theorem so_qd {j : ℕ} (h : Qu (L j : 𝔐.N)) : sbo hG b q k (nd j F 0) = nd j (sbo hG b q (k + ic b j) F) 0 := by
  rw [sbo, sbR_qu (nd_ne _ _ _) (by rwa [hd_nd])]; simp [dp_vl, sbo]
@[simp] theorem so_Sc : sbo hG b q k (Sc s) = Sc (sbo hG b q k s) := by rw [so_nd _ _ _ _ _ _ (by simp), so_zero]
@[simp] theorem so_Ad : sbo hG b q k (Ad A B) = Ad (sbo hG b q k A) (sbo hG b q k B) := so_nd _ _ _ _ _ _ (by simp)
@[simp] theorem so_Mu : sbo hG b q k (Mu A B) = Mu (sbo hG b q k A) (sbo hG b q k B) := so_nd _ _ _ _ _ _ (by simp)
@[simp] theorem so_Ch : sbo hG b q k (Ch A B) = Ch (sbo hG b q k A) (sbo hG b q k B) := so_nd _ _ _ _ _ _ (by simp)
@[simp] theorem so_Eq : sbo hG b q k (Eq' A B) = Eq' (sbo hG b q k A) (sbo hG b q k B) := so_nd _ _ _ _ _ _ (by simp)
@[simp] theorem so_Ne : sbo hG b q k (Ne' A B) = Ne' (sbo hG b q k A) (sbo hG b q k B) := so_nd _ _ _ _ _ _ (by simp)
@[simp] theorem so_An : sbo hG b q k (An A B) = An (sbo hG b q k A) (sbo hG b q k B) := so_nd _ _ _ _ _ _ (by simp)
@[simp] theorem so_Or : sbo hG b q k (Or' A B) = Or' (sbo hG b q k A) (sbo hG b q k B) := so_nd _ _ _ _ _ _ (by simp)
@[simp] theorem so_El : sbo hG b q k (El s X) = El (sbo hG b q k s) (sbo hG b q k X) := so_nd _ _ _ _ _ _ (by simp)
@[simp] theorem so_Nl : sbo hG b q k (Nl s X) = Nl (sbo hG b q k s) (sbo hG b q k X) := so_nd _ _ _ _ _ _ (by simp)
@[simp] theorem so_Al : sbo hG b q k (Al F) = Al (sbo hG b q (k + ic b 10) F) := so_qd _ _ _ _ _ (by simp)
@[simp] theorem so_Ex : sbo hG b q k (Ex' F) = Ex' (sbo hG b q (k + ic b 11) F) := so_qd _ _ _ _ _ (by simp)
@[simp] theorem so_Cm : sbo hG b q k (Cm F) = Cm (sbo hG b q (k + ic b 12) F) := so_qd _ _ _ _ _ (by simp)
@[simp] theorem so_As : sbo hG b q k (As F) = As (sbo hG b q (k + ic b 17) F) := so_qd _ _ _ _ _ (by simp)
@[simp] theorem so_Es : sbo hG b q k (Es F) = Es (sbo hG b q (k + ic b 18) F) := so_qd _ _ _ _ _ (by simp)
theorem ins_so (t x : 𝔐.N) : ins b t k x = sbo fn_insG b t k x := rfl
end
/-- G changes no leaf but the bound variables of the sort b. -/
def Lc (b : Bool) (G : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) : Prop := ∀ q k x (j : ℕ), hd x = L j → (L j : 𝔐.N) ≠ vl b → G (pair (vl b) q) k x = x
theorem lc_ins (b : Bool) : Lc b (insG (𝔐 := 𝔐)) := fun q k x j e h => by rw [insG, fst_pair, if_neg fun c => h (e ▸ c.1)]

/-- **Induction on formulas of S with one more number k**, which may grow by 1 where a variable is bound. -/
theorem w_indP {R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => R (v 0) (v 1) (v 2) (v 3)) (eq : ∀ k K J s t, Tm K s → Tm K t → R (Eq' s t) k K J ∧ R (Ne' s t) k K J)
    (el : ∀ k K J t X, Tm K t → St K J X → (∀ A, X = Cm A → ∀ b, R A (k + ic b 12) (K + 1) J) → R (El t X) k K J ∧ R (Nl t X) k K J)
    (an : ∀ k K J A B, Fm K J A → Fm K J B → R A k K J → R B k K J → R (An A B) k K J ∧ R (Or' A B) k K J)
    (al : ∀ k K J F, Fm (K + 1) J F → (∀ b, R F (k + ic b 10) (K + 1) J) → R (Al F) k K J ∧ R (Ex' F) k K J)
    (as : ∀ k K J F, Fm K (J + 1) F → (∀ b, R F (k + ic b 17) K (J + 1)) → R (As F) k K J ∧ R (Es F) k K J) {A K J : 𝔐.N} (f : Fm K J A) (k : 𝔐.N) : R A k K J := by
  have o (b : Bool) (j : ℕ) : (ic b j : 𝔐.N) ≤ 1 := by unfold ic; split_ifs <;> simp
  have key : ∀ A K J : 𝔐.N, Fm K J A → ∀ i, i < K + J + k + 1 → R A i K J := by
    have s1 {i K J : 𝔐.N} (b : Bool) (j : ℕ) (l : i < K + J + k + 1) : i + ic b j < K + 1 + J + k + 1 := by
      rw [show K + 1 + J + k + 1 = K + J + k + 1 + 1 by ring]; exact (add_le_add_right (o b j) i).trans_lt (add_lt_add_left l 1)
    have s2 {i K J : 𝔐.N} (b : Bool) (j : ℕ) (l : i < K + J + k + 1) : i + ic b j < K + (J + 1) + k + 1 := by
      rw [show K + (J + 1) + k + 1 = K + 1 + J + k + 1 by ring]; exact s1 b j l
    refine w_ind (R := fun A K J => ∀ i, i < K + J + k + 1 → R A i K J) (by have := fun {m} {a b c d : (Fin m → 𝔐.N) → 𝔐.N} => sig_ap4 (m := m) h (a := a) (b := b) (c := c) (d := d); gdd [this]) ?_ ?_ ?_ ?_ ?_
    · intro K J s t h h'; exact ⟨fun i _ => (eq i K J s t h h').1, fun i _ => (eq i K J s t h h').2⟩
    · intro K J t X h h' a
      have := fun i (l : i < K + J + k + 1) => el i K J t X h h' fun A e b => a A e _ (s1 b 12 l)
      exact ⟨fun i l => (this i l).1, fun i l => (this i l).2⟩
    · intro K J A B h h' a b; exact ⟨fun i l => (an i K J A B h h' (a i l) (b i l)).1, fun i l => (an i K J A B h h' (a i l) (b i l)).2⟩
    · intro K J F h a
      have := fun i (l : i < K + J + k + 1) => al i K J F h fun b => a _ (s1 b 10 l)
      exact ⟨fun i l => (this i l).1, fun i l => (this i l).2⟩
    · intro K J F h a
      have := fun i (l : i < K + J + k + 1) => as i K J F h fun b => a _ (s2 b 17 l)
      exact ⟨fun i l => (this i l).1, fun i l => (this i l).2⟩
  exact key A K J f k ((lt_succ _ _).mpr (lt_or_eq_of_le le_add_self))

section
variable {G : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {hG : Fn fun v : Fin 3 → 𝔐.N => G (v 0) (v 1) (v 2)} {b : Bool} {q k i j K J s t X A B F a : 𝔐.N}
theorem so_same (hl : Lc b G) {j : ℕ} (h : Lf (L j : 𝔐.N)) (e : (L j : 𝔐.N) ≠ vl b) : sbo hG b q k (nd j a 0) = nd j a 0 := by
  rw [so_lf (nd_ne _ _ _) (by rwa [hd_nd])]; exact hl _ _ _ j (hd_nd _ _ _) e
theorem so_cst (hl : Lc b G) : sbo hG b q k (cst a) = cst a := so_same hl (by simp) (by cases b <;> simp [vl])
theorem so_fv (hl : Lc b G) : sbo hG b q k (fv a) = fv a := so_same hl (by simp) (by cases b <;> simp [vl])
theorem so_fX (hl : Lc b G) : sbo hG b q k (fX a) = fX a := so_same hl (by simp) (by cases b <;> simp [vl])
theorem so_bv (hl : Lc true G) : sbo hG true q k (bv a) = bv a := so_same hl (by simp) (by simp [vl])
theorem so_bX (hl : Lc false G) : sbo hG false q k (bX a) = bX a := so_same hl (by simp) (by simp [vl])
/-- ¬ commutes with such an operation, on formulas; and the height of the quantifiers over sets stays. -/
theorem so_ng (h : Fm K J A) (k : 𝔐.N) : sbo hG b q k (ng A) = ng (sbo hG b q k A) ∧ sh (sbo hG b q k A) = sh A := by
  refine w_indP (R := fun A k _ _ => sbo hG b q k (ng A) = ng (sbo hG b q k A) ∧ sh (sbo hG b q k A) = sh A) (by gdd [(fn_sbo hG b).app3, fn_ng.app1, fn_sh.app1]) ?_ ?_ ?_ ?_ ?_ h k
  · intro k K J s t _ _; simp
  · intro k K J t X _ _ _; simp
  · intro k K J A B _ _ a b; simp [a, b]
  · intro k K J F _ a
    have e : (ic b 11 : 𝔐.N) = ic b 10 := by cases b <;> rfl
    simp [a, e]
  · intro k K J F _ a
    have e : (ic b 18 : 𝔐.N) = ic b 17 := by cases b <;> rfl
    simp [a, e]
/-- An operation on set variables does not change terms. -/
theorem so_tm (hl : Lc true G) (h : Tm K t) : sbo hG true q j t = t := by
  refine tm_ind (R := fun t _ => sbo hG true q j t = t) (by gdd [(fn_sbo hG true).app3]) ?_ ?_ ?_ ?_ ?_ t K h
  · intro _ _; exact so_cst hl
  · intro _ _; exact so_fv hl
  · intro _ _ _; exact so_bv hl
  · intro t _ _ a; simp [a]
  · intro s t _ _ _ a b; simp [a, b]
/-- **Which formulas come out**: for an operation on number variables and for one on set variables. -/
theorem fm_so (hl : Lc false G) (hT : ∀ k s, Tm (k + i) s → Tm k (sbo hG false q k s)) (h : Fm (k + i) J A) : Fm k J (sbo hG false q k A) := by
  refine w_indP (R := fun A k K J => K = k + i → Fm k J (sbo hG false q k A)) (by gdd [(fn_sbo hG false).app3, (sig_w _).ap3]) ?_ ?_ ?_ ?_ ?_ h k rfl
  · intro k K J s t h h'; rw [← forall_and]; rintro rfl; simp only [so_Eq, so_Ne, w_Eq, w_Ne]; exact ⟨⟨hT _ _ h, hT _ _ h'⟩, hT _ _ h, hT _ _ h'⟩
  · intro k K J t X h h' a; rw [← forall_and]; rintro rfl
    have : St k J (sbo hG false q k X) := by
      rcases sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, w⟩
      · rw [so_fX hl]; exact sw_fX.mpr rfl
      · rw [so_bX hl]; exact sw_bX.mpr l
      · rw [so_Cm]; exact sw_Cm.mpr ⟨by rw [(so_ng w _).2]; exact s, a A rfl false (by simp; ring)⟩
    simp only [so_El, so_Nl, w_El, w_Nl]; exact ⟨⟨hT _ _ h, this⟩, hT _ _ h, this⟩
  · intro k K J A B _ _ a b; rw [← forall_and]; intro e; simp only [so_An, so_Or, w_An, w_Or]; exact ⟨⟨a e, b e⟩, a e, b e⟩
  · intro k K J F _ a; rw [← forall_and]; rintro rfl
    have := a false (by simp; ring); simp only [so_Al, so_Ex, w_Al, w_Ex]; exact ⟨this, this⟩
  · intro k K J F _ a; rw [← forall_and]; rintro rfl
    have := a false (by simp); simp only [ic_n4, _root_.add_zero] at this; simp only [so_As, so_Es, w_As, w_Es, ic_n4, ic_n5, _root_.add_zero]; exact ⟨this, this⟩
theorem fm_soX (hl : Lc true G) (hS : ∀ k j a, a < j + i → St k j (sbo hG true q j (bX a))) (h : Fm K (j + i) A) : Fm K j (sbo hG true q j A) := by
  refine w_indP (R := fun A j K J => J = j + i → Fm K j (sbo hG true q j A)) (by gdd [(fn_sbo hG true).app3, (sig_w _).ap3]) ?_ ?_ ?_ ?_ ?_ h j rfl
  · intro j K J s t h h'; rw [← forall_and]; rintro rfl; simp only [so_Eq, so_Ne, w_Eq, w_Ne, so_tm hl h, so_tm hl h']; exact ⟨⟨h, h'⟩, h, h'⟩
  · intro j K J t X h h' a; rw [← forall_and]; rintro rfl
    have : St K j (sbo hG true q j X) := by
      rcases sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, w⟩
      · rw [so_fX hl]; exact sw_fX.mpr rfl
      · exact hS _ _ _ l
      · rw [so_Cm]; have := a A rfl true (by simp); exact sw_Cm.mpr ⟨by rw [(so_ng w _).2]; exact s, by simpa using this⟩
    simp only [so_El, so_Nl, w_El, w_Nl, so_tm hl h]; exact ⟨⟨h, this⟩, h, this⟩
  · intro k K J A B _ _ a b; rw [← forall_and]; intro e; simp only [so_An, so_Or, w_An, w_Or]; exact ⟨⟨a e, b e⟩, a e, b e⟩
  · intro j K J F _ a; rw [← forall_and]; rintro rfl
    have := a true (by simp); simp only [ic_s1, _root_.add_zero] at this; simp only [so_Al, so_Ex, w_Al, w_Ex, ic_s1, ic_s2, _root_.add_zero]; exact ⟨this, this⟩
  · intro j K J F _ a; rw [← forall_and]; rintro rfl
    have := a true (by simp; ring); simp only [so_As, so_Es, w_As, w_Es]; exact ⟨this, this⟩

/-! ### A term for a bound variable -/

theorem tm_ins {c : 𝔐.N} (hc : Tm 0 c) (k t : 𝔐.N) (h : Tm (k + 1) t) : Tm k (ins false c k t) := by
  refine tm_ind (R := fun t K => K = k + 1 → Tm k (ins false c k t)) (by gdd [(fn_ins _).app3, sig_tm.ap2]) ?_ ?_ ?_ ?_ ?_ t _ h rfl
  · intro _ _ _; rw [ins_cst]; exact tm_cst
  · intro _ _ _; rw [ins_fv]; exact tm_fv
  · intro a K l e; subst e; rw [ins_bv]; split_ifs with c'
    · exact tm_mono hc zero_le
    · exact tm_bv.mpr (((lt_succ _ _).mp l).resolve_right c')
  · intro t K _ a e; rw [ins_Sc]; exact tm_Sc.mpr (a e)
  · intro s t K _ _ a b; rw [← forall_and, ← forall_and]; intro e; rw [ins_Ad, ins_Mu, ins_Ch]; exact ⟨tm_Ad.mpr ⟨a e, b e⟩, tm_Mu.mpr ⟨a e, b e⟩, tm_Ch.mpr ⟨a e, b e⟩⟩
/-- A(c), and F(Y) for a set variable Y. -/
theorem fm_ins {c : 𝔐.N} (hc : Tm 0 c) (h : Fm (k + 1) J A) : Fm k J (ins false c k A) := fm_so (hG := fn_insG) (lc_ins false) (fun _ _ => tm_ins hc _ _) h
theorem fm_insX (a : 𝔐.N) (h : Fm K (j + 1) A) : Fm K j (ins true (fX a) j A) := by
  refine fm_soX (hG := fn_insG) (lc_ins true) (fun k j x l => ?_) h
  change St k j (ins true (fX a) j (bX x)); rw [ins_bX]; split_ifs with c
  · exact sw_fX.mpr rfl
  · exact sw_bX.mpr (((lt_succ _ _).mp l).resolve_right c)
theorem fm_ins0 {c : 𝔐.N} (hc : Tm 0 c) (h : Fm 1 0 A) : Fm 0 0 (ins false c 0 A) := fm_ins hc (by rwa [_root_.zero_add])
theorem fm_insX0 (a : 𝔐.N) (h : Fm 0 1 A) : Fm 0 0 (ins true (fX a) 0 A) := fm_insX a (by rwa [_root_.zero_add])
theorem ins_ng (h : Fm K J A) (c k : 𝔐.N) : ins b c k (ng A) = ng (ins b c k A) := (so_ng (hG := fn_insG) h k).1
end

/-! ### All open places at once -/

open Classical in
/-- At a leaf: the place i ≥ k of the sort of q gets the variable `snd q` − (i − k). -/
noncomputable def opnG (q k x : 𝔐.N) : 𝔐.N := if hd x = fst q ∧ k ≤ p1 x then (if fst q = L 2 then fv (mns (snd q) (mns (p1 x) k)) else fX (mns (snd q) (mns (p1 x) k))) else x
theorem fn_opnG : Fn fun v : Fin 3 → 𝔐.N => opnG (v 0) (v 1) (v 2) := by unfold opnG; gdd [fn_mns.app2]
/-- **Free variables of the sort b for all open places from k on**: q − (i − k) for the place i. -/
noncomputable def opn (b : Bool) (q k x : 𝔐.N) : 𝔐.N := sbo fn_opnG b q k x
theorem fn_opn (b : Bool) : Fn fun v : Fin 3 → 𝔐.N => opn b (v 0) (v 1) (v 2) := fn_sbo fn_opnG b
section
variable {b : Bool} {q r k i j K J s t X A B F a : 𝔐.N}
theorem lc_opn (b : Bool) : Lc b (opnG (𝔐 := 𝔐)) := fun q k x j e h => by rw [opnG, fst_pair, if_neg fun c => h (e ▸ c.1)]
open Classical in
theorem opn_lf {x : 𝔐.N} (x0 : x ≠ 0) (h : Lf (hd x)) : opn b q k x = if hd x = vl b ∧ k ≤ p1 x then vr b (mns q (mns (p1 x) k)) else x := by
  rw [opn, so_lf x0 h, opnG, fst_pair, snd_pair]; cases b <;> simp [vl, vr]
theorem lf_vr (c : Bool) : (vr c a : 𝔐.N) ≠ 0 ∧ Lf (hd (vr c a)) ∧ hd (vr c a) ≠ vl b := by cases c <;> cases b <;> simp [vr, vl, nd_ne]
theorem op_vr (c : Bool) (x : 𝔐.N) : opn b q k (vr c a) = vr c a ∧ ins b x k (vr c a) = vr c a := by
  obtain ⟨h, h', h''⟩ := lf_vr (𝔐 := 𝔐) (a := a) (b := b) c
  exact ⟨by rw [opn_lf h h', if_neg fun c => h'' c.1], by rw [ins_lf h h', insG, fst_pair, if_neg fun c => h'' c.1]⟩
theorem opn_bv : opn false q k (bv a) = open Classical in if k ≤ a then fv (mns q (mns a k)) else bv a := by rw [opn_lf (nd_ne _ _ _) (by simp)]; simp [vl, vr]
theorem opn_bX : opn true q k (bX a) = open Classical in if k ≤ a then fX (mns q (mns a k)) else bX a := by rw [opn_lf (nd_ne _ _ _) (by simp)]; simp [vl, vr]
/-- The two sorts do not disturb each other. -/
theorem opn_comm (x k j : 𝔐.N) : opn false q k (opn true r j x) = opn true r j (opn false q k x) := by
  have key : ∀ x p : 𝔐.N, opn false q (fst p) (opn true r (snd p) x) = opn true r (snd p) (opn false q (fst p) x) := by
    refine sb_ind (R := fun x p => opn false q (fst p) (opn true r (snd p) x) = opn true r (snd p) (opn false q (fst p) x)) (by gdd [(fn_opn _).app3]) ?_ ?_ ?_ ?_ ?_
    · intro _; simp [opn]
    · intro x p x0 h
      have v : (vl true : 𝔐.N) ≠ vl false := by simp [vl]
      by_cases c : hd x = vl true
      · have e : opn false q (fst p) x = x := by rw [opn_lf x0 h, if_neg fun d => v (c.symm.trans d.1)]
        rw [e, opn_lf (b := true) x0 h]; split_ifs
        · exact (op_vr true 0).1
        · exact e
      · have e : opn true r (snd p) x = x := by rw [opn_lf x0 h, if_neg fun d => c d.1]
        rw [e, opn_lf (b := false) x0 h]; split_ifs
        · exact (op_vr false 0).1.symm
        · exact e.symm
    · intro x p x0 h a b; unfold opn at a b ⊢
      rw [so_bin x0 h, so_bin ndN_ne (by rwa [hd_ndN]), so_bin x0 h, so_bin ndN_ne (by rwa [hd_ndN])]; simp only [hd_ndN, p1_ndN, p2_ndN]; rw [a, b]
    · intro x p x0 h a; unfold opn at a ⊢
      obtain ⟨j, e, h'⟩ := h.lab
      rw [e] at h
      have := a (pair (fst p + ic false j) (snd p + ic true j))
      rw [fst_pair, snd_pair] at this
      rw [so_qu x0 e h, so_qu x0 e h, so_qd _ _ _ _ _ h, so_qd _ _ _ _ _ h, this]
    · intro x p h1 h2 h3; unfold opn; rw [so_junk h1 h2 h3, so_junk h1 h2 h3]; simp
  have := key x (pair k j); rwa [fst_pair, snd_pair] at this
/-- **One more place.** -/
theorem ins_opn (x k : 𝔐.N) : ins b (vr b (q + 1)) k (opn b q (k + 1) x) = opn b (q + 1) k x := by
  refine sb_ind (R := fun x k => ins b (vr b (q + 1)) k (opn b q (k + 1) x) = opn b (q + 1) k x) (by gdd [(fn_opn b).app3, (fn_ins b).app3]) ?_ ?_ ?_ ?_ ?_ x k
  · intro _; simp [opn]
  · intro x k x0 h
    rw [opn_lf x0 h, opn_lf x0 h]
    by_cases c : hd x = vl b
    · have g (y : 𝔐.N) : ins b y k x = if p1 x = k then y else x := by rw [ins_lf x0 h, insG]; simp [c]
      rcases lt_trichotomy (p1 x) k with l | l | l
      · rw [if_neg fun d => (l.trans_le (le_self_add.trans d.2)).false, if_neg fun d => (l.trans_le d.2).false, g, if_neg l.ne]
      · have e : mns k k = 0 := by have := mns_of k 0; rwa [_root_.add_zero] at this
        have e' : mns (q + 1) 0 = q + 1 := by have := mns_of 0 (q + 1); rwa [_root_.zero_add] at this
        rw [if_neg fun d => ((lt_succ_self k).trans_le (d.2.trans l.le)).false, if_pos ⟨c, l.ge⟩, g, if_pos l, l, e, e']
      · obtain ⟨d, hd'⟩ := (lt_iff _ _).mp l
        rw [if_pos ⟨c, succ_le l⟩, if_pos ⟨c, l.le⟩, (op_vr (q := q) b _).2, hd', show mns (k + d + 1) (k + 1) = d by rw [show k + d + 1 = k + 1 + d by ring, mns_of],
          show mns (k + d + 1) k = d + 1 by rw [show k + d + 1 = k + (d + 1) by ring, mns_of], mns_succ q d]
    · rw [if_neg fun d => c d.1, if_neg fun d => c d.1, ins_lf x0 h, insG, fst_pair, if_neg fun d => c d.1]
  · intro x k x0 h a b'; unfold opn at a b' ⊢; rw [ins_so] at a b' ⊢
    rw [so_bin x0 h, so_bin ndN_ne (by rwa [hd_ndN]), so_bin x0 h]; simp only [hd_ndN, p1_ndN, p2_ndN]; rw [a, b']
  · intro x k x0 h a; unfold opn at a ⊢; rw [ins_so]
    obtain ⟨j, e, h'⟩ := h.lab
    rw [e] at h
    have := a (k + ic b j); rw [ins_so] at this
    rw [so_qu x0 e h, so_qu x0 e h, so_qd _ _ _ _ _ h, show k + 1 + ic b j = k + ic b j + 1 by ring, this]
  · intro x k h1 h2 h3; unfold opn; rw [so_junk h1 h2 h3, so_junk h1 h2 h3]; simp
/-- The variables that come in have numbers up to q. -/
theorem oc_opn {c : Bool} (x k : 𝔐.N) : Oc (vr c i) (opn b q k x) → Oc (vr c i) x ∨ (c = b ∧ i ≤ q) := by
  by_cases H : c = b ∧ i ≤ q
  · exact fun _ => .inr H
  refine sb_ind (R := fun x k => Oc (vr c i) (opn b q k x) → Oc (vr c i) x ∨ (c = b ∧ i ≤ q)) (by simp only [H, or_false]; gdd [sig_oc.ap2, (fn_opn b).app3]) ?_ ?_ ?_ ?_ ?_ x k
  · intro _ h; left; simpa [opn] using h
  · intro x k x0 h
    rw [opn_lf x0 h]; split_ifs with d
    · intro o; right
      have : i = mns q (mns (p1 x) k) ∧ c = b := by
        cases b
        · have := vr_inj.1 (oc_fv.mp o); exact ⟨this.1.symm, this.2⟩
        · have := vr_inj.2 (oc_fX.mp o); exact ⟨this.1.symm, this.2⟩
      exact ⟨this.2, this.1.trans_le (mns_le _ _)⟩
    · exact .inl
  · intro x k x0 h a b' o; unfold opn at a b' o
    have nl : ∀ j : ℕ, hd x = L j → ¬ Lf (L j : 𝔐.N) := fun j e l => h.nlf (e ▸ l)
    rw [so_bin x0 h, oc_iff] at o; simp only [hd_ndN, p1_ndN, p2_ndN] at o
    rcases o.2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, o | o⟩ | ⟨e, -⟩
    · exact absurd (by simp) (nl _ e)
    · exact absurd (by simp) (nl _ e)
    · exact (a o).imp_left fun o => oc_iff.mpr ⟨x0, .inr (.inr (.inl ⟨h, .inl o⟩))⟩
    · exact (b' o).imp_left fun o => oc_iff.mpr ⟨x0, .inr (.inr (.inl ⟨h, .inr o⟩))⟩
    · exact absurd h e.nbin
  · intro x k x0 h a o; unfold opn at a o
    obtain ⟨j, e, h'⟩ := h.lab
    rw [so_qu x0 e (e ▸ h), oc_qd (e ▸ h)] at o
    exact (a _ o).imp_left fun o => oc_iff.mpr ⟨x0, .inr (.inr (.inr ⟨h, o⟩))⟩
  · intro x k h1 h2 h3 o; unfold opn at o; rw [so_junk h1 h2 h3] at o; exact absurd o oc_zero
theorem tm_opn (k t : 𝔐.N) (h : Tm K t) : Tm k (opn false q k t) := by
  refine tm_ind (R := fun t _ => Tm k (opn false q k t)) (by gdd [(fn_opn _).app3, sig_tm.ap2]) ?_ ?_ ?_ ?_ ?_ t K h
  · intro _ _; rw [opn, so_cst (lc_opn _)]; exact tm_cst
  · intro _ _; rw [opn, so_fv (lc_opn _)]; exact tm_fv
  · intro a _ _; rw [opn_bv]; split_ifs with l; exacts [tm_fv, tm_bv.mpr (not_le.mp l)]
  · intro t _ _ a; unfold opn at a ⊢; rw [so_Sc]; exact tm_Sc.mpr a
  · intro s t _ _ _ a b; unfold opn at a b ⊢; rw [so_Ad, so_Mu, so_Ch]; exact ⟨tm_Ad.mpr ⟨a, b⟩, tm_Mu.mpr ⟨a, b⟩, tm_Ch.mpr ⟨a, b⟩⟩
/-- **All places filled.** -/
noncomputable def opnA (q r x : 𝔐.N) : 𝔐.N := opn false q 0 (opn true r 0 x)
theorem fn_opnA : Fn fun v : Fin 3 → 𝔐.N => opnA (v 0) (v 1) (v 2) := by unfold opnA; gdd [(fn_opn _).app3]
theorem fm_opnX (h : Fm K (j + i) A) : Fm K j (opn true q j A) := by
  refine fm_soX (lc_opn true) (fun k j x _ => ?_) h
  change St k j (opn true q j (bX x)); rw [opn_bX]; split_ifs with l
  exacts [sw_fX.mpr rfl, sw_bX.mpr (not_le.mp l)]
theorem fm_opnN (h : Fm (k + i) J A) : Fm k J (opn false q k A) := fm_so (lc_opn false) (fun _ _ => tm_opn _ _) h
theorem fm_opnA (h : Fm K J A) : Fm 0 0 (opnA q r A) := fm_opnN (i := K) (by rw [_root_.zero_add]; exact fm_opnX (i := J) (by rwa [_root_.zero_add]))
theorem opnT_id (h : Tm K t) : opn false q K t = t := by
  refine tm_ind (R := fun t K => opn false q K t = t) (by gdd [(fn_opn _).app3]) ?_ ?_ ?_ ?_ ?_ t K h
  · intro _ _; rw [opn, so_cst (lc_opn _)]
  · intro _ _; rw [opn, so_fv (lc_opn _)]
  · intro a _ l; rw [opn_bv, if_neg (not_le.mpr l)]
  · intro t _ _ a; unfold opn at a ⊢; rw [so_Sc, a]
  · intro s t _ _ _ a b; unfold opn at a b ⊢; rw [so_Ad, so_Mu, so_Ch, a, b]; exact ⟨rfl, rfl, rfl⟩
/-- Without open places nothing changes. -/
theorem opn_id (h : Fm K J A) : opn false q K A = A ∧ opn true q J A = A := by
  have N {K t : 𝔐.N} (h : Tm K t) : sbo fn_opnG false q K t = t := opnT_id h
  have T {K J t : 𝔐.N} (h : Tm K t) : sbo fn_opnG true q J t = t := so_tm (lc_opn _) h
  refine w_ind (R := fun A K J => opn false q K A = A ∧ opn true q J A = A) (by gdd [(fn_opn _).app3]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro K J s t h h'; unfold opn; simp only [so_Eq, so_Ne]; rw [N h, N h', T h, T h']; simp
  · intro K J t X h h' a
    have : sbo fn_opnG false q K X = X ∧ sbo fn_opnG true q J X = X := by
      rcases sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, w⟩
      · exact ⟨so_fX (lc_opn _), so_fX (lc_opn _)⟩
      · refine ⟨so_bX (lc_opn _), ?_⟩
        change opn true q J (bX x) = _; rw [opn_bX, if_neg (not_le.mpr l)]
      · have := a A rfl; unfold opn at this; rw [so_Cm, so_Cm, ic_n3, ic_s3, _root_.add_zero, this.1, this.2]; exact ⟨rfl, rfl⟩
    unfold opn; simp only [so_El, so_Nl]; rw [N h, T h, this.1, this.2]; simp
  · intro K J A B _ _ a b; unfold opn at a b ⊢; simp [a, b]
  · intro K J F _ a; unfold opn at a ⊢; simp [a]
  · intro K J F _ a; unfold opn at a ⊢; simp [a]
theorem opnA_id (h : Fm 0 0 A) : opnA q r A = A := by rw [opnA, (opn_id h).2, (opn_id h).1]
theorem opnA_ng (h : Fm K J A) : opnA q r (ng A) = ng (opnA q r A) := by
  have h' := (so_ng (hG := fn_opnG) (b := true) (q := r) h 0).1
  have h2 : Fm K 0 (opn true r 0 A) := fm_opnX (i := J) (by rwa [_root_.zero_add])
  unfold opnA; rw [show opn true r 0 (ng A) = ng (opn true r 0 A) from h']; exact (so_ng h2 0).1
/-- The instance of ∀xF with a new variable, all places filled, is F with all places filled; the same for ∀X. -/
theorem opnA_Al : opnA q r (Al F) = Al (opn false q (0 + 1) (opn true r 0 F)) ∧ ins false (fv (q + 1)) 0 (opn false q (0 + 1) (opn true r 0 F)) = opnA (q + 1) r F :=
  ⟨by simp [opnA, opn], ins_opn (b := false) _ _⟩
theorem opnA_As : opnA q r (As F) = As (opn false q 0 (opn true r (0 + 1) F)) ∧ ins true (fX (r + 1)) 0 (opn false q 0 (opn true r (0 + 1) F)) = opnA q (r + 1) F :=
  ⟨by simp [opnA, opn], by rw [opn_comm]; exact (ins_opn (b := true) _ _).trans (opn_comm _ _ _).symm⟩
end

/-! ### A, ¬A -/

section
variable {A B F X a s t q r : 𝔐.N}
theorem idn_neg (h : DV V {A, ng A}) (f : Fm 0 0 A) : DV V {ng A, ng (ng A)} := by rw [(w_ng _ _ _ f).2.1]; exact h.mono (by intro X; simp; tauto)
theorem idn_or (h : DV V {A, ng A}) (k : DV V {B, ng B}) (f : Fm 0 0 A) (g : Fm 0 0 B) : DV V {Or' A B, ng (Or' A B)} := by
  rw [ng_Or]
  refine DV.or (Γ := {_}) ?_ (w_Or.mpr ⟨f, g⟩)
  exact (DV.and (Γ := {A, B}) (h.mono (by intro X; simp; tauto)) (k.mono (by intro X; simp; tauto)) (w_An.mpr ⟨(w_ng _ _ _ f).1, (w_ng _ _ _ g).1⟩)).mono (by intro X; simp; tauto)
theorem idn_al (h : DV V {ins false (fv a) 0 F, ng (ins false (fv a) 0 F)}) (f : Fm (0 + 1) 0 F) (o : ¬ Oc (fv a) F) : DV V {Al F, ng (Al F)} := by
  rw [ng_Al]
  have E := DV.exi (A := ng F) (t := fv a) (Γ := {ins false (fv a) 0 F}) (by rw [ins_ng f]; exact h.mono (by intro X; simp; tauto)) (w_Ex.mpr (w_ng _ _ _ f).1) tm_fv
  exact DV.all (Γ := {Ex' (ng F)}) (E.mono (by intro X; simp; tauto)) (w_Al.mpr f) o fun X hX => by rw [Set.mem_singleton_iff.mp hX, oc_Ex, oc_ng _ _ _ f]; exact o
theorem idn_as (h : DV V {ins true (fX a) 0 F, ng (ins true (fX a) 0 F)}) (f : Fm 0 (0 + 1) F) (o : ¬ Oc (fX a) F) : DV V {As F, ng (As F)} := by
  rw [ng_As]
  have E := DV.exs (F := ng F) (T := fX a) (Γ := {ins true (fX a) 0 F}) (by rw [ins_ng f]; exact h.mono (by intro X; simp; tauto)) (w_Es.mpr (w_ng _ _ _ f).1) (sw_fX.mpr rfl)
  exact DV.als (Γ := {Es (ng F)}) (E.mono (by intro X; simp; tauto)) (w_As.mpr f) o fun X hX => by rw [Set.mem_singleton_iff.mp hX, oc_Es, oc_ng _ _ _ f]; exact o
theorem idn_eq (hs : Tm 0 s) (ht : Tm 0 t) : DV V {Eq' s t, ng (Eq' s t)} := by
  rw [ng_Eq]; exact DV.ax (u := cst 0) (v := cst 0) 0 (.inl rfl) hs ht tm_zero tm_zero fun X m => by simpa [axl] using m
/-- t ∈ X, t ∉ X for a set variable or set term X, from `dXs` and t = t. -/
theorem idn_el (ht : Tm 0 t) (hX : St 0 0 X) : DV V {El t X, ng (El t X)} := by
  rw [ng_El]
  refine DV.cut (C := Eq' t t) ?_ ?_ (w_Eq.mpr ⟨ht, ht⟩)
  · exact DV.ax (t := cst 0) (u := cst 0) (v := cst 0) 1 (by simp [Ix]) ht tm_zero tm_zero tm_zero fun X m => by simp [axl] at m ⊢; exact .inl m
  · rw [ng_Eq]; exact (DV.xs ht ht hX).mono (by intro X; simp; tauto)
theorem dv_iff {A B : 𝔐.N} : DV V {A, B} ↔ ∃ e, Der V e ∧ ∀ X, X < need e → Mem X (need e) → X = A ∨ X = B :=
  exists_congr fun _ => and_congr_right fun _ => ⟨fun h X _ m => h X m, fun h X m => h X (mem_lt m) m⟩
end

/-- **Induction for "there is e"**, for the pairs x, k with Q x k; these k are below D. It is Σ⁰₁ induction with Σ⁰₁ collection. -/
theorem ex_indQ {Q : 𝔐.N → 𝔐.N → Prop} {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hQ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1)) (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) (D : 𝔐.N) (hD : ∀ x k, Q x k → k < D)
    (s : ∀ x, (∀ y, y < x → ∀ k, Q y k → ∃ e, R y k e) → ∀ k, Q x k → ∃ e, R x k e) (x k : 𝔐.N) (l : Q x k) : ∃ e, R x k e := by
  have key : ∀ n, ∃ B, ∀ x, x < n → ∀ k, k < D → ∃ e, e < B ∧ (Q x k → R x k e) := by
    refine RCA0.induction (fun n => ∃ B, ∀ x, x < n → ∀ k, k < D → ∃ e, e < B ∧ (Q x k → R x k e)) (Sig1.mk (R := fun v B => ∀ x, x < v 0 → ∀ k, k < D → ∃ e, e < B ∧ (Q x k → R x k e)) (by gdd [h.ap3, hQ.ap2])) ⟨0, fun x l => absurd l (RCA0.not_lt_zero x)⟩ ?_
    rintro n ⟨B, hB⟩
    obtain ⟨B', hB'⟩ := bounding (R := fun k e => Q n k → R n k e) (Sig0.sig1 (by gdd [h.ap3, hQ.ap2])) D fun k _ => by
      by_cases l : Q n k
      · obtain ⟨e, r⟩ := s n (fun y ly k lk => by
          obtain ⟨e, -, r⟩ := hB y ly k (hD _ _ lk)
          exact ⟨e, r lk⟩) k l
        exact ⟨e, fun _ => r⟩
      · exact ⟨0, fun l' => absurd l' l⟩
    refine ⟨B + B', fun x lx k lk => ?_⟩
    rcases (lt_succ _ _).mp lx with lx | rfl
    · obtain ⟨e, l, r⟩ := hB x lx k lk
      exact ⟨e, l.trans_le le_self_add, r⟩
    · obtain ⟨e, l, r⟩ := hB' k lk
      exact ⟨e, l.trans_le le_add_self, r⟩
  obtain ⟨B, hB⟩ := key (x + 1)
  obtain ⟨e, -, r⟩ := hB x (lt_succ_self x) k (hD _ _ l)
  exact ⟨e, r l⟩

/-- **S derives A, ¬A for every formula A**, also with set terms and quantifiers over sets. -/
theorem idn_fm {A : 𝔐.N} (h : Fm 0 0 A) : DV V {A, ng A} := by
  let C := A + A
  let Q : 𝔐.N → 𝔐.N → Prop := fun x p => p = pair (pair (fst (fst p)) (snd (fst p))) (pair (fst (snd p)) (snd (snd p))) ∧ (fst (fst p) + x ≤ C ∧ snd (fst p) + x ≤ C) ∧ fst (snd p) + x ≤ C ∧ snd (snd p) + x ≤ C
  let R : 𝔐.N → 𝔐.N → 𝔐.N → Prop := fun x p e => Fm (fst (snd p)) (snd (snd p)) x → x ≤ fst (fst p) → x ≤ snd (fst p) →
    Der V e ∧ ∀ X, X < need e → Mem X (need e) → X = opnA (fst (fst p)) (snd (fst p)) x ∨ X = ng (opnA (fst (fst p)) (snd (fst p)) x)
  suffices S : ∀ x, (∀ y, y < x → ∀ k, Q y k → ∃ e, R y k e) → ∀ k, Q x k → ∃ e, R x k e by
    obtain ⟨e, r⟩ := ex_indQ (Q := Q) (R := R) (by simp only [Q]; gdd) (by simp only [R]; gdd [(sig_w _).ap3, sig_der.ap2, fn_need.app1, sig_mem.ap2, fn_opnA.app3, fn_ng.app1]) (pair (pair C C) (pair C C) + 1)
      (fun x k l => (lt_succ _ _).mpr (lt_or_eq_of_le (by
        rw [l.1]; exact pair_mono (pair_mono (le_self_add.trans l.2.1.1) (le_self_add.trans l.2.1.2)) (pair_mono (le_self_add.trans l.2.2.1) (le_self_add.trans l.2.2.2))))) S A (pair (pair A A) (pair 0 0))
      (by simp only [Q, fst_pair, snd_pair, _root_.zero_add]; exact ⟨trivial, ⟨le_rfl, le_rfl⟩, le_self_add, le_self_add⟩)
    simp only [R, fst_pair, snd_pair] at r
    have := dv_iff.mpr ⟨e, r h le_rfl le_rfl⟩
    rwa [opnA_id h] at this
  intro x ih p lp
  obtain ⟨q, r, K, J, rfl⟩ : ∃ q r K J, p = pair (pair q r) (pair K J) := ⟨_, _, _, _, lp.1⟩
  simp only [Q, fst_pair, snd_pair] at lp
  obtain ⟨-, ⟨lq, lr⟩, lK, lJ⟩ := lp
  by_cases H : Fm K J x ∧ x ≤ q ∧ x ≤ r
  swap
  · exact ⟨0, fun a b c => H (by simp only [fst_pair, snd_pair] at a b c; exact ⟨a, b, c⟩) |>.elim⟩
  obtain ⟨f, xq, xr⟩ := H
  suffices D : DV V {opnA q r x, ng (opnA q r x)} by
    obtain ⟨e, r⟩ := dv_iff.mp D
    exact ⟨e, fun _ _ _ => by simpa only [fst_pair, snd_pair] using r⟩
  have ih : ∀ y, y < x → ∀ q r K J, q + y ≤ C → r + y ≤ C → K + y ≤ C → J + y ≤ C → Fm K J y → y ≤ q → y ≤ r → DV V {opnA q r y, ng (opnA q r y)} := fun y l q r K J a b c d f g g' => by
    obtain ⟨e, h⟩ := ih y l (pair (pair q r) (pair K J)) (by simp only [Q, fst_pair, snd_pair]; exact ⟨trivial, ⟨a, b⟩, c, d⟩)
    simp only [R, fst_pair, snd_pair] at h
    exact dv_iff.mpr ⟨e, h f g g'⟩
  have x0 : x ≠ 0 := by rintro rfl; have := w_iff.mp f; simp [WT, eq_comm (a := (0 : 𝔐.N))] at this
  have l1 := p1_lt x0
  have l2 := p2_lt x0
  have m {n y : 𝔐.N} (l : y < x) (a : n + x ≤ C) : n + y ≤ C := (add_le_add_right l.le n).trans a
  have s1 {n : 𝔐.N} (a : n + x ≤ C) : n + 1 + p1 x ≤ C := by rw [add_assoc, add_comm 1]; exact (add_le_add_right (succ_le l1) n).trans a
  have i1 : Fm K J (p1 x) → DV V {opnA q r (p1 x), ng (opnA q r (p1 x))} := fun f => ih _ l1 q r K J (m l1 lq) (m l1 lr) (m l1 lK) (m l1 lJ) f (l1.le.trans xq) (l1.le.trans xr)
  have i2 : Fm K J (p2 x) → DV V {opnA q r (p2 x), ng (opnA q r (p2 x))} := fun f => ih _ l2 q r K J (m l2 lq) (m l2 lr) (m l2 lK) (m l2 lJ) f (l2.le.trans xq) (l2.le.trans xr)
  have i3 : Fm (K + 1) J (p1 x) → DV V {opnA (q + 1) r (p1 x), ng (opnA (q + 1) r (p1 x))} := fun f => ih _ l1 _ _ _ _ (s1 lq) (m l1 lr) (s1 lK) (m l1 lJ) f ((l1.le.trans xq).trans le_self_add) (l1.le.trans xr)
  have i4 : Fm K (J + 1) (p1 x) → DV V {opnA q (r + 1) (p1 x), ng (opnA q (r + 1) (p1 x))} := fun f => ih _ l1 _ _ _ _ (m l1 lq) (s1 lr) (m l1 lK) (s1 lJ) f (l1.le.trans xq) ((l1.le.trans xr).trans le_self_add)
  -- for the dual signs: the statement for ¬x gives the one for x
  have dual {y : 𝔐.N} (hy : Fm K J y) (e : x = ng y) (h : DV V {opnA q r y, ng (opnA q r y)}) : DV V {opnA q r x, ng (opnA q r x)} := by rw [e, opnA_ng hy]; exact idn_neg h (fm_opnA hy)
  have al {y : 𝔐.N} (f : Fm (K + 1) J y) (i3 : DV V {opnA (q + 1) r y, ng (opnA (q + 1) r y)}) (n : ¬ Oc (vr false (q + 1)) y) : DV V {opnA q r (Al y), ng (opnA q r (Al y))} := by
    have F : Fm 0 0 (opnA q r (Al y)) := fm_opnA (K := K) (J := J) (w_Al.mpr f)
    rw [opnA_Al.1] at F ⊢
    refine idn_al (a := q + 1) (by rw [opnA_Al.2]; exact i3) (w_Al.mp F) fun o => ?_
    rcases oc_opn (c := false) (b := false) _ _ o with o | ⟨-, o⟩
    · rcases oc_opn (c := false) (b := true) _ _ o with o | ⟨o, -⟩
      · exact n o
      · cases o
    · exact ((lt_succ_self q).trans_le o).false
  have as {y : 𝔐.N} (f : Fm K (J + 1) y) (i4 : DV V {opnA q (r + 1) y, ng (opnA q (r + 1) y)}) (n : ¬ Oc (vr true (r + 1)) y) : DV V {opnA q r (As y), ng (opnA q r (As y))} := by
    have F : Fm 0 0 (opnA q r (As y)) := fm_opnA (K := K) (J := J) (w_As.mpr f)
    rw [opnA_As.1] at F ⊢
    refine idn_as (a := r + 1) (by rw [opnA_As.2]; exact i4) (w_As.mp F) fun o => ?_
    rcases oc_opn (c := true) (b := false) _ _ o with o | ⟨o, -⟩
    · rcases oc_opn (c := true) (b := true) _ _ o with o | ⟨-, o⟩
      · exact n o
      · exact ((lt_succ_self r).trans_le o).false
    · cases o
  have n1 : ¬ Oc (vr false (q + 1)) (p1 x) := oc_new false ((l1.le.trans xq).trans le_self_add)
  have n2 : ¬ Oc (vr true (r + 1)) (p1 x) := oc_new true ((l1.le.trans xr).trans le_self_add)
  rcases w_iff.mp f with ⟨c, w1, w2⟩ | ⟨c, w1, w2⟩ | ⟨c, w1, w2⟩ | ⟨c, w1⟩ | ⟨c, w1⟩
  · have g : Fm K J (Eq' (p1 x) (p2 x)) := w_Eq.mpr ⟨w1, w2⟩
    have F : Fm 0 0 (opnA q r (Eq' (p1 x) (p2 x))) := fm_opnA g
    have e : opnA q r (Eq' (p1 x) (p2 x)) = Eq' (opnA q r (p1 x)) (opnA q r (p2 x)) := by simp [opnA, opn]
    have D : DV V {opnA q r (Eq' (p1 x) (p2 x)), ng (opnA q r (Eq' (p1 x) (p2 x)))} := by rw [e] at F ⊢; exact idn_eq (w_Eq.mp F).1 (w_Eq.mp F).2
    rcases c with c | c
    · rwa [← c] at D
    · exact dual g (by rw [ng_Eq]; exact c) D
  · have g : Fm K J (El (p1 x) (p2 x)) := w_El.mpr ⟨w1, w2⟩
    have F : Fm 0 0 (opnA q r (El (p1 x) (p2 x))) := fm_opnA g
    have e : opnA q r (El (p1 x) (p2 x)) = El (opnA q r (p1 x)) (opnA q r (p2 x)) := by simp [opnA, opn]
    have D : DV V {opnA q r (El (p1 x) (p2 x)), ng (opnA q r (El (p1 x) (p2 x)))} := by rw [e] at F ⊢; exact idn_el (w_El.mp F).1 (w_El.mp F).2
    rcases c with c | c
    · rwa [← c] at D
    · exact dual g (by rw [ng_El]; exact c) D
  · have f1 : Fm 0 0 (opnA q r (p1 x)) := fm_opnA w1
    have f2 : Fm 0 0 (opnA q r (p2 x)) := fm_opnA w2
    rcases c with c | c
    · have := idn_neg (idn_or (idn_neg (i1 w1) f1) (idn_neg (i2 w2) f2) (w_ng _ _ _ f1).1 (w_ng _ _ _ f2).1) (w_Or.mpr ⟨(w_ng _ _ _ f1).1, (w_ng _ _ _ f2).1⟩)
      rw [ng_Or, (w_ng _ _ _ f1).2.1, (w_ng _ _ _ f2).2.1] at this
      rw [show opnA q r x = An (opnA q r (p1 x)) (opnA q r (p2 x)) by conv_lhs => rw [c]
                                                                      simp [opnA, opn]]
      exact this
    · rw [show opnA q r x = Or' (opnA q r (p1 x)) (opnA q r (p2 x)) by conv_lhs => rw [c]
                                                                       simp [opnA, opn]]
      exact idn_or (i1 w1) (i2 w2) f1 f2
  · rcases c with c | c
    · have := al w1 (i3 w1) n1; rwa [← c] at this
    · have w := w_ng _ _ _ w1
      exact dual (y := Al (ng (p1 x))) (w_Al.mpr w.1) (by rw [ng_Al, w.2.1]; exact c) (al w.1 (by rw [opnA_ng w1]; exact idn_neg (i3 w1) (fm_opnA w1)) (by rwa [oc_ng _ _ _ w1]))
  · rcases c with c | c
    · have := as w1 (i4 w1) n2; rwa [← c] at this
    · have w := w_ng _ _ _ w1
      exact dual (y := As (ng (p1 x))) (w_As.mpr w.1) (by rw [ng_As, w.2.1]; exact c) (as w.1 (by rw [opnA_ng w1]; exact idn_neg (i4 w1) (fm_opnA w1)) (by rwa [oc_ng _ _ _ w1]))

/-! ### The rules for → -/

section
variable {Γ : Set 𝔐.N} {A B : 𝔐.N}
theorem F0.ng (a : Fm 0 0 A) : Fm 0 0 (ng A) := (w_ng _ _ _ a).1
theorem DV.idn (a : Fm 0 0 A) (h : A ∈ Γ) (h' : Fsp.ng A ∈ Γ) : DV V Γ := (idn_fm a).mono (by rintro X (rfl | rfl); exacts [h, h'])
/-- → on the right. -/
theorem DV.impI (h : DV V (insert (Fsp.ng A) (insert B Γ))) (a : Fm 0 0 A) (b : Fm 0 0 B) : DV V (insert (Or' (Fsp.ng A) B) Γ) := h.or (w_Or.mpr ⟨F0.ng a, b⟩)
/-- → on the left. -/
theorem DV.impL (h : DV V (insert A Γ)) (k : DV V (insert (Fsp.ng B) Γ)) (a : Fm 0 0 A) (b : Fm 0 0 B) : DV V (insert (Fsp.ng (Or' (Fsp.ng A) B)) Γ) := by
  rw [ng_Or, (w_ng _ _ _ a).2.1]; exact h.and k (w_An.mpr ⟨a, F0.ng b⟩)
/-- From A → B to ¬A, B. -/
theorem DV.impE (h : DV V (insert (Or' (Fsp.ng A) B) Γ)) (a : Fm 0 0 A) (b : Fm 0 0 B) : DV V (insert (Fsp.ng A) (insert B Γ)) := by
  refine DV.cut (C := Or' (Fsp.ng A) B) (h.mono (by intro X; simp; tauto)) (DV.impL ?_ ?_ a b) (w_Or.mpr ⟨F0.ng a, b⟩)
  · exact DV.idn a (by simp) (by simp)
  · exact DV.idn b (by simp) (by simp)
end
end LogicUnity.CrossRepo.WeakBase.Fsp.Tib
