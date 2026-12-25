import LogicUnity.CrossRepo.RoadWeakBaseFinGamVal
import LogicUnity.CrossRepo.RoadWeakBaseSepKFal

/-!
# WEAK BASE, transfinite induction along the system M_ℓ with heights in M_Γ: the rule

Made by a script (`finite-tapes-strength/scratch/mk.py`) from the module `RoadWeakBaseFinTapNd`, with the same names, in the namespace `Ftg`. The heights are sums of atoms of M_Γ (`RoadWeakBaseFinGamSum`) instead of M_ℓ.
The function symbol χ gives 1 if the height of the first number is below that of the second (`kLt`); the number n + 1 stands for the member n of the system M_ℓ, the number 0 for a point above all of M_ℓ. So transfinite induction up to 0 is induction along M_ℓ.
* `NN`: the code of ¬U, U: ∀x ∀y (Λ(y,x) → Sy ≺ Sx), Λ(y,x) is `Gts.SepK.lam`, "y and x are in M_ℓ and y is before x".
* **`ti_all`**: the rule TI of `Gts.SepK`, with ¬U in the end sequent.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ftg.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (L_zero L_succ L_lt')
open LogicUnity.CrossRepo.WeakBase.Unprov (cT bnd nm)
open LogicUnity.CrossRepo.WeakBase.Ftg.Tib.Unp
open LogicUnity.CrossRepo.WeakBase.Gts.SepK (lam LC lc)

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {V c x y s t a : 𝔐.N} {Γ : Set 𝔐.N}
local macro "stt" : tactic => `(tactic| (intro X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]; tauto))
/-! ### U and its negation, on codes -/

theorem e0 : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
theorem x0 : ∀ i, CdX ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
/-- The formula s before t, for closed terms. -/
def LF (s t : 𝔐.N) : 𝔐.N := gC (nil : Fin 0 → 𝔐.N) (Fin.cons s (Fin.cons t nil)) lam
theorem cd_sc (h : Cd s) : Cd (Sc s) := cd_tm (tm_Sc.mpr h.tm0)
theorem fm_LF (hs : Cd s) (ht : Cd t) : Fm 0 0 (LF s t) := fm_gC (cd_cons (cd_cons e0 ht) hs) x0 lam
/-- The code with both variables open. The variable x is outside. -/
def LT0 : 𝔐.N := cG (Fin.cons (bnd 1) (Fin.cons (bnd 0) fun i _ => (nil : Fin 0 → 𝔐.N) i)) (fun i _ => (nil : Fin 0 → 𝔐.N) i) 2 0 lam
theorem LT0_all : gC (nil : Fin 0 → 𝔐.N) (nil : Fin 0 → 𝔐.N) lam.all.all = Al (Al LT0) := by simp only [gC, cG, LT0]
theorem LT0_gn : gn (nil : Fin 0 → 𝔐.N) (nil : Fin 0 → 𝔐.N) lam.all = Al LT0 := by simp only [gn, cG, LT0]
theorem fm_LT0 : Fm (0 + 1 + 1) 0 (LT0 : 𝔐.N) := by
  have := fm_gC (𝔐 := 𝔐) e0 x0 lam.all.all
  rw [LT0_all] at this; exact w_Al.mp (w_Al.mp this)
theorem nn_LT0 : ng (ng LT0) = (LT0 : 𝔐.N) := (w_ng _ _ _ fm_LT0).2.1
/-- A closed term for x. -/
theorem ins_LT0 (x : 𝔐.N) : ins false x (0 + 1) LT0 = gn (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) lam := by
  have h := (ins_gn (𝔐 := 𝔐) e0 x0 lam.all x).1
  rw [LT0_gn, ins_Al, ic_n1, gC_all] at h
  exact (nd_inj.mp h).2.1
theorem ins_LT1 (hx : Cd x) (y : 𝔐.N) : ins false y 0 (gn (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) lam) = LF y x := (ins_gn (cd_cons e0 hx) x0 lam y).1
/-- ¬U with a closed term for x. -/
def N1 (x : 𝔐.N) : 𝔐.N := Ex' (An (gn (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) lam) (Nt' (Sc (bv 0)) (Sc x)))
def N2 (y x : 𝔐.N) : 𝔐.N := An (LF y x) (Nt' (Sc y) (Sc x))
/-- The inner formula of ¬U. -/
def N0 : 𝔐.N := Ex' (An LT0 (Nt' (Sc (bv 0)) (Sc (bv (0 + 1)))))
/-- **¬U: ∃x ∃y (`lam`(y, x) ∧ ¬ Sy ≺ Sx).** -/
def NN : 𝔐.N := Ex' N0
theorem fm_NN : Fm 0 0 (NN : 𝔐.N) := by
  refine w_Ex.mpr (w_Ex.mpr (w_An.mpr ⟨fm_LT0, w_Ne.mpr ⟨tm_Ch.mpr ⟨tm_Sc.mpr (tm_bv.mpr ?_), tm_Sc.mpr (tm_bv.mpr (lt_succ_self _))⟩, tm_Sc.mpr tm_cst⟩⟩))
  exact _root_.zero_le.trans_lt (lt_succ_self (0 + 1 : 𝔐.N))
theorem ins_N0 (hx : Cd x) : ins false x 0 N0 = N1 x := by
  rw [N0, ins_Ex, ic_n2, ins_An, ins_LT0, ins_Ne, ins_Ch, ins_Sc, ins_Sc, ins_bv, ins_bv, if_pos rfl, if_neg (by rw [_root_.zero_add]; exact one_ne.symm), ins_Sc, ins_cst, N1]
theorem fm_N1 (hx : Cd x) : Fm 0 0 (N1 x) := by
  refine w_Ex.mpr (w_An.mpr ⟨by rw [_root_.zero_add]; exact fm_gn (cd_cons e0 hx) x0 lam, w_Ne.mpr ⟨tm_Ch.mpr ⟨tm_Sc.mpr (tm_bv.mpr (lt_succ_self _)), tm_Sc.mpr (tm_mono hx.tm0 _root_.zero_le)⟩, tm_Sc.mpr tm_cst⟩⟩)
theorem ins_N1 (hx : Cd x) (y : 𝔐.N) : ins false y 0 (An (gn (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) lam) (Nt' (Sc (bv 0)) (Sc x))) = N2 y x := by
  rw [ins_An, ins_LT1 hx, ins_Ne, ins_Ch, ins_Sc, ins_Sc, ins_bv, if_pos rfl, insb_cd hx, ins_Sc, ins_cst, N2]
theorem fm_lt' (hs : Cd s) (ht : Cd t) : Fm 0 0 (Lt' s t) := w_Eq.mpr ⟨tm_Ch.mpr ⟨hs.tm0, ht.tm0⟩, tm_Sc.mpr tm_cst⟩
theorem fm_N2 (hs : Cd s) (ht : Cd t) : Fm 0 0 (N2 s t) := w_An.mpr ⟨fm_LF hs ht, by have := F0.ng (fm_lt' (cd_sc hs) (cd_sc ht)); rwa [ng_Eq] at this⟩
/-- **From U: `lam`(y, x) gives Sy ≺ Sx**, for closed terms. -/
theorem use_U (hy : Cd y) (hx : Cd x) : DV V {NN, ng (LF y x), Lt' (Sc y) (Sc x)} := by
  have d : DV V (insert (N2 y x) {ng (LF y x), Lt' (Sc y) (Sc x)}) :=
    DV.and (DV.idm (.mk' (fm_LF hy hx)) (by simp) (by simp)) (DV.idm (.mk' (fm_lt' (cd_sc hy) (cd_sc hx))) (by simp) (by simp)) (fm_N2 hy hx)
  have d : DV V (insert (N1 x) {ng (LF y x), Lt' (Sc y) (Sc x)}) := DV.exi (t := y) (by rw [ins_N1 hx]; exact d) (fm_N1 hx) hy.tm0
  exact DV.exi (t := x) (by rw [ins_N0 hx]; exact d) fm_NN hx.tm0

/-! ### Logic -/

theorem _root_.LogicUnity.CrossRepo.WeakBase.Ftg.Tib.DV.orE {A B : 𝔐.N} (h : DV V (insert (Or' A B) Γ)) (f : Fm 0 0 (Or' A B)) : DV V (insert A (insert B Γ)) := by
  obtain ⟨a, b⟩ := w_Or.mp f
  refine DV.cut (C := Or' A B) (h.mono (by stt)) ?_ f
  rw [ng_Or]
  exact DV.and (DV.idm (.mk' a) (by simp) (by simp)) (DV.idm (.mk' b) (by simp) (by simp)) (w_An.mpr ⟨F0.ng a, F0.ng b⟩)
theorem _root_.LogicUnity.CrossRepo.WeakBase.Ftg.Tib.DV.instA {F : 𝔐.N} (h : DV V (insert (Al F) Γ)) (f : Fm 0 0 (Al F)) (ht : Tm 0 t) : DV V (insert (ins false t 0 F) Γ) := by
  have g := F0.ng f
  refine DV.cut (C := Al F) (h.mono (by stt)) ?_ f
  rw [ng_Al] at g ⊢
  refine DV.exi (t := t) ?_ g ht
  have f1 : Fm (0 + 1) 0 F := w_Al.mp f
  rw [_root_.zero_add] at f1
  rw [ins_ng f1]
  exact DV.idm (.mk' (fm_ins0 ht f1)) (by simp) (by simp)
theorem bd1 (A : 𝔐.N) : Bd ({A} : Set 𝔐.N) := by have := (bd_empty (𝔐 := 𝔐)).ins A; simpa using this

theorem LT0_eq : (LT0 : 𝔐.N) = LC ∧ Gts.Fm (L 2) 0 (LC : 𝔐.N) := by
  have T : ∀ (i : Fin 2) (j : ℕ), 2 ≤ j → Gtz.Tm (L j) ((Fin.cons (bnd 1) (Fin.cons (bnd 0) fun i _ => (nil : Fin 0 → 𝔐.N) i) : Fin 2 → ℕ → 𝔐.N) i j) := fun i j l =>
    Fin.cases (Unprov.tm_bnd (by omega)) (fun i => Fin.cases (Unprov.tm_bnd (by omega)) (fun i => i.elim0) i) i
  have e : (LT0 : 𝔐.N) = Gts.Unp.cG (Fin.cons (bnd 1) (Fin.cons (bnd 0) fun i _ => (nil : Fin 0 → 𝔐.N) i)) (fun i _ => (nil : Fin 0 → 𝔐.N) i) 2 0 lam := cG_emb lam T fun i => i.elim0
  have g : (LT0 : 𝔐.N) = LC := by
    rw [e, Gts.Unp.cG_ar lam Gts.SepK.ar_lam T, LC]
    congr 1; funext i j; exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
  refine ⟨g, ?_⟩
  have := Gts.Unp.fm_cG (𝔐 := 𝔐) lam (D := 0) (E := fun i _ => (nil : Fin 0 → 𝔐.N) i) T fun i => i.elim0
  rwa [← e, g, L_zero] at this
/-- The code of Λ(y,t), y open. -/
def LG (t : 𝔐.N) : 𝔐.N := gn (nil : Fin 0 → 𝔐.N) (Fin.cons t nil) lam
/-- **F's code of Λ(y,t) is the code in this calculus.** -/
theorem lc_LG (t : 𝔐.N) : lc t = LG t := by
  have h := ins_LT0 t
  rw [LT0_eq.1, ins_emb false LT0_eq.2, _root_.zero_add] at h
  rw [LG, ← h, Gts.SepK.lc_s]
theorem fm_lc (ht : Gtz.Tm 0 t) : Gts.Fm 1 0 (lc t) := by
  rw [Gts.SepK.lc_s]
  have := LT0_eq (𝔐 := 𝔐)
  exact Gts.fm_ins ht (by have h := this.2; rwa [show (L 2 : 𝔐.N) = 1 + 1 by simp only [L]; exact_mod_cast (one_add_one_eq_two (R := 𝔐.N)).symm] at h)
/-- ∀y(Λ(y,t) → A(y)). -/
def Hy (A t : 𝔐.N) : 𝔐.N := Al (Or' (ng (LG t)) A)
theorem hyp_Hy {A : 𝔐.N} (ht : Gtz.Tm 0 t) : Gts.SepK.hyp A t = Hy A t := by rw [Gts.SepK.hyp_eq, Hy, ← lc_LG, ng_emb (fm_lc ht)]
theorem fm_LG (ht : Cd t) : Fm 1 0 (LG t) := fm_gn (cd_cons e0 ht) x0 lam
theorem fm_Hy {A : 𝔐.N} (ht : Cd t) (f : Fm 1 0 A) : Fm 0 0 (Hy A t) := w_Al.mpr (w_Or.mpr (by rw [_root_.zero_add]; exact ⟨(w_ng _ _ _ (fm_LG ht)).1, f⟩))
/-- A formula of PAT has no set variables. -/
theorem ox_tm {K t a : 𝔐.N} (h : Gtz.Tm K t) : ¬ Gts.Oc (fX a) t := by
  refine Gtz.Hil.tm_ind (R := fun t => ¬ Gts.Oc (fX a) t) (by gdd [Gts.sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ ?_ h
  · simp
  · intro i; simp
  · intro i _; simp
  · intro t h; simp [h]
  · intro s t h h'; simp [h, h']
  · intro s t h h'; simp [h, h']
theorem ox_fm {K A a : 𝔐.N} (h : Gtz.Fm K A) : ¬ Gts.Oc (fX a) A := by
  refine Gtz.Hil.fm_ind (R := fun A _ _ => ¬ Gts.Oc (fX a) A) (by gdd [Gts.sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ ?_ h 0
  · intro s t K k h h'; simp [ox_tm h, ox_tm h']
  · intro s t K k h h'; simp [ox_tm h, ox_tm h']
  · intro A B K k _ _ h h'; simp [h, h']
  · intro A B K k _ _ h h'; simp [h, h']
  · intro F K k _ h; simp [h]
  · intro F K k _ h; simp [h]
/-- NN has no free variables. -/
theorem oc_NN (a : 𝔐.N) : ¬ Oc (fv a) (NN : 𝔐.N) := by
  have l : ¬ Oc (fv a) (LC : 𝔐.N) := by
    refine mt (oc_emb LT0_eq.2 (fv a)).mp (mt (Gts.oc_emb Gts.SepK.fm_LC.1 a).mp ?_)
    rw [LC]; exact (LogicUnity.CrossRepo.WeakBase.Sep.oc_cF lam fun i j => Fin.cases (by simp [bnd, Gtz.Std.oc_bv]) (fun i => Fin.cases (by simp [bnd, Gtz.Std.oc_bv]) (fun i => i.elim0) i) i).1
  simp [NN, N0, LT0_eq.1, l]
theorem oc_NX (a : 𝔐.N) : ¬ Oc (fX a) (NN : 𝔐.N) := by
  have l : ¬ Oc (fX a) (LC : 𝔐.N) := mt (oc_emb LT0_eq.2 (fX a)).mp (ox_fm Gts.SepK.fm_LC.1)
  simp [NN, N0, LT0_eq.1, l]

/-! ### The point above all codes -/

/-- The list with the sequent {S(v) ≺ 0}. -/
def topV : 𝔐.N := cons (cons (Lt' (Sc (fv 0)) (cst 0)) 0) 0
theorem val_top : Val (topV : 𝔐.N) := fun G h ρ => by
  have e : G = cons (Lt' (Sc (fv 0)) (cst 0)) 0 := by simpa [topV] using h
  subst e
  exact ⟨_, by simp, (tru_Lt (ev_Sc (ev_fv ρ 0)) (ev_cst ρ 0)).mpr ⟨kn _, kn _, kLt_top _⟩⟩
theorem top_lt (ht : Cd t) : DV topV {Lt' (Sc t) (cst 0)} := by
  have a : DV (topV : 𝔐.N) (insert (Lt' (Sc (fv 0)) (cst 0)) ∅) := DV.vx (G := cons (Lt' (Sc (fv 0)) (cst 0)) 0) (by simp [topV]) fun X m => by simpa using m
  have f : Fm 0 0 (Al (Lt' (Sc (bv 0)) (cst 0)) : 𝔐.N) := w_Al.mpr (w_Eq.mpr ⟨tm_Ch.mpr ⟨tm_Sc.mpr (tm_bv.mpr (lt_succ_self _)), tm_cst⟩, tm_Sc.mpr tm_cst⟩)
  have b : DV (topV : 𝔐.N) (insert (Al (Lt' (Sc (bv 0)) (cst 0))) ∅) := DV.all (a := 0) (by simpa [ins_bv] using a) f (by simp) fun X h => h.elim
  have c := b.instA f ht.tm0
  simpa [ins_bv] using c

/-! ### The rule -/

/-- Equal terms: from ¬ c ≺ s to ¬ c ≺ t. -/
theorem lt_rw (hc : Cd c) (hs : Cd s) (ht : Cd t) : DV V {Ne' s t, Lt' c s, Nt' c t} := by
  have fE {u : 𝔐.N} (hu : Cd u) : Fm 0 0 (Nt' c u) := by have := F0.ng (fm_lt' hc hu); rwa [ng_Eq] at this
  have f1 : Fm 1 0 (Nt' c (bv 0) : 𝔐.N) := w_Ne.mpr ⟨tm_Ch.mpr ⟨tm_mono hc.tm0 _root_.zero_le, tm_bv.mpr (by rw [← _root_.zero_add (1 : 𝔐.N)]; exact lt_succ_self _)⟩, tm_Sc.mpr tm_cst⟩
  have hY := cdX_Cm f1 (by simp)
  have sY : St 0 0 (Cm (Nt' c (bv 0) : 𝔐.N)) := hY.st 0 0
  have ei (u : 𝔐.N) : ins false u 0 (Nt' c (bv 0)) = Nt' c u := by simp [insb_cd hc, ins_bv]
  have fN {u : 𝔐.N} (hu : Cd u) : Fm 0 0 (Nl u (Cm (Nt' c (bv 0)))) := w_Nl.mpr ⟨hu.tm0, sY⟩
  have fP {u : 𝔐.N} (hu : Cd u) : Fm 0 0 (El u (Cm (Nt' c (bv 0)))) := w_El.mpr ⟨hu.tm0, sY⟩
  have a : DV V (insert (El t (Cm (Nt' c (bv 0)))) {Ne' s t, Nl s (Cm (Nt' c (bv 0)))}) := (DV.xs hs.tm0 ht.tm0 sY).mono (by stt)
  have b : DV V (insert (Nl t (Cm (Nt' c (bv 0)))) {Nt' c t}) := DV.nm (by rw [ei, ng_Ne]; exact DV.idm (.mk' (fm_lt' hc ht)) (by simp) (by simp)) (fN ht)
  have d : DV V (insert (El s (Cm (Nt' c (bv 0)))) {Lt' c s}) := DV.me (by rw [ei]; exact DV.idm (.mk' (fm_lt' hc hs)) (by simp) (by simp)) (fP hs)
  have e : DV V (insert (El s (Cm (Nt' c (bv 0)))) {Ne' s t, Lt' c s, Nt' c t}) := d.mono (by stt)
  refine DV.cut (C := El s (Cm (Nt' c (bv 0)))) e ?_ (fP hs)
  rw [ng_El]
  refine DV.cut (C := El t (Cm (Nt' c (bv 0)))) (a.mono (by stt)) ?_ (fP ht)
  rw [ng_El]; exact b.mono (by stt)

/-- ∀z(x = Sz → A(z)), x open. -/
def Pz (A : 𝔐.N) : 𝔐.N := Al (Or' (Ne' (bv (0 + 1)) (Sc (bv 0))) A)
def Px (A x : 𝔐.N) : 𝔐.N := Al (Or' (Ne' x (Sc (bv 0))) A)
section
variable {A : 𝔐.N}
theorem fm_Pz (f : Fm 1 0 A) : Fm 1 0 (Pz A) := by
  refine w_Al.mpr (w_Or.mpr ⟨w_Ne.mpr ⟨tm_bv.mpr (by rw [_root_.zero_add]; exact lt_succ_self _), tm_Sc.mpr (tm_bv.mpr (_root_.zero_le.trans_lt (lt_succ_self _)))⟩, ?_⟩)
  have := fm_weak (i := 1) (i' := 0) _ _ _ f; rwa [_root_.zero_add (0 : 𝔐.N)] at this
theorem ins_Pz (f : Fm 1 0 A) (x : 𝔐.N) : ins false x 0 (Pz A) = Px A x := by
  rw [Pz, ins_Al, ic_n1, ins_Or, ins_Ne, ins_Sc, ins_bv, ins_bv, if_pos rfl, if_neg (by rw [_root_.zero_add]; exact one_ne.symm), _root_.zero_add, show ins false x 1 A = A from (Hil.ins_id f).1, Px]
theorem fm_Px (f : Fm 1 0 A) (hx : Cd x) : Fm 0 0 (Px A x) := by rw [← ins_Pz f]; exact fm_ins0 hx.tm0 (fm_Pz f)
theorem ins_Px (hx : Cd x) (z : 𝔐.N) : ins false z 0 (Or' (Ne' x (Sc (bv 0))) A) = Or' (Ne' x (Sc z)) (ins false z 0 A) := by
  rw [ins_Or, ins_Ne, ins_Sc, ins_bv, if_pos rfl, insb_cd hx]
theorem fm_or1 (f : Fm 1 0 A) (hx : Cd x) (hz : Cd t) : Fm 0 0 (Or' (Ne' x (Sc t)) (ins false t 0 A)) := w_Or.mpr ⟨w_Ne.mpr ⟨hx.tm0, tm_Sc.mpr hz.tm0⟩, fm_ins0 hz.tm0 f⟩
/-- From ∀z(St = Sz → A(z)) to A(t). -/
theorem px_use (f : Fm 1 0 A) (ht : Cd t) (h : DV V (insert (Px A (Sc t)) Γ)) : DV V (insert (ins false t 0 A) Γ) := by
  have h := DV.instA h (fm_Px f (cd_sc ht)) ht.tm0
  rw [ins_Px (cd_sc ht)] at h
  have h := h.orE (fm_or1 f (cd_sc ht) ht)
  exact DV.cut (C := Eq' (Sc t) (Sc t)) (DV.refl (cd_sc ht).tm0 (.inl rfl)) (by rw [ng_Eq]; exact h) (w_Eq.mpr ⟨(cd_sc ht).tm0, (cd_sc ht).tm0⟩)
theorem fm_Pb (f : Fm 1 0 A) (hx : Cd x) : Fm 0 0 (Pb A x) := by
  refine w_Al.mpr (w_Or.mpr ⟨w_Ne.mpr ⟨tm_Ch.mpr ⟨tm_bv.mpr (lt_succ_self _), tm_mono hx.tm0 _root_.zero_le⟩, tm_Sc.mpr tm_cst⟩, ?_⟩)
  rwa [_root_.zero_add]
/-- **The premises of the two rules.** If x = Sa and ∀y≺x ∀z(y = Sz → A(z)), then Λ(c,a) gives A(c). -/
theorem key (f : Fm 1 0 A) (hc : Cd c) (ha : Cd a) (hx : Cd x) : DV V {ng (LF c a), ins false c 0 A, Ne' x (Sc a), ng (Pb (Pz A) x), NN} := by
  have F := fm_Pb (fm_Pz f) hx
  have p : DV V (insert (Pb (Pz A) x) {ng (Pb (Pz A) x)}) := (Fo.mk' F).idn
  have p := p.instA F (cd_sc hc).tm0
  rw [ins_Or, ins_Pz f, ins_Ne, ins_Ch, ins_bv, if_pos rfl, insb_cd hx, ins_Sc, ins_cst] at p
  have fn : Fm 0 0 (Nt' (Sc c) x) := by have := F0.ng (fm_lt' (cd_sc hc) hx); rwa [ng_Eq] at this
  have p := p.orE (w_Or.mpr ⟨fn, fm_Px f (cd_sc hc)⟩)
  have p := px_use (Γ := {Nt' (Sc c) x, ng (Pb (Pz A) x)}) f hc (p.mono (by stt))
  refine DV.cut (C := Lt' (Sc c) x) ?_ (by rw [ng_Eq]; exact p.mono (by stt)) (fm_lt' (cd_sc hc) hx)
  refine DV.cut (C := Lt' (Sc c) (Sc a)) ((use_U hc ha).mono (by stt)) ?_ (fm_lt' (cd_sc hc) (cd_sc ha))
  rw [ng_Eq]; exact (lt_rw (cd_sc hc) hx (cd_sc ha)).mono (by stt)
/-- **The rule of transfinite induction along all canonical codes.** -/
theorem ti_all (b : Bd Γ) (f : Fm 1 0 A) (ht : Cd t) (oA : ¬ Oc (fv a) A) (o : ∀ X ∈ Γ, ¬ Oc (fv a) X) (h : DV topV (insert (ng (Hy A (fv a))) (insert (ins false (fv a) 0 A) Γ))) :
    DV topV (insert (ins false t 0 A) (insert NN Γ)) := by
  have b1 := b.ins NN
  obtain ⟨d, nd⟩ := ((b1.ins (Pz A)).ins (fv a)).new
  have ha := cd_fv (𝔐 := 𝔐) a
  have hd := cd_fv (𝔐 := 𝔐) d
  have ne : ¬ fv d = fv a := by have := (nd _ (.inl rfl)).1; simpa [eq_comm] using this
  have R := DV.ti (V := topV) (A := Pz A) (a := d) (t := Sc t) (N := 0) (Γ := insert NN Γ) (by
    rw [ins_Pz f]
    have F := fm_Px f hd
    refine (DV.all (a := a) (Γ := insert (ng (Pb (Pz A) (fv d))) (insert NN Γ)) ?_ F (by simp [ne, oA]) ?_).mono (by unfold Px; stt)
    · rw [ins_Px hd]
      refine DV.or ?_ (fm_or1 f hd ha)
      refine DV.cut (C := Hy A (fv a)) ?_ (h.mono (by stt)) (fm_Hy ha f)
      refine DV.alln (((((b1.ins _).ins _).ins _))) (fm_Hy ha f) fun c => ?_
      have hc := cd_fv (𝔐 := 𝔐) c
      rw [ins_Or, LG, (ins_gn (cd_cons e0 ha) x0 lam _).2]
      refine DV.or ((key f hc ha hd).mono (by unfold LF; stt)) (w_Or.mpr ⟨F0.ng (fm_LF hc ha), fm_ins0 hc.tm0 f⟩)
    · rintro X (rfl | rfl | m)
      · rw [oc_ng _ _ _ (fm_Pb (fm_Pz f) hd)]; simp [Pz, ne, oA]
      · exact oc_NN _
      · exact o X m) (fm_Pz f) (cd_sc ht).tm0 (kn 0) (nd _ (.inr (.inl rfl))).1 fun X m => (nd X (.inr (.inr m))).1
  rw [ins_Pz f] at R
  have R := DV.cut (C := Lt' (Sc t) (cst 0)) (Γ := insert (Px A (Sc t)) (insert NN Γ)) ((top_lt ht).mono (by stt)) (by rw [ng_Eq]; exact R) (fm_lt' (cd_sc ht) (cd_tm tm_cst))
  exact px_use f ht R
end
end
end
end LogicUnity.CrossRepo.WeakBase.Ftg.Tib
