import LogicUnity.CrossRepo.RoadWeakBaseGtsHilDrv

/-!
# WEAK BASE: working in the usual second-order arithmetic on codes, in every model of RCA₀

Made from `RoadWeakBaseUnprovPaCal` by a script, for the system `HDer` of `RoadWeakBaseGtsHilDrv` (number and set variables, comprehension as axioms, no set terms).
* `Hv A`: the system derives A. **`HG Γ A`**: it derives G_n → … → G₁ → A, for a list Γ = G₁, …, G_n of Lean.
* `HG.mp`, `HG.at`, `HG.exf`, `HG.byc`, `HG.inst`, `Hv.gen`: modus ponens, assumptions, ex falso, proof by contradiction, ∀x. `ind_a`, `ind_f`: induction. **`add_cg`, `mul_cg`**: equal terms in sums and products.
* New here: `HG.instX`, `Hv.genX`: ∀X for set variables. `HG.gen2`, `HG.gen2X`: generalization with two assumptions. **`cmp_el`**: a set variable Y with ∀x(x ∈ Y ↔ A(x)) may be assumed, for A without quantifiers over sets. **`leib`**: A(t) → ∀x(x = t → A(x)) for these A, by comprehension.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐] {A B C F G s t r x y z a k D : 𝔐.N} {Γ : List 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **The usual system derives A.** -/
def Hv (A : 𝔐.N) : Prop := ∃ d, HDer d ∧ fml d = A
theorem Hv.f (h : Hv A) : Hf 0 0 A := by obtain ⟨d, h, rfl⟩ := h; exact hder_hf h
theorem Hv.mp (h : Hv (Im A B)) (k : Hv A) : Hv B := by
  obtain ⟨a, b⟩ := hf_im.mp h.f
  obtain ⟨d, h, e⟩ := h; obtain ⟨d', k, e'⟩ := k
  exact ⟨_, hder_mp.mpr ⟨a, b, ⟨k, e'⟩, h, e⟩, fml_mp⟩
theorem hv_k (a : Hf 0 0 A) (b : Hf 0 0 B) : Hv (Im A (Im B A)) := ⟨_, hder_k1a.1.mpr ⟨a, b⟩, hder_k1a (c := 0).2⟩
theorem hv_s (a : Hf 0 0 A) (b : Hf 0 0 B) (c : Hf 0 0 C) : Hv (Im (Im A B) (Im (Im A (Im B C)) (Im A C))) := ⟨_, hder_k1b.1.mpr ⟨a, b, c⟩, hder_k1b.2⟩
theorem hv_i (a : Hf 0 0 A) : Hv (Im A A) := ((hv_s a (hf_im.mpr ⟨a, a⟩) a).mp (hv_k a a)).mp (hv_k a (hf_im.mpr ⟨a, a⟩))
theorem Hv.gen (h : Hv (Im C (ins false (fv a) 0 F))) (f : Hf 1 0 F) (o : ¬ Oc (fv a) C) (o' : ¬ Oc (fv a) F) : Hv (Im C (Al F)) := by
  obtain ⟨d, h, e⟩ := h
  exact ⟨_, hder_gen.mpr ⟨by have := hder_hf h; rw [e] at this; exact (hf_im.mp this).1, f, ⟨o, o'⟩, h, e⟩, fml_gen⟩

/-- **From the assumptions Γ.** -/
def HG : List 𝔐.N → 𝔐.N → Prop
  | [], A => Hv A
  | G :: Γ, A => HG Γ (Im G A)
/-- The assumptions are formulas. -/
def OK (Γ : List 𝔐.N) : Prop := ∀ G ∈ Γ, Hf 0 0 G
theorem OK.cons (h : OK Γ) (g : Hf 0 0 G) : OK (G :: Γ) := fun X m => by rcases List.mem_cons.mp m with rfl | m; exacts [g, h X m]
theorem OK.tl (h : OK (G :: Γ)) : OK Γ := fun X m => h X (List.mem_cons_of_mem _ m)
theorem OK.hd (h : OK (G :: Γ)) : Hf 0 0 G := h G List.mem_cons_self
theorem ok_nil : OK ([] : List 𝔐.N) := fun _ m => by simp at m
theorem HG.fo : ∀ {Γ : List 𝔐.N} {A : 𝔐.N}, HG Γ A → OK Γ ∧ Hf 0 0 A
  | [], _, h => ⟨ok_nil, Hv.f h⟩
  | G :: Γ, A, h => by
    obtain ⟨o, k⟩ := HG.fo (Γ := Γ) (A := Im G A) h
    exact ⟨o.cons (hf_im.mp k).1, (hf_im.mp k).2⟩
theorem Hv.up : ∀ {Γ : List 𝔐.N} {A : 𝔐.N}, Hv A → OK Γ → HG Γ A
  | [], _, h, _ => h
  | G :: Γ, A, h, o => Hv.up (Γ := Γ) (A := Im G A) ((hv_k h.f o.hd).mp h) o.tl
theorem HG.mp : ∀ {Γ : List 𝔐.N} {A B : 𝔐.N}, HG Γ (Im A B) → HG Γ A → HG Γ B
  | [], _, _, h, k => Hv.mp h k
  | G :: Γ, A, B, h, k => by
    have o := HG.fo h
    have f := hf_im.mp o.2
    exact HG.mp (Γ := Γ) (HG.mp (Γ := Γ) ((hv_s o.1.hd f.1 f.2).up o.1.tl) k) h
theorem HG.wk (h : HG Γ A) (g : Hf 0 0 G) : HG (G :: Γ) A := HG.mp (Γ := Γ) ((hv_k h.fo.2 g).up h.fo.1) h
theorem HG.at : ∀ {Γ : List 𝔐.N}, OK Γ → A ∈ Γ → HG Γ A
  | [], _, m => by simp at m
  | G :: Γ, o, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact (hv_i o.hd).up (Γ := Γ) o.tl
    · exact (HG.at o.tl m).wk o.hd
theorem HG.dne (h : HG Γ (Im (Im A Fa) Fa)) : HG Γ A := HG.mp (Hv.up ⟨_, hder_k8.1.mpr (hf_im.mp (hf_im.mp h.fo.2).1).1, hder_k8 (b := 0) (c := 0).2⟩ h.fo.1) h
theorem HG.exf (h : HG Γ Fa) (a : Hf 0 0 A) : HG Γ A := HG.dne (h.wk (G := Im A Fa) (hf_im.mpr ⟨a, hf_fa⟩))
/-- By contradiction. -/
theorem HG.byc (h : HG (Im A Fa :: Γ) Fa) : HG Γ A := HG.dne h
theorem hf_ne : Hf 0 0 (Im A Fa) ↔ Hf 0 0 A := by rw [hf_im]; exact and_iff_left hf_fa
theorem HG.inst (h : HG Γ (Al F)) (ht : Tm 0 t) : HG Γ (ins false t 0 F) := by
  have f : Hf 1 0 F := by have := hf_al.mp h.fo.2; rwa [zero_add] at this
  exact HG.mp (Hv.up ⟨_, hder_k10.1.mpr ⟨f, ht⟩, hder_k10 (c := 0).2⟩ h.fo.1) h

theorem oc_nxt (h : ¬ Oc a A) (k : 𝔐.N) (f : Hf x y A) : ¬ Oc a (nxt k A) := by
  have T : ∀ {K t : 𝔐.N}, Tm K t → ∀ k, ¬ Oc a t → ¬ Oc a (nxt k t) := fun {K t} h k => by
    refine tm_ind (R := fun t _ => ¬ Oc a t → ¬ Oc a (nxt k t)) (by gdd [sig_oc.ap2, fn_nxt.app2]) ?_ ?_ ?_ ?_ ?_ t K h
    · intro _ _; rw [nxt, so_cst lc_nxt]; exact oc_cst
    · intro _ _ h; rwa [nxt, so_fv lc_nxt]
    · intro i _ _ _; rw [nxt, so_lf (nd_ne _ _ _) (by simp), Gtz.Hil.nxtG]; split_ifs <;> simp
    · intro t _ _ a h; unfold nxt at a ⊢; rw [so_Sc, oc_Sc]; exact a (by simpa using h)
    · intro s t _ _ _ a b; unfold nxt at a b ⊢; rw [so_Ad, so_Mu]; simp only [oc_Ad, oc_Mu]; tauto
  refine hf_ind (R := fun A k _ _ => ¬ Oc a A → ¬ Oc a (nxt k A)) (by gdd [sig_oc.ap2, fn_nxt.app2]) ?_ ?_ ?_ ?_ ?_ ?_ f k h
  · intro k _ _ _; unfold nxt; rw [so_Ne, so_cst lc_nxt]; simp
  · intro s t k _ _ a b; have a := T a k; have b := T b k; unfold nxt at a b ⊢; rw [so_Eq]; simp only [oc_Eq]; tauto
  · intro t Y k _ _ a b; have a := T a k; unfold nxt at a ⊢; rw [so_El, so_vb lc_nxt b]; simp only [oc_El]; tauto
  · intro A B k _ _ _ _ a b; unfold nxt at a b ⊢; rw [so_Or]; simp only [oc_Or]; tauto
  · intro F k _ _ _ a; have a := a false; unfold nxt at a ⊢; rw [so_Al, oc_Al, oc_Al]; exact a
  · intro F k _ _ _ a; have a := a false; unfold nxt at a ⊢; rw [so_As, oc_As, oc_As]; exact a
theorem ins_bv0 : ins false t k (bv k) = t := by rw [ins_bv, if_pos rfl]
/-- The number of a number variable is less than each formula in which it occurs. -/
theorem oc_ltn {a x : 𝔐.N} (h : Oc (fv a) x) : a < x := oc_lt (b := false) h
/-- **Induction**, with a variable a that occurs neither in the assumption C nor in F. -/
theorem ind_a (f : Hf 1 0 F) (o : ¬ Oc (fv a) C) (o' : ¬ Oc (fv a) F) (z : HG [C] (ins false (cst 0) 0 F)) (s : HG [C] (Im (ins false (fv a) 0 F) (ins false (Sc (fv a)) 0 F))) (ht : Tm 0 t) : HG [C] (ins false t 0 F) := by
  have l : (0 : 𝔐.N) < 1 := by have := lt_succ_self (0 : 𝔐.N); rwa [zero_add] at this
  have g : HG [C] (Al (Im F (nxt 0 F))) := Hv.gen (a := a) (by rw [ins_Or, ins_nxt]; exact s) (hf_im.mpr ⟨f, hf_nxt f l⟩) o (by rw [oc_Or]; exact fun h => h.elim o' (oc_nxt o' 0 f))
  exact (HG.mp (HG.mp (Hv.up ⟨_, hder_k13.1.mpr f, hder_k13 (b := 0) (c := 0).2⟩ z.fo.1) z) g).inst ht
/-- Without an assumption. -/
theorem ind_f (f : Hf 1 0 F) (z : Hv (ins false (cst 0) 0 F)) (s : ∀ a, Hv (Im (ins false (fv a) 0 F) (ins false (Sc (fv a)) 0 F))) (ht : Tm 0 t) : Hv (ins false t 0 F) := by
  have c : Hf 0 0 (Im Fa Fa : 𝔐.N) := hf_im.mpr ⟨hf_fa, hf_fa⟩
  have o : OK [(Im Fa Fa : 𝔐.N)] := ok_nil.cons c
  exact Hv.mp (ind_a (a := F) (C := Im Fa Fa) f (by simp) (fun h => lt_irrefl _ (oc_ltn h)) (z.up o) ((s F).up o) ht) (hv_i hf_fa)

/-! ### Set variables -/

/-- Nothing changes when a set variable is put into a formula without open places for sets. -/
theorem insX_id (h : Hf x 0 A) : ins true (fX a) 0 A = A := by
  have T {K t j : 𝔐.N} (h : Tm K t) : ins true (fX a) j t = t := ins_tm h
  refine hf_ind3 (R := fun A _ J => ins true (fX a) J A = A) (by gdd [(fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ ?_ A x 0 h
  · intro _ _; rw [ins_Ne, ins_cst]
  · intro s t _ _ a b; rw [ins_Eq, T a, T b]
  · intro t Y _ J a b; rw [ins_El, T a]
    rcases b with e | ⟨e, l⟩ <;> rw [e]
    · rw [ins_fX]
    · rw [ins_bX, if_neg l.ne]
  · intro _ _ _ _ _ _ a b; rw [ins_Or, a, b]
  · intro _ _ _ _ a; rw [ins_Al, ic_s1, _root_.add_zero, a]
  · intro _ _ _ _ a; rw [ins_As, ic_s4, a]


theorem Hv.genX (h : Hv (Im C (ins true (fX a) 0 F))) (f : Hf 0 1 F) (o : ¬ Oc (fX a) C) (o' : ¬ Oc (fX a) F) : Hv (Im C (As F)) := by
  obtain ⟨d, h, e⟩ := h
  exact ⟨_, hder_gnx.mpr ⟨by have := hder_hf h; rw [e] at this; exact (hf_im.mp this).1, f, ⟨o, o'⟩, h, e⟩, fml_gnx⟩
theorem HG.instX (h : HG Γ (As F)) (a : 𝔐.N) : HG Γ (ins true (fX a) 0 F) := by
  have f : Hf 0 1 F := by have := hf_as.mp h.fo.2; rwa [_root_.zero_add] at this
  exact HG.mp (Hv.up ⟨_, hder_xall.1.mpr f, hder_xall (c := 0).2⟩ h.fo.1) h
/-- Two assumptions as one. -/
theorem hg_cj (d : Hf 0 0 D) (c : Hf 0 0 C) : HG [D, C] A ↔ Hv (Im (Cj D C) A) := by
  have cj : Hf 0 0 (Cj D C) := by simp [d, c]
  have o1 : OK [Cj D C] := ok_nil.cons cj
  have o2 : OK [D, C] := (ok_nil.cons c).cons d
  constructor
  · intro h
    have at' {Γ : List 𝔐.N} (o : OK Γ) (m : Cj D C ∈ Γ) (Z : 𝔐.N) (z : Hf 0 0 Z) (k : HG (D :: Γ) (Im C Z)) : HG Γ (Im (Im Z Fa) Fa) := by
      have o' := o.cons (hf_ne.mpr z)
      have q : HG (Im Z Fa :: Γ) (Im D (Nt C)) := by
        have o3 := o'.cons d
        have o4 := o3.cons c
        have k' : HG (Im Z Fa :: Γ) (Im D (Im C Z)) := HG.wk (Γ := Γ) k (hf_ne.mpr z)
        have k3 : HG (C :: D :: Im Z Fa :: Γ) (Im D (Im C Z)) := HG.wk (Γ := D :: Im Z Fa :: Γ) (HG.wk (Γ := Im Z Fa :: Γ) k' d) c
        have a1 : HG (C :: D :: Im Z Fa :: Γ) D := HG.at o4 (by simp)
        have a2 : HG (C :: D :: Im Z Fa :: Γ) C := HG.at o4 (by simp)
        have a3 : HG (C :: D :: Im Z Fa :: Γ) (Im Z Fa) := HG.at o4 (by simp)
        have a4 : HG (C :: D :: Im Z Fa :: Γ) Fa := a3.mp ((k3.mp a1).mp a2)
        exact a4
      have p : HG (Im Z Fa :: Γ) (Im (Im D (Nt C)) Fa) := HG.at o' (by simp [m])
      have r : HG (Im Z Fa :: Γ) Fa := p.mp q
      exact r
    have hD : HG [Cj D C] D := HG.dne (at' o1 (by simp) D d (by
      have o3 := (o1.cons d).cons c
      have : HG [C, D, Cj D C] D := HG.at o3 (by simp)
      exact this))
    have hC : HG [Cj D C] C := HG.dne (at' o1 (by simp) C c (by
      have o3 := (o1.cons d).cons c
      have : HG [C, D, Cj D C] C := HG.at o3 (by simp)
      exact this))
    have h' : Hv (Im C (Im D A)) := h
    exact ((h'.up o1).mp hC).mp hD
  · intro h
    refine (h.up o2).mp ?_
    have o3 := o2.cons (hf_im.mpr ⟨d, hf_ne.mpr c⟩)
    have a1 : HG [Im D (Nt C), D, C] (Im D (Nt C)) := HG.at o3 (by simp)
    have a2 : HG [Im D (Nt C), D, C] D := HG.at o3 (by simp)
    have a3 : HG [Im D (Nt C), D, C] C := HG.at o3 (by simp)
    have r : HG [Im D (Nt C), D, C] Fa := (a1.mp a2).mp a3
    exact r
theorem oc_cj : Oc a (Cj D C) ↔ Oc a D ∨ Oc a C := by simp
/-- **Generalization with two assumptions**, for both sorts. -/
theorem HG.gen2 (h : HG [D, C] (ins false (fv a) 0 F)) (f : Hf 1 0 F) (o : ¬ Oc (fv a) D) (o' : ¬ Oc (fv a) C) (o2 : ¬ Oc (fv a) F) : HG [D, C] (Al F) := by
  have d := h.fo.1.hd; have c := h.fo.1.tl.hd
  exact (hg_cj d c).mpr (((hg_cj d c).mp h).gen f (by rw [oc_cj]; tauto) o2)
theorem HG.gen2X (h : HG [D, C] (ins true (fX a) 0 F)) (f : Hf 0 1 F) (o : ¬ Oc (fX a) D) (o' : ¬ Oc (fX a) C) (o2 : ¬ Oc (fX a) F) : HG [D, C] (As F) := by
  have d := h.fo.1.hd; have c := h.fo.1.tl.hd
  exact (hg_cj d c).mpr (((hg_cj d c).mp h).genX f (by rw [oc_cj]; tauto) o2)

/-! ### Equations -/

section
variable (hr : Tm 0 r) (hs : Tm 0 s) (ht : Tm 0 t) (hx : Tm 0 x) (hy : Tm 0 y) (hz : Tm 0 z)
include hs in
theorem e_z : Hv (Eq' (Ad s (cst 0)) s) := ⟨_, hder_k18.1.mpr ⟨hs, tm_zero, tm_zero⟩, hder_k18.2⟩
include hs in
theorem e_mz : Hv (Eq' (Mu s (cst 0)) (cst 0)) := ⟨_, hder_k20.1.mpr ⟨hs, tm_zero, tm_zero⟩, hder_k20.2⟩
include hs ht in
theorem e_S : Hv (Eq' (Ad s (Sc t)) (Sc (Ad s t))) := ⟨_, hder_k19.1.mpr ⟨hs, ht, tm_zero⟩, hder_k19.2⟩
include hs ht in
theorem e_mS : Hv (Eq' (Mu s (Sc t)) (Ad (Mu s t) s)) := ⟨_, hder_k21.1.mpr ⟨hs, ht, tm_zero⟩, hder_k21.2⟩
end
theorem HG.eu (h : HG Γ (Eq' r s)) (k : HG Γ (Eq' r t)) : HG Γ (Eq' s t) := by
  have a := hf_eq.mp h.fo.2; have b := hf_eq.mp k.fo.2
  exact ((Hv.up ⟨_, hder_k16.1.mpr ⟨a.1, a.2, b.2⟩, hder_k16.2⟩ h.fo.1 : HG Γ (Im (Eq' r s) (Im (Eq' r t) (Eq' s t)))).mp h).mp k
theorem hv_r (hs : Tm 0 s) : Hv (Eq' s s) := HG.eu (Γ := []) (e_z hs) (e_z hs)
theorem HG.sy (h : HG Γ (Eq' s t)) : HG Γ (Eq' t s) := h.eu ((hv_r (hf_eq.mp h.fo.2).1).up h.fo.1)
theorem HG.tr' (h : HG Γ (Eq' r s)) (k : HG Γ (Eq' s t)) : HG Γ (Eq' r t) := h.sy.eu k
theorem HG.sc (h : HG Γ (Eq' s t)) : HG Γ (Eq' (Sc s) (Sc t)) :=
  have a := hf_eq.mp h.fo.2
  (Hv.up ⟨_, hder_k17.1.mpr ⟨a.1, a.2, tm_zero⟩, hder_k17.2⟩ h.fo.1 : HG Γ (Im (Eq' s t) (Eq' (Sc s) (Sc t)))).mp h
theorem HG.pr (h : HG Γ (Eq' (Sc s) (Sc t))) : HG Γ (Eq' s t) :=
  have a := hf_eq.mp h.fo.2
  (Hv.up ⟨_, hder_k14.1.mpr ⟨tm_Sc.mp a.1, tm_Sc.mp a.2, tm_zero⟩, hder_k14.2⟩ h.fo.1 : HG Γ (Im (Eq' (Sc s) (Sc t)) (Eq' s t))).mp h

/-- A closed term does not change. -/
theorem ins_t0 (h : Tm 0 t) (c k : 𝔐.N) : ins false c k t = t := by
  refine tm_ind (R := fun t K => K = 0 → ins false c k t = t) (by gdd [(fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ t 0 h rfl
  · intro _ _; exact ins_cst _ _ _ _
  · intro _ _ _; exact ins_fv _ _ _ _
  · rintro i _ l rfl; exact absurd l (RCA0.not_lt_zero i)
  · intro _ _ _ a e; rw [ins_Sc, a e]
  · intro _ _ _ _ _ a b; rw [← forall_and]; intro e; rw [ins_Ad, ins_Mu, a e, b e]; exact ⟨rfl, rfl⟩
theorem lt01 : (0 : 𝔐.N) < 1 := by have := lt_succ_self (0 : 𝔐.N); rwa [zero_add] at this
theorem tm1 (h : Tm 0 t) : Tm 1 t := Gts.tm_mono h zero_le
/-- Substitution into an equation with closed terms and the open variable. -/
macro "eqs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [ins_Eq, ins_Ad, ins_Mu, ins_Sc, ins_cst, ins_bv0, $ts,*])

/-- 0 + y = y. -/
theorem z_ad (hy : Tm 0 y) : Hv (Eq' (Ad (cst 0) y) y) := by
  have := ind_f (F := Eq' (Ad (cst 0) (bv 0)) (bv 0)) (by simp [lt01]) (by eqs []; exact e_z tm_zero) (fun a => by
    eqs []
    exact HG.tr' (Γ := [_]) ((e_S tm_zero tm_fv).up (ok_nil.cons (by simp))) (HG.sc (HG.at (ok_nil.cons (by simp)) (by simp)))) hy
  revert this; eqs []; exact id
/-- Sx + y = S(x + y). -/
theorem s_ad (hx : Tm 0 x) (hy : Tm 0 y) : Hv (Eq' (Ad (Sc x) y) (Sc (Ad x y))) := by
  have := ind_f (F := Eq' (Ad (Sc x) (bv 0)) (Sc (Ad x (bv 0)))) (by simp [lt01, tm1 hx]) (by
    eqs [ins_t0 hx]
    exact HG.tr' (Γ := []) (e_z (tm_Sc.mpr hx)) (HG.sc (HG.sy (Γ := []) (e_z hx)))) (fun a => by
    eqs [ins_t0 hx]
    have o : OK [Eq' (Ad (Sc x) (fv a)) (Sc (Ad x (fv a)))] := ok_nil.cons (by simp [hx])
    exact HG.tr' (Γ := [_]) ((e_S (tm_Sc.mpr hx) tm_fv).up o) (HG.sc (HG.tr' (HG.at o (by simp)) ((e_S hx tm_fv).up o).sy))) hy
  revert this; eqs [ins_t0 hx]; exact id
theorem ad_cm (hx : Tm 0 x) (hy : Tm 0 y) : Hv (Eq' (Ad x y) (Ad y x)) := by
  have := ind_f (F := Eq' (Ad x (bv 0)) (Ad (bv 0) x)) (by simp [lt01, tm1 hx]) (by
    eqs [ins_t0 hx]; exact HG.tr' (Γ := []) (e_z hx) (HG.sy (Γ := []) (z_ad hx))) (fun a => by
    eqs [ins_t0 hx]
    have o : OK [Eq' (Ad x (fv a)) (Ad (fv a) x)] := ok_nil.cons (by simp [hx])
    exact (HG.tr' (Γ := [_]) ((e_S hx tm_fv).up o) (HG.sc (HG.at o (by simp)))).tr' ((s_ad tm_fv hx).up o).sy) hy
  revert this; eqs [ins_t0 hx]; exact id
/-- s = t → s + x = t + x. -/
theorem ad_l (h : HG Γ (Eq' s t)) (hx : Tm 0 x) : HG Γ (Eq' (Ad s x) (Ad t x)) := by
  obtain ⟨hs, ht⟩ := hf_eq.mp h.fo.2
  have o : OK [Eq' s t] := ok_nil.cons (by simp [hs, ht])
  have := ind_a (a := Eq' (Eq' s t) (Eq' (Ad s (bv 0)) (Ad t (bv 0)))) (C := Eq' s t) (F := Eq' (Ad s (bv 0)) (Ad t (bv 0))) (by simp [lt01, tm1 hs, tm1 ht])
    (fun h => absurd (oc_ltn (a := Eq' (Eq' s t) (Eq' (Ad s (bv 0)) (Ad t (bv 0)))) (x := Eq' (Eq' s t) (Eq' (Ad s (bv 0)) (Ad t (bv 0)))) (by rw [oc_Eq]; exact .inl h)) (lt_irrefl _))
    (fun h => absurd (oc_ltn (a := Eq' (Eq' s t) (Eq' (Ad s (bv 0)) (Ad t (bv 0)))) (x := Eq' (Eq' s t) (Eq' (Ad s (bv 0)) (Ad t (bv 0)))) (by rw [oc_Eq]; exact .inr h)) (lt_irrefl _)) (by
    eqs [ins_t0 hs, ins_t0 ht]
    exact (((e_z hs).up o).tr' (HG.at o (by simp))).tr' ((e_z ht).up o).sy) (by
    eqs [ins_t0 hs, ins_t0 ht]
    generalize Eq' (Eq' s t) (Eq' (Ad s (bv 0)) (Ad t (bv 0))) = a
    have o : OK [Eq' (Ad s (fv a)) (Ad t (fv a)), Eq' s t] := o.cons (by simp [hs, ht])
    exact (HG.tr' (Γ := [_, _]) ((e_S hs tm_fv).up o) (HG.sc (HG.at o (by simp)))).tr' ((e_S ht tm_fv).up o).sy) hx
  revert this; eqs [ins_t0 hs, ins_t0 ht]; intro this
  exact (Hv.up this h.fo.1).mp h
/-- **s = t, x = y give s + x = t + y.** -/
theorem add_cg (h : HG Γ (Eq' s t)) (k : HG Γ (Eq' x y)) : HG Γ (Eq' (Ad s x) (Ad t y)) := by
  obtain ⟨hs, ht⟩ := hf_eq.mp h.fo.2; obtain ⟨hx, hy⟩ := hf_eq.mp k.fo.2
  exact (ad_l h hx).tr' ((((ad_cm ht hx).up h.fo.1).tr' (ad_l k ht)).tr' ((ad_cm hy ht).up h.fo.1))
theorem ad_as (hx : Tm 0 x) (hy : Tm 0 y) (hz : Tm 0 z) : Hv (Eq' (Ad (Ad x y) z) (Ad x (Ad y z))) := by
  have := ind_f (F := Eq' (Ad (Ad x y) (bv 0)) (Ad x (Ad y (bv 0)))) (by simp [lt01, tm1 hx, tm1 hy]) (by
    eqs [ins_t0 hx, ins_t0 hy]
    exact HG.tr' (Γ := []) (e_z (tm_Ad.mpr ⟨hx, hy⟩)) (add_cg (Γ := []) (hv_r hx) (HG.sy (Γ := []) (e_z hy)))) (fun a => by
    eqs [ins_t0 hx, ins_t0 hy]
    have o : OK [Eq' (Ad (Ad x y) (fv a)) (Ad x (Ad y (fv a)))] := ok_nil.cons (by simp [hx, hy])
    have p : Tm 0 (Ad y (fv a)) := by simp [hy]
    exact ((HG.tr' (Γ := [_]) ((e_S (tm_Ad.mpr ⟨hx, hy⟩) tm_fv).up o) (HG.sc (HG.at o (by simp)))).tr' ((e_S hx p).up o).sy).tr' (add_cg ((hv_r hx).up o) ((e_S hy tm_fv).up o).sy)) hz
  revert this; eqs [ins_t0 hx, ins_t0 hy]; exact id
/-- (x + y) + z = (x + z) + y. -/
theorem ad_rc (hx : Tm 0 x) (hy : Tm 0 y) (hz : Tm 0 z) : Hv (Eq' (Ad (Ad x y) z) (Ad (Ad x z) y)) :=
  HG.tr' (Γ := []) (ad_as hx hy hz) (HG.tr' (Γ := []) (add_cg (Γ := []) (hv_r hx) (ad_cm hy hz)) (HG.sy (Γ := []) (ad_as hx hz hy)))
/-- 0 · y = 0. -/
theorem z_mu (hy : Tm 0 y) : Hv (Eq' (Mu (cst 0) y) (cst 0)) := by
  have := ind_f (F := Eq' (Mu (cst 0) (bv 0)) (cst 0)) (by simp [lt01]) (by eqs []; exact e_mz tm_zero) (fun a => by
    eqs []
    have o : OK [Eq' (Mu (cst 0) (fv a)) (cst 0 : 𝔐.N)] := ok_nil.cons (by simp)
    exact (HG.tr' (Γ := [_]) ((e_mS tm_zero tm_fv).up o) ((e_z (tm_Mu.mpr ⟨tm_zero, tm_fv⟩)).up o)).tr' (HG.at o (by simp))) hy
  revert this; eqs []; exact id
/-- Sx · y = x · y + y. -/
theorem s_mu (hx : Tm 0 x) (hy : Tm 0 y) : Hv (Eq' (Mu (Sc x) y) (Ad (Mu x y) y)) := by
  have := ind_f (F := Eq' (Mu (Sc x) (bv 0)) (Ad (Mu x (bv 0)) (bv 0))) (by simp [lt01, tm1 hx]) (by
    eqs [ins_t0 hx]
    exact HG.tr' (Γ := []) (e_mz (tm_Sc.mpr hx)) (HG.sy (Γ := []) (HG.tr' (Γ := []) (e_z (tm_Mu.mpr ⟨hx, tm_zero⟩)) (e_mz hx)))) (fun a => by
    eqs [ins_t0 hx]
    have o : OK [Eq' (Mu (Sc x) (fv a)) (Ad (Mu x (fv a)) (fv a))] := ok_nil.cons (by simp [hx])
    have m : Tm 0 (Mu x (fv a)) := by simp [hx]
    have q : Tm 0 (Ad (Mu x (fv a)) (fv a)) := by simp [hx]
    have q' : Tm 0 (Ad (Mu x (fv a)) x) := by simp [hx]
    -- Sx·Sa = Sx·a + Sx = (xa + a) + Sx = S((xa + a) + x) = S((xa + x) + a) = (xa + x) + Sa = x·Sa + Sa
    have e0 : HG [_] _ := HG.at o List.mem_cons_self
    have e1 := (HG.tr' (Γ := [_]) ((e_mS (tm_Sc.mpr hx) tm_fv).up o) (add_cg e0 ((hv_r (tm_Sc.mpr hx)).up o))).tr' ((e_S q hx).up o)
    have e2 := (e1.tr' (HG.sc ((ad_rc m tm_fv hx).up o))).tr' ((e_S q' tm_fv).up o).sy
    exact e2.tr' (add_cg ((e_mS hx tm_fv).up o).sy ((hv_r (tm_Sc.mpr tm_fv)).up o))) hy
  revert this; eqs [ins_t0 hx]; exact id
theorem mu_cm (hx : Tm 0 x) (hy : Tm 0 y) : Hv (Eq' (Mu x y) (Mu y x)) := by
  have := ind_f (F := Eq' (Mu x (bv 0)) (Mu (bv 0) x)) (by simp [lt01, tm1 hx]) (by
    eqs [ins_t0 hx]; exact HG.tr' (Γ := []) (e_mz hx) (HG.sy (Γ := []) (z_mu hx))) (fun a => by
    eqs [ins_t0 hx]
    have o : OK [Eq' (Mu x (fv a)) (Mu (fv a) x)] := ok_nil.cons (by simp [hx])
    exact (HG.tr' (Γ := [_]) ((e_mS hx tm_fv).up o) (add_cg (HG.at o (by simp)) ((hv_r hx).up o))).tr' ((s_mu tm_fv hx).up o).sy) hy
  revert this; eqs [ins_t0 hx]; exact id
theorem mu_l (h : HG Γ (Eq' s t)) (hx : Tm 0 x) : HG Γ (Eq' (Mu s x) (Mu t x)) := by
  obtain ⟨hs, ht⟩ := hf_eq.mp h.fo.2
  have o : OK [Eq' s t] := ok_nil.cons (by simp [hs, ht])
  have := ind_a (a := Eq' (Eq' s t) (Eq' (Mu s (bv 0)) (Mu t (bv 0)))) (C := Eq' s t) (F := Eq' (Mu s (bv 0)) (Mu t (bv 0))) (by simp [lt01, tm1 hs, tm1 ht])
    (fun h => absurd (oc_ltn (a := Eq' (Eq' s t) (Eq' (Mu s (bv 0)) (Mu t (bv 0)))) (x := Eq' (Eq' s t) (Eq' (Mu s (bv 0)) (Mu t (bv 0)))) (by rw [oc_Eq]; exact .inl h)) (lt_irrefl _))
    (fun h => absurd (oc_ltn (a := Eq' (Eq' s t) (Eq' (Mu s (bv 0)) (Mu t (bv 0)))) (x := Eq' (Eq' s t) (Eq' (Mu s (bv 0)) (Mu t (bv 0)))) (by rw [oc_Eq]; exact .inr h)) (lt_irrefl _)) (by
    eqs [ins_t0 hs, ins_t0 ht]
    exact ((e_mz hs).up o).tr' ((e_mz ht).up o).sy) (by
    eqs [ins_t0 hs, ins_t0 ht]
    generalize Eq' (Eq' s t) (Eq' (Mu s (bv 0)) (Mu t (bv 0))) = a
    have o : OK [Eq' (Mu s (fv a)) (Mu t (fv a)), Eq' s t] := o.cons (by simp [hs, ht])
    exact (HG.tr' (Γ := [_, _]) ((e_mS hs tm_fv).up o) (add_cg (HG.at o (by simp)) (HG.at o (by simp)))).tr' ((e_mS ht tm_fv).up o).sy) hx
  revert this; eqs [ins_t0 hs, ins_t0 ht]; intro this
  exact (Hv.up this h.fo.1).mp h
/-- **s = t, x = y give s · x = t · y.** -/
theorem mul_cg (h : HG Γ (Eq' s t)) (k : HG Γ (Eq' x y)) : HG Γ (Eq' (Mu s x) (Mu t y)) := by
  obtain ⟨hs, ht⟩ := hf_eq.mp h.fo.2; obtain ⟨hx, hy⟩ := hf_eq.mp k.fo.2
  exact (mu_l h hx).tr' ((((mu_cm ht hx).up h.fo.1).tr' (mu_l k ht)).tr' ((mu_cm hy ht).up h.fo.1))

/-! ### Comprehension -/

/-- ∀x(x ∈ Y ↔ A(x)), Y the set variable number a. -/
noncomputable def Ea (a A : 𝔐.N) : 𝔐.N := Al (Eqv (El (bv 0) (fX a)) A)
theorem hf_Ea (f : Hf 1 0 A) : Hf 0 0 (Ea a A) := by simp [Ea, f, lt01]
theorem HG.ea (h : HG Γ (Ea a A)) (ht : Tm 0 t) : HG Γ (Cj (Im (El t (fX a)) (ins false t 0 A)) (Im (ins false t 0 A) (El t (fX a)))) := by
  have := h.inst ht
  simp only [ins_Or, ins_El, ins_bv0, ins_fX, ins_Ne, ins_cst] at this; exact this
theorem HG.cjl (h : HG Γ (Cj A B)) : HG Γ A ∧ HG Γ B := by
  have f := h.fo.2
  have o := h.fo.1
  simp only [hf_im, hf_fa, and_true] at f
  obtain ⟨a, b⟩ := f
  have up {Z : 𝔐.N} (z : Hf 0 0 Z) (k : HG [B, A] Z) : HG Γ Z := ((hg_cj b a).mp k |> fun k => (Hv.up (Γ := Γ) k o).mp (by
    -- Cj B A from Cj A B
    have q : HG [Cj A B] (Cj B A) := by
      have c : HG [B, A] (Cj B A) := (hg_cj b a).mpr (hv_i (by simp [a, b]))
      have c' : HG [A, B] (Cj B A) := by
        have o2 : OK [A, B] := (ok_nil.cons b).cons a
        have c2 : Hv (Im A (Im B (Cj B A))) := c
        exact ((c2.up o2).mp (HG.at o2 (by simp))).mp (HG.at o2 (by simp))
      exact (hg_cj a b).mp c'
    exact (Hv.up (Γ := Γ) q o).mp h))
  have o2 : OK [B, A] := (ok_nil.cons a).cons b
  exact ⟨up a (HG.at o2 (by simp)), up b (HG.at o2 (by simp))⟩
/-- **t ∈ Y ↔ A(t).** -/
theorem HG.ea' (h : HG Γ (Ea a A)) (ht : Tm 0 t) : HG Γ (Im (El t (fX a)) (ins false t 0 A)) ∧ HG Γ (Im (ins false t 0 A) (El t (fX a))) := (h.ea ht).cjl
/-- **Y with ∀x(x ∈ Y ↔ A(x)) may be assumed**, if Y is new and A has no quantifier over sets. -/
theorem cmp_el (f : Hf 1 0 A) (sA : sh A = 0) (oA : ¬ Oc (fX a) A) (oC : ¬ Oc (fX a) C) (h : Hv (Im (Ea a A) C)) : Hv C := by
  have c : Hf 0 0 C := (hf_im.mp h.f).2
  have e := hf_Ea (a := a) f
  have o : OK [Im C Fa] := ok_nil.cons (hf_ne.mpr c)
  have f1 : Hf 1 1 A := by have := hf_mono f; rwa [_root_.zero_add] at this
  let F : 𝔐.N := Nt (Al (Eqv (El (bv 0) (bX 0)) A))
  have hF : Hf 0 1 F := by simp [F, f1, lt01]
  have iA : ins true (fX a) 0 A = A := by have := insX_id f (a := a); exact this
  have iF : ins true (fX a) 0 F = Nt (Ea a A) := by
    simp only [F, Ea, ins_Or, ins_Al, ins_El, ins_Ne, ins_cst, ins_bv', ic_s1, _root_.add_zero, iA]; rw [ins_bX, if_pos rfl]
  have g : Hv (Im (Im C Fa) (As F)) := Hv.genX (a := a) (by
    rw [iF]
    have o' : OK [Ea a A, Im C Fa] := o.cons e
    have a1 : HG [Ea a A, Im C Fa] (Ea a A) := HG.at o' (by simp)
    have a2 : HG [Ea a A, Im C Fa] (Im C Fa) := HG.at o' (by simp)
    have r : HG [Ea a A, Im C Fa] Fa := a2.mp ((h.up o').mp a1)
    exact r) hF (by simp only [oc_Or, oc_Ne, oc_cst]; tauto) (by simp only [F, oc_Or, oc_Ne, oc_cst, oc_Al, oc_El, oc_bv, oc_bX]; tauto)
  have k : Hv (Nt (As F)) := ⟨_, hder_comp.1.mpr ⟨f, sA⟩, hder_comp (b := 0) (c := 0).2⟩
  have r : HG [Im C Fa] Fa := (k.up o).mp g
  exact HG.byc (Γ := []) r
/-- **A(t) → ∀x(x = t → A(x))**, for A without quantifiers over sets. -/
theorem leib (f : Hf 1 0 A) (sA : sh A = 0) (ht : Tm 0 t) : Hv (Im (ins false t 0 A) (Al (Im (Eq' (bv 0) t) A))) := by
  have it := hf_ins (c := t) ht (k := 0) (J := 0) (A := A) (by rwa [_root_.zero_add])
  let F : 𝔐.N := Im (Eq' (bv 0) t) A
  have hF : Hf 1 0 F := by simp [F, f, lt01, tm1 ht]
  let b : 𝔐.N := Im (ins false t 0 A) F
  have ob : ¬ Oc (fv b) (Im (ins false t 0 A) F) := fun h => lt_irrefl _ (oc_ltn h)
  have ob1 : ¬ Oc (fv b) (ins false t 0 A) := fun h => ob (by rw [oc_Or]; exact .inl h)
  have ob2 : ¬ Oc (fv b) F := fun h => ob (by rw [oc_Or]; exact .inr h)
  refine Hv.gen (a := b) ?_ hF ob1 ob2
  have iF : ins false (fv b) 0 F = Im (Eq' (fv b) t) (ins false (fv b) 0 A) := by simp only [F, ins_Or, ins_Eq, ins_bv0, ins_t0 ht]
  rw [iF]
  have ib := hf_ins (c := fv b) tm_fv (k := 0) (J := 0) (A := A) (by rwa [_root_.zero_add])
  let c : 𝔐.N := Im A (Im (ins false t 0 A) (Im (Eq' (fv b) t) (ins false (fv b) 0 A)))
  have oc : ¬ Oc (fX c) c := fun h => lt_irrefl _ (oc_lt (b := true) h)
  refine cmp_el (a := c) f sA (fun h => oc (by simp only [c, oc_Or]; exact .inl h)) (fun h => oc (by rw [show c = Im A _ from rfl, oc_Or]; exact .inr h)) ?_
  change HG [Eq' (fv b) t, ins false t 0 A, Ea c A] (ins false (fv b) 0 A)
  have o : OK [Eq' (fv b) t, ins false t 0 A, Ea c A] := ((ok_nil.cons (hf_Ea f)).cons it).cons (by simp [ht])
  have e : HG [Eq' (fv b) t, ins false t 0 A, Ea c A] (Ea c A) := HG.at o (by simp)
  have a1 : HG [Eq' (fv b) t, ins false t 0 A, Ea c A] (ins false t 0 A) := HG.at o (by simp)
  have a2 : HG [Eq' (fv b) t, ins false t 0 A, Ea c A] (Eq' (fv b) t) := HG.at o (by simp)
  have x : HG [Eq' (fv b) t, ins false t 0 A, Ea c A] (Im (Eq' t (fv b)) (Im (El t (fX c)) (El (fv b) (fX c)))) := Hv.up ⟨_, hder_xeq.1.mpr ⟨ht, tm_fv, vb_fX⟩, hder_xeq.2⟩ o
  exact (e.ea' tm_fv).1.mp ((x.mp a2.sy).mp ((e.ea' ht).2.mp a1))
end LogicUnity.CrossRepo.WeakBase.Gts.Hil
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.leib
