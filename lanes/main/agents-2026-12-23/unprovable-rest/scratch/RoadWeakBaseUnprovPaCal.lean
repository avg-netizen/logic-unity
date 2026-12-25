import LogicUnity.CrossRepo.RoadWeakBaseGtzHilDrv

/-!
# WEAK BASE: working in the usual coded Peano arithmetic, in every model of RCA₀

* `Hv A`: the usual coded system (`HDer`) derives A. **`HG Γ A`**: it derives G_n → … → G₁ → A, for a list Γ = G₁, …, G_n of Lean; so the deduction theorem holds by definition.
* `HG.mp`, `HG.at`, `HG.exf`, `HG.byc`, `HG.inst`, `Hv.gen`: modus ponens, assumptions, ex falso, proof by contradiction, ∀. **`ind_a`**: induction with a new variable a, `ind_f`: for every closed term.
* **`add_cg`, `mul_cg`**: s = t and u = v give s + u = t + v and s · u = t · v. The usual system has no such axiom; they are derived by induction, by way of commutativity.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gtz.Std RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐] {A B C F G s t r x y z a : 𝔐.N} {Γ : List 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **The usual system derives A.** -/
def Hv (A : 𝔐.N) : Prop := ∃ d, HDer d ∧ fml d = A
theorem Hv.f (h : Hv A) : Hf 0 A := by obtain ⟨d, h, rfl⟩ := h; exact hder_hf h
theorem Hv.mp (h : Hv (Im A B)) (k : Hv A) : Hv B := by
  obtain ⟨a, b⟩ := hf_im.mp h.f
  obtain ⟨d, h, e⟩ := h; obtain ⟨d', k, e'⟩ := k
  exact ⟨_, hder_mp.mpr ⟨a, b, ⟨k, e'⟩, h, e⟩, fml_mp⟩
theorem hv_k (a : Hf 0 A) (b : Hf 0 B) : Hv (Im A (Im B A)) := ⟨_, hder_k1a.1.mpr ⟨a, b⟩, hder_k1a (c := 0).2⟩
theorem hv_s (a : Hf 0 A) (b : Hf 0 B) (c : Hf 0 C) : Hv (Im (Im A B) (Im (Im A (Im B C)) (Im A C))) := ⟨_, hder_k1b.1.mpr ⟨a, b, c⟩, hder_k1b.2⟩
theorem hv_i (a : Hf 0 A) : Hv (Im A A) := ((hv_s a (hf_im.mpr ⟨a, a⟩) a).mp (hv_k a a)).mp (hv_k a (hf_im.mpr ⟨a, a⟩))
theorem Hv.gen (h : Hv (Im C (ins (fv a) 0 F))) (f : Hf 1 F) (o : ¬ Oc a C) (o' : ¬ Oc a F) : Hv (Im C (Al F)) := by
  obtain ⟨d, h, e⟩ := h
  exact ⟨_, hder_gen.mpr ⟨by have := hder_hf h; rw [e] at this; exact (hf_im.mp this).1, f, ⟨o, o'⟩, h, e⟩, fml_gen⟩

/-- **From the assumptions Γ.** -/
def HG : List 𝔐.N → 𝔐.N → Prop
  | [], A => Hv A
  | G :: Γ, A => HG Γ (Im G A)
/-- The assumptions are formulas. -/
def OK (Γ : List 𝔐.N) : Prop := ∀ G ∈ Γ, Hf 0 G
theorem OK.cons (h : OK Γ) (g : Hf 0 G) : OK (G :: Γ) := fun X m => by rcases List.mem_cons.mp m with rfl | m; exacts [g, h X m]
theorem OK.tl (h : OK (G :: Γ)) : OK Γ := fun X m => h X (List.mem_cons_of_mem _ m)
theorem OK.hd (h : OK (G :: Γ)) : Hf 0 G := h G List.mem_cons_self
theorem ok_nil : OK ([] : List 𝔐.N) := fun _ m => by simp at m
theorem HG.fo : ∀ {Γ : List 𝔐.N} {A : 𝔐.N}, HG Γ A → OK Γ ∧ Hf 0 A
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
theorem HG.wk (h : HG Γ A) (g : Hf 0 G) : HG (G :: Γ) A := HG.mp (Γ := Γ) ((hv_k h.fo.2 g).up h.fo.1) h
theorem HG.at : ∀ {Γ : List 𝔐.N}, OK Γ → A ∈ Γ → HG Γ A
  | [], _, m => by simp at m
  | G :: Γ, o, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact (hv_i o.hd).up (Γ := Γ) o.tl
    · exact (HG.at o.tl m).wk o.hd
theorem HG.dne (h : HG Γ (Im (Im A Fa) Fa)) : HG Γ A := HG.mp (Hv.up ⟨_, hder_k8.1.mpr (hf_im.mp (hf_im.mp h.fo.2).1).1, hder_k8 (b := 0) (c := 0).2⟩ h.fo.1) h
theorem HG.exf (h : HG Γ Fa) (a : Hf 0 A) : HG Γ A := HG.dne (h.wk (G := Im A Fa) (hf_im.mpr ⟨a, hf_fa⟩))
/-- By contradiction. -/
theorem HG.byc (h : HG (Im A Fa :: Γ) Fa) : HG Γ A := HG.dne h
theorem hf_ne : Hf 0 (Im A Fa) ↔ Hf 0 A := by rw [hf_im]; exact and_iff_left hf_fa
theorem HG.inst (h : HG Γ (Al F)) (ht : Tm 0 t) : HG Γ (ins t 0 F) := by
  have f : Hf 1 F := by have := hf_al.mp h.fo.2; rwa [zero_add] at this
  exact HG.mp (Hv.up ⟨_, hder_k10.1.mpr ⟨f, ht⟩, hder_k10 (c := 0).2⟩ h.fo.1) h

theorem oc_nxt (h : ¬ Oc a A) (k : 𝔐.N) (f : Hf x A) : ¬ Oc a (nxt k A) := by
  have T : ∀ {K t : 𝔐.N}, Tm K t → ∀ k, ¬ Oc a t → ¬ Oc a (nxt k t) := fun {K t} h k =>
    tm_ind (R := fun t => ¬ Oc a t → ¬ Oc a (nxt k t)) (by gdd [sig_oc.ap2, fn_nxt.app2]) (by simp) (by simp)
      (fun i _ _ => by by_cases e : i = k; · { rw [e, nxt_same]; simp }; · { rw [nxt_other e]; simp }) (fun _ a => by simpa using a) (fun _ _ a b => by simp only [nxt_Ad, oc_Ad]; tauto) (fun _ _ a b => by simp only [nxt_Mu, oc_Mu]; tauto) h
  exact hf_ind (R := fun A _ k => ¬ Oc a A → ¬ Oc a (nxt k A)) (by gdd [sig_oc.ap2, fn_nxt.app2]) (fun _ _ _ => by simp) (fun _ _ _ k a b => by have := T a k; have := T b k; simp only [nxt_Eq, oc_Eq]; tauto)
    (fun _ _ _ _ _ _ a b => by simp only [nxt_Im, oc_Or]; tauto) (fun _ _ _ _ a => by simpa using a) f k h
/-- **Induction**, with a variable a that occurs neither in the assumption C nor in F. -/
theorem ind_a (f : Hf 1 F) (o : ¬ Oc a C) (o' : ¬ Oc a F) (z : HG [C] (ins (cst 0) 0 F)) (s : HG [C] (Im (ins (fv a) 0 F) (ins (Sc (fv a)) 0 F))) (ht : Tm 0 t) : HG [C] (ins t 0 F) := by
  have l : (0 : 𝔐.N) < 1 := by have := lt_succ_self (0 : 𝔐.N); rwa [zero_add] at this
  have g : HG [C] (Al (Im F (nxt 0 F))) := Hv.gen (a := a) (by rw [ins_Or, ins_nxt f]; exact s) (hf_im.mpr ⟨f, hf_nxt f l⟩) o (by rw [oc_Or]; exact fun h => h.elim o' (oc_nxt o' 0 f))
  exact (HG.mp (HG.mp (Hv.up ⟨_, hder_k13.1.mpr f, hder_k13 (b := 0) (c := 0).2⟩ z.fo.1) z) g).inst ht
/-- Without an assumption. -/
theorem ind_f (f : Hf 1 F) (z : Hv (ins (cst 0) 0 F)) (s : ∀ a, Hv (Im (ins (fv a) 0 F) (ins (Sc (fv a)) 0 F))) (ht : Tm 0 t) : Hv (ins t 0 F) := by
  have c : Hf 0 (Im Fa Fa : 𝔐.N) := hf_im.mpr ⟨hf_fa, hf_fa⟩
  have o : OK [(Im Fa Fa : 𝔐.N)] := ok_nil.cons c
  exact Hv.mp (ind_a (a := F) (C := Im Fa Fa) f (by simp) (fun h => lt_irrefl _ (oc_lt h)) (z.up o) ((s F).up o) ht) (hv_i hf_fa)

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
theorem ins_t0 (h : Tm 0 t) (c k : 𝔐.N) : ins c k t = t :=
  tm_ind (R := fun t => ins c k t = t) (by gdd [fn_ins.app3]) (by simp) (by simp) (fun i l => absurd l (RCA0.not_lt_zero i)) (fun _ a => by simp [a]) (fun _ _ a b => by simp [a, b]) (fun _ _ a b => by simp [a, b]) h
theorem lt01 : (0 : 𝔐.N) < 1 := by have := lt_succ_self (0 : 𝔐.N); rwa [zero_add] at this
theorem tm1 (h : Tm 0 t) : Tm 1 t := tm_mono h zero_le
/-- Substitution into an equation with closed terms and the open variable. -/
macro "eqs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [ins_Eq, ins_Ad, ins_Mu, ins_Sc, ins_cst, ins_bv_same, $ts,*])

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
    (fun h => absurd (oc_lt (a := Eq' (Eq' s t) (Eq' (Ad s (bv 0)) (Ad t (bv 0)))) (x := Eq' (Eq' s t) (Eq' (Ad s (bv 0)) (Ad t (bv 0)))) (by rw [oc_Eq]; exact .inl h)) (lt_irrefl _))
    (fun h => absurd (oc_lt (a := Eq' (Eq' s t) (Eq' (Ad s (bv 0)) (Ad t (bv 0)))) (x := Eq' (Eq' s t) (Eq' (Ad s (bv 0)) (Ad t (bv 0)))) (by rw [oc_Eq]; exact .inr h)) (lt_irrefl _)) (by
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
    (fun h => absurd (oc_lt (a := Eq' (Eq' s t) (Eq' (Mu s (bv 0)) (Mu t (bv 0)))) (x := Eq' (Eq' s t) (Eq' (Mu s (bv 0)) (Mu t (bv 0)))) (by rw [oc_Eq]; exact .inl h)) (lt_irrefl _))
    (fun h => absurd (oc_lt (a := Eq' (Eq' s t) (Eq' (Mu s (bv 0)) (Mu t (bv 0)))) (x := Eq' (Eq' s t) (Eq' (Mu s (bv 0)) (Mu t (bv 0)))) (by rw [oc_Eq]; exact .inr h)) (lt_irrefl _)) (by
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
end LogicUnity.CrossRepo.WeakBase.Gtz.Hil
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Hil.mul_cg
