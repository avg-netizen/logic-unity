import RoadWeakBaseUnpSetURpl
import LogicUnity.CrossRepo.RoadWeakBaseRamEmb

/-!
# WEAK BASE: derivations of the system S with set terms go into the usual second-order arithmetic on codes, in every model of RCA₀

* **`der_hv`**: if d is a derivation of S, the usual system (set variables, comprehension as axioms, no set terms) derives `ds (need d)`. Σ⁰₁ induction on d, one case for each rule. The cases for the rules of PAT are made from `RoadWeakBaseUnprovPaRev` by a script. New: the axiom s ≠ t, s ∉ X, t ∈ X; the two rules for {x : A} (`mb_in`, `mb_out`); ∃X F from F(T), where for T = {x : A} comprehension gives a set variable with the same elements and `rpl_all` puts it for T; ∀X F.
* **`s_u2_iff`**: S has a derivation of the empty sequent iff the usual system derives ⊥.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐] {A B C F G s t x y a k K c l D X : 𝔐.N} {Γ : List 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The entries of an end sequent are formulas. -/
theorem fl_need {d : 𝔐.N} (h : Der d) : Fl (need d) := fun X m => (Ram.der_emb (V := 0) h).2.2 X (mem_lt m) m
/-- From s = t and s ∈ Y to t ∈ Y, without set terms. For Y = {x : A} the axiom is used for a new set variable with the same elements. -/
theorem mb_eq {Y : 𝔐.N} (hs : Tm 0 s) (ht : Tm 0 t) (hY : St 0 0 Y) : HG [Eq' s t, mb s Y] (mb t Y) := by
  have fm : Hf 0 0 (mb s Y) := by have := (hf_un (w_El.mpr ⟨hs, hY⟩ : Fm 0 0 (El s Y))).1; rwa [un_El] at this
  have fe : Hf 0 0 (Eq' s t) := by simp [hs, ht]
  have ax (a : 𝔐.N) : Hv (Im (Eq' s t) (Im (El s (fX a)) (El t (fX a)))) := ⟨_, hder_xeq.1.mpr ⟨hs, ht, vb_fX⟩, hder_xeq.2⟩
  rcases sw_cases hY with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, sA, w⟩
  · rw [mb_fX] at fm ⊢; rw [mb_fX]
    have o : OK [Eq' s t, El s (fX x)] := (ok_nil.cons fm).cons fe
    have a1 : HG [Eq' s t, El s (fX x)] (Eq' s t) := HG.at o (by simp)
    have a2 : HG [Eq' s t, El s (fX x)] (El s (fX x)) := HG.at o (by simp)
    exact (((ax x).up o).mp a1).mp a2
  · exact absurd l (RCA0.not_lt_zero x)
  · have fA : Fm 1 0 A := by rwa [_root_.zero_add] at w
    have hA := hf_un fA
    let c : 𝔐.N := Im (un A) (Im (mb s (Cm A)) (Im (Eq' s t) (mb t (Cm A))))
    have oc : ¬ Oc (fX c) c := fun h => lt_irrefl _ (oc_lt (b := true) h)
    have o1 : ¬ Oc (fX c) (un A) := fun h => oc (by rw [show c = Im (un A) _ from rfl, oc_Or]; exact .inl h)
    have o2 : ¬ Oc (fX c) (Im (mb s (Cm A)) (Im (Eq' s t) (mb t (Cm A)))) := fun h => oc (by rw [show c = Im (un A) _ from rfl, oc_Or]; exact .inr h)
    clear_value c
    have q : HG [Eq' s t, mb s (Cm A), Ea c (un A)] (mb t (Cm A)) := by
      have o' : OK [Eq' s t, mb s (Cm A), Ea c (un A)] := ((ok_nil.cons (hf_Ea hA.1)).cons fm).cons fe
      have b1 : HG [Eq' s t, mb s (Cm A), Ea c (un A)] (Eq' s t) := HG.at o' (by simp)
      have b2 : HG [Eq' s t, mb s (Cm A), Ea c (un A)] (mb s (Cm A)) := HG.at o' (by simp)
      have b3 : HG [Eq' s t, mb s (Cm A), Ea c (un A)] (Ea c (un A)) := HG.at o' (by simp)
      have x := (ax c).up o'
      exact mb_in ht fA sA ((b3.ea' ht).1.mp ((x.mp b1).mp ((b3.ea' hs).2.mp (mb_out hs b2))))
    have r : Hv (Im (mb s (Cm A)) (Im (Eq' s t) (mb t (Cm A)))) := cmp_el (a := c) hA.1 (sh_un fA sA).1 o1 o2 q
    exact r

/-- **What S derives, the usual system with set variables derives.** -/
theorem der_hv {d : 𝔐.N} (h : Der d) : Hv (ds (need d)) := by
  refine hv_ind (P := fun d => Der d) (H := fun d => ds (need d)) (by gdd [sig_der.ap1]) (by gdd [fn_ds.app1, fn_need.app1]) (fun d ih H => ?_) d h
  have fl := fl_need H
  have K : Im1 (need d) (ds (need d)) := ⟨hf_ds fl, fun X m => ds_in fl m⟩
  have oD : ∀ a, (∀ X, Mem X (need d) → ¬ Oc a X) → ¬ Oc a (ds (need d)) := fun a => oc_ds fl
  have hD := K.1
  have hN := hf_ne.mpr hD
  -- from a premise: C follows if it follows from each entry of its end sequent
  have pr {e C : 𝔐.N} (l : e < d) (he : Der e) (c : Hf 0 0 C) (k : ∀ X, Mem X (need e) → HG [un X] C) : Hv C := ds_el (ih e l he) (fl_need he) c k
  have uf {e X : 𝔐.N} (he : Der e) (m : Mem X (need e)) := (hf_un (fl_need he X m)).1
  have l4 : ∀ {j a b c e f}, d = dn j a b c e f → e < d := fun {j a b c e f} g => by
    have := q4_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q4 d = e by rw [g]; simp] at this
  have l5 : ∀ {j a b c e f}, d = dn j a b c e f → f < d := fun {j a b c e f} g => by
    have := q5_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q5 d = f by rw [g]; simp] at this
  generalize ds (need d) = D at *
  rcases der_cases H with ⟨j, s, t, u, v, g⟩ | ⟨i, A, B, e, g⟩ | ⟨A, B, e, f, g⟩ | ⟨F, t, e, g⟩ | ⟨F, a, e, g⟩ | ⟨F, a, t, e, f, g⟩ | ⟨C, e, f, g⟩ | ⟨s, t, Y, g⟩ | ⟨F, t, e, g⟩ | ⟨F, t, e, g⟩ | ⟨F, T, e, g⟩ | ⟨F, a, e, g⟩
  · rw [g] at H K
    obtain ⟨i, hs, ht, hu, hv⟩ := der_ax.mp H
    rw [need_ax] at K
    exact ax_hv i hs ht hu hv K
  · have H' := H; rw [g] at H'
    obtain ⟨hi, fAB, he⟩ := der_or.mp H'
    obtain ⟨fA, fB⟩ := w_Or.mp fAB
    have nd X : Mem X (need d) ↔ X = Or' A B ∨ Mem X (need e) ∧ X ≠ open Classical in if i = 0 then A else B := by rw [g]; exact need_or
    refine pr (l4 g) he hD fun X m => ?_
    have fX := uf he m
    by_cases x : X = open Classical in if i = 0 then A else B
    · refine K.hit ((nd _).mpr (.inl rfl)) ?_
      rw [un_Or]
      change HG [dn' A, un X] (un B)
      have o : OK [dn' A, un X] := (ok_nil.cons fX).cons (hf_un fA).2
      by_cases i0 : i = 0
      · rw [if_pos i0] at x; subst x
        exact HG.exf (clash fA (HG.at o (by simp)) (HG.at o (by simp))) (hf_un fB).1
      · rw [if_neg i0] at x; subst x
        exact HG.at o (by simp)
    · exact K.th (ok_nil.cons fX) ((nd _).mpr (.inr ⟨m, x⟩)) (by simp)
  · have H' := H; rw [g] at H'
    obtain ⟨fAB, he, hf⟩ := der_and.mp H'
    obtain ⟨fA, fB⟩ := w_An.mp fAB
    have nd X : Mem X (need d) ↔ X = An A B ∨ Mem X (need e) ∧ X ≠ A ∨ Mem X (need f) ∧ X ≠ B := by rw [g]; exact need_and
    have uB := (hf_un fB).1
    have h1 : Hv (Im (un B) D) := pr (l4 g) he (hf_im.mpr ⟨uB, hD⟩) fun X m => by
      change HG [un B, un X] D
      have o : OK [un B, un X] := (ok_nil.cons (uf he m)).cons uB
      by_cases x : X = A
      · subst x
        refine K.hit ((nd _).mpr (.inl rfl)) ?_
        rw [un_An]
        change HG [Im (un X) (dn' B), un B, un X] Fa
        have o' : OK [Im (un X) (dn' B), un B, un X] := o.cons (hf_im.mpr ⟨(hf_un fA).1, (hf_un fB).2⟩)
        have a : HG [Im (un X) (dn' B), un B, un X] (Im (un X) (dn' B)) := HG.at o' (by simp)
        exact clash fB (HG.at o' (by simp)) (a.mp (HG.at o' (by simp)))
      · exact K.th o ((nd _).mpr (.inr (.inl ⟨m, x⟩))) (by simp)
    refine pr (l5 g) hf hD fun X m => ?_
    by_cases x : X = B
    · subst x; exact h1
    · exact K.th (ok_nil.cons (uf hf m)) ((nd _).mpr (.inr (.inr ⟨m, x⟩))) (by simp)
  · have H' := H; rw [g] at H'
    obtain ⟨fE, ht, he⟩ := der_ex.mp H'
    have fF : Fm 1 0 F := by have := w_Ex.mp fE; rwa [_root_.zero_add] at this
    have nd X : Mem X (need d) ↔ X = Ex' F ∨ Mem X (need e) ∧ X ≠ ins false t 0 F := by rw [g]; exact need_exi
    refine pr (l4 g) he hD fun X m => ?_
    have fX := uf he m
    by_cases x : X = ins false t 0 F
    · refine K.hit ((nd _).mpr (.inl rfl)) ?_
      rw [un_Ex]
      change HG [Al (dn' F), un X] Fa
      have o : OK [Al (dn' F), un X] := (ok_nil.cons fX).cons (hf_al.mpr (by rw [_root_.zero_add]; exact (hf_un fF).2))
      have a : HG [Al (dn' F), un X] (Al (dn' F)) := HG.at o (by simp)
      have b := a.inst ht
      rw [← (un_ins ht fF 0).2, ← x] at b
      exact clash (fl_need he X m) (HG.at o (by simp)) b
    · exact K.th (ok_nil.cons fX) ((nd _).mpr (.inr ⟨m, x⟩)) (by simp)
  · have H' := H; rw [g] at H'
    obtain ⟨fA, he, oF, oX⟩ := der_all.mp H'
    have fF : Fm 1 0 F := by have := w_Al.mp fA; rwa [_root_.zero_add] at this
    have nd X : Mem X (need d) ↔ X = Al F ∨ Mem X (need e) ∧ X ≠ ins false (fv a) 0 F := by rw [g]; exact need_all
    have aD : ¬ Oc (fv a) (Im D Fa) := by
      have := oD (fv a) fun X m => by
        rcases (nd X).mp m with rfl | ⟨m, x⟩
        · rwa [oc_Al]
        · exact oX X m x
      simp only [oc_Or, oc_Ne, oc_cst]; tauto
    have fI : Hf 0 0 (ins false (fv a) 0 (un F)) := hf_ins tm_fv (by rw [_root_.zero_add]; exact (hf_un fF).1)
    have h1 : Hv (Im (Im D Fa) (ins false (fv a) 0 (un F))) := pr (l4 g) he (hf_im.mpr ⟨hN, fI⟩) fun X m => by
      change HG [Im D Fa, un X] (ins false (fv a) 0 (un F))
      have o : OK [Im D Fa, un X] := (ok_nil.cons (uf he m)).cons hN
      by_cases x : X = ins false (fv a) 0 F
      · rw [← (un_ins (by simp) fF 0).1, ← x]; exact HG.at o (by simp)
      · have n : HG [Im D Fa, un X] (Im D Fa) := HG.at o (by simp)
        exact HG.exf (n.mp (K.th o ((nd _).mpr (.inr ⟨m, x⟩)) (by simp))) fI
    have h2 : HG [Im D Fa] (Al (un F)) := h1.gen (hf_un fF).1 aD (oc_un fF oF).1
    have n : HG [Im D Fa] (Im D Fa) := HG.at (ok_nil.cons hN) (by simp)
    exact HG.byc (Γ := []) (n.mp (K.hit ((nd _).mpr (.inl rfl)) (by rwa [un_Al])))
  · have H' := H; rw [g] at H'
    obtain ⟨fF, ht, he, hf, oF, oX⟩ := der_ind.mp H'
    have nd X : Mem X (need d) ↔ X = ins false t 0 F ∨ Mem X (need e) ∧ X ≠ ins false (cst 0) 0 F ∨ Mem X (need f) ∧ X ≠ ng (ins false (fv a) 0 F) ∧ X ≠ ins false (Sc (fv a)) 0 F := by rw [g]; exact need_ind
    have uF := (hf_un fF).1
    have I {c : 𝔐.N} (hc : Tm 0 c) : Hf 0 0 (ins false c 0 (un F)) := hf_ins hc (by rw [_root_.zero_add]; exact uF)
    have n : HG [Im D Fa] (Im D Fa) := HG.at (ok_nil.cons hN) (by simp)
    -- the first premise
    have h0 : HG [Im D Fa] (ins false (cst 0) 0 (un F)) := pr (l4 g) he (hf_im.mpr ⟨hN, I tm_zero⟩) fun X m => by
      change HG [Im D Fa, un X] (ins false (cst 0) 0 (un F))
      have o : OK [Im D Fa, un X] := (ok_nil.cons (uf he m)).cons hN
      by_cases x : X = ins false (cst 0) 0 F
      · rw [← (un_ins (by simp) fF 0).1, ← x]; exact HG.at o (by simp)
      · have n : HG [Im D Fa, un X] (Im D Fa) := HG.at o (by simp)
        exact HG.exf (n.mp (K.th o ((nd _).mpr (.inr (.inl ⟨m, x⟩))) (by simp))) (I tm_zero)
    -- the second premise. Its other entries form a list r without a; D may contain a (in t, or from the first premise)
    let r := Gtz.rem (ng (ins false (fv a) 0 F)) (Gtz.rem (ins false (Sc (fv a)) 0 F) (need f))
    have mr X : Mem X r ↔ (Mem X (need f) ∧ X ≠ ins false (Sc (fv a)) 0 F) ∧ X ≠ ng (ins false (fv a) 0 F) := by simp only [r, Gtz.mem_rem]
    have fr : Fl r := fun X m => fl_need hf X ((mr X).mp m).1.1
    have K' : Im1 r (ds r) := ⟨hf_ds fr, fun X m => ds_in fr m⟩
    have aE : ¬ Oc (fv a) (ds r) := oc_ds fr fun X m => let q := (mr X).mp m; oX X q.1.1 q.2 q.1.2
    have rD : Hv (Im (ds r) D) := by
      exact ds_im fr hD fun X m => let q := (mr X).mp m; K.2 X ((nd _).mpr (.inr (.inr ⟨q.1.1, q.2, q.1.2⟩)))
    generalize ds r = E at K' aE rD
    have hE := K'.1
    have hN' := hf_ne.mpr hE
    have Ia := I (tm_fv (a := a)); have Is := I (tm_Sc.mpr (tm_fv (a := a)))
    have h1 : HG [Im E Fa] (Im (ins false (fv a) 0 (un F)) (ins false (Sc (fv a)) 0 (un F))) := pr (l5 g) hf (hf_im.mpr ⟨hN', hf_im.mpr ⟨Ia, Is⟩⟩) fun X m => by
      change HG [ins false (fv a) 0 (un F), Im E Fa, un X] (ins false (Sc (fv a)) 0 (un F))
      have o : OK [ins false (fv a) 0 (un F), Im E Fa, un X] := ((ok_nil.cons (uf hf m)).cons hN').cons Ia
      by_cases x : X = ng (ins false (fv a) 0 F)
      · have fI : Fm 0 0 (ins false (fv a) 0 F) := fm_ins0 tm_fv fF
        have p : HG [ins false (fv a) 0 (un F), Im E Fa, un X] (ins false (fv a) 0 (un F)) := HG.at o (by simp)
        have q : HG [ins false (fv a) 0 (un F), Im E Fa, un X] (un X) := HG.at o (by simp)
        have q' : HG [ins false (fv a) 0 (un F), Im E Fa, un X] (dn' (ins false (fv a) 0 F)) := by rw [← (un_ng fI).1, ← x]; exact q
        exact HG.exf (clash fI (by rw [(un_ins (by simp) fF 0).1]; exact p) q') Is
      by_cases x' : X = ins false (Sc (fv a)) 0 F
      · have q : HG [ins false (fv a) 0 (un F), Im E Fa, un X] (un X) := HG.at o (by simp)
        have e : un X = ins false (Sc (fv a)) 0 (un F) := by rw [x', (un_ins (by simp) fF 0).1]
        exact e ▸ q
      · have n : HG [ins false (fv a) 0 (un F), Im E Fa, un X] (Im E Fa) := HG.at o (by simp)
        exact HG.exf (n.mp (K'.th o ((mr _).mpr ⟨⟨m, x'⟩, x⟩) (by simp))) Is
    -- so ¬E → ∀x(A → A(Sx)), and ¬D → ¬E
    have l : (0 : 𝔐.N) < 1 := lt01
    have h2 : HG [Im E Fa] (Al (Im (un F) (nxt 0 (un F)))) := Hv.gen (a := a) (by rw [ins_Or, ins_nxt]; exact h1) (hf_im.mpr ⟨uF, hf_nxt uF l⟩)
      (by simp only [oc_Or, oc_Ne, oc_cst]; tauto) (by rw [oc_Or]; exact fun h => h.elim (oc_un fF oF).1 (oc_nxt (oc_un fF oF).1 0 uF))
    have o : OK [Im D Fa] := ok_nil.cons hN
    have nE : HG [Im D Fa] (Im E Fa) := by
      have o' : OK [E, Im D Fa] := o.cons hE
      have p : HG [E, Im D Fa] (Im D Fa) := HG.at o' (by simp)
      exact p.mp ((rD.up o').mp (HG.at o' (by simp)))
    have h3 : HG [Im D Fa] (Al (Im (un F) (nxt 0 (un F)))) := HG.mp (Hv.up h2 o) nE
    have h4 : HG [Im D Fa] (ins false t 0 (un F)) := (HG.mp (HG.mp (Hv.up ⟨_, hder_k13.1.mpr uF, hder_k13 (b := 0) (c := 0).2⟩ o) h0) h3).inst ht
    exact HG.byc (Γ := []) (n.mp (K.hit ((nd _).mpr (.inl rfl)) (by rw [(un_ins ht fF 0).1]; exact h4)))
  · have H' := H; rw [g] at H'
    obtain ⟨fC, he, hf⟩ := der_cut.mp H'
    have nd X : Mem X (need d) ↔ Mem X (need e) ∧ X ≠ C ∨ Mem X (need f) ∧ X ≠ ng C := by rw [g]; exact need_cut
    have dC := (hf_un fC).2
    have h1 : Hv (Im (dn' C) D) := pr (l4 g) he (hf_im.mpr ⟨dC, hD⟩) fun X m => by
      change HG [dn' C, un X] D
      have o : OK [dn' C, un X] := (ok_nil.cons (uf he m)).cons dC
      by_cases x : X = C
      · subst x; exact HG.exf (clash fC (HG.at o (by simp)) (HG.at o (by simp))) hD
      · exact K.th o ((nd _).mpr (.inl ⟨m, x⟩)) (by simp)
    refine pr (l5 g) hf hD fun X m => ?_
    by_cases x : X = ng C
    · change Hv (Im (un X) D); rw [x, (un_ng fC).1]; exact h1
    · exact K.th (ok_nil.cons (uf hf m)) ((nd _).mpr (.inr ⟨m, x⟩)) (by simp)
  · -- s ≠ t, s ∉ Y, t ∈ Y
    have H' := H; rw [g] at H'
    obtain ⟨hs, ht, hY⟩ := der_xs.mp H'
    have nd X : Mem X (need d) ↔ X = Ne' s t ∨ X = Nl s Y ∨ X = El t Y := by rw [g]; exact need_xs
    have fs : Fm 0 0 (El s Y) := w_El.mpr ⟨hs, hY⟩
    have key := mb_eq hs ht hY
    refine K.ne (Γ := []) ((nd _).mpr (.inl rfl)) ?_
    have k2 : HG [Eq' s t] (Im (mb s Y) D) := by
      have fm := key.fo.1.tl.hd
      have o : OK [mb s Y, Eq' s t] := (ok_nil.cons (key.fo.1.hd)).cons fm
      have a1 : HG [mb s Y, Eq' s t] (mb s Y) := HG.at o (by simp)
      have a2 : HG [mb s Y, Eq' s t] (Eq' s t) := HG.at o (by simp)
      have key' : Hv (Im (mb s Y) (Im (Eq' s t) (mb t Y))) := key
      have r : HG [mb s Y, Eq' s t] D := K.hit ((nd _).mpr (.inr (.inr rfl))) (by rw [un_El]; exact ((key'.up o).mp a1).mp a2)
      exact r
    -- either s ∈ Y, or the second entry holds
    refine HG.byc (Γ := [Eq' s t]) ?_
    have o : OK [Im D Fa, Eq' s t] := (ok_nil.cons key.fo.1.hd).cons hN
    have n : HG [Im D Fa, Eq' s t] (Im D Fa) := HG.at o (by simp)
    refine n.mp (K.hit ((nd _).mpr (.inr (.inl rfl))) ?_)
    rw [un_Nl]
    have o' : OK [mb s Y, Im D Fa, Eq' s t] := o.cons key.fo.1.tl.hd
    have a1 : HG [mb s Y, Im D Fa, Eq' s t] (mb s Y) := HG.at o' (by simp)
    have a2 : HG [mb s Y, Im D Fa, Eq' s t] (Eq' s t) := HG.at o' (by simp)
    have a3 : HG [mb s Y, Im D Fa, Eq' s t] (Im D Fa) := HG.at o' (by simp)
    have k3 : Hv (Im (Eq' s t) (Im (mb s Y) D)) := k2
    have r : HG [mb s Y, Im D Fa, Eq' s t] Fa := a3.mp (((k3.up o').mp a2).mp a1)
    exact r
  · -- t ∈ {x : F}
    have H' := H; rw [g] at H'
    obtain ⟨fE, he⟩ := der_me.mp H'
    obtain ⟨ht, sE⟩ := w_El.mp fE
    have ht := tt_tm.mp ht
    obtain ⟨sF, fF⟩ := sw_Cm.mp sE
    have fF : Fm 1 0 F := by rwa [_root_.zero_add] at fF
    have nd X : Mem X (need d) ↔ X = El t (Cm F) ∨ Mem X (need e) ∧ X ≠ ins false t 0 F := by rw [g]; exact need_me
    refine pr (l4 g) he hD fun X m => ?_
    have o : OK [un X] := ok_nil.cons (uf he m)
    by_cases x : X = ins false t 0 F
    · refine K.hit ((nd _).mpr (.inl rfl)) ?_
      rw [un_El]
      refine mb_in ht fF sF ?_
      rw [← (un_ins ht fF 0).1, ← x]; exact HG.at o (by simp)
    · exact K.th o ((nd _).mpr (.inr ⟨m, x⟩)) (by simp)
  · -- t ∉ {x : F}
    have H' := H; rw [g] at H'
    obtain ⟨fE, he⟩ := der_nm.mp H'
    obtain ⟨ht, sE⟩ := w_Nl.mp fE
    have ht := tt_tm.mp ht
    obtain ⟨sF, fF⟩ := sw_Cm.mp sE
    have fF : Fm 1 0 F := by rwa [_root_.zero_add] at fF
    have nd X : Mem X (need d) ↔ X = Nl t (Cm F) ∨ Mem X (need e) ∧ X ≠ ng (ins false t 0 F) := by rw [g]; exact need_nm
    have fi := fm_ins0 ht fF
    refine pr (l4 g) he hD fun X m => ?_
    have o : OK [un X] := ok_nil.cons (uf he m)
    by_cases x : X = ng (ins false t 0 F)
    · refine K.hit ((nd _).mpr (.inl rfl)) ?_
      rw [un_Nl]
      change HG [mb t (Cm F), un X] Fa
      have o' : OK [mb t (Cm F), un X] := o.cons (by have := (hf_un (w_El.mpr ⟨ht, sE⟩ : Fm 0 0 (El t (Cm F)))).1; rwa [un_El] at this)
      have a1 : HG [mb t (Cm F), un X] (mb t (Cm F)) := HG.at o' (by simp)
      have a2 : HG [mb t (Cm F), un X] (un X) := HG.at o' (by simp)
      have a3 : HG [mb t (Cm F), un X] (dn' (ins false t 0 F)) := by rw [← (un_ng fi).1, ← x]; exact a2
      exact clash fi (by rw [(un_ins ht fF 0).1]; exact mb_out ht a1) a3
    · exact K.th o ((nd _).mpr (.inr ⟨m, x⟩)) (by simp)
  · -- ∃X F(X) from F(T)
    have H' := H; rw [g] at H'
    obtain ⟨fE, hT, he⟩ := der_es.mp H'
    have fF : Fm 0 1 F := by have := w_Es.mp fE; rwa [_root_.zero_add] at this
    have nd X : Mem X (need d) ↔ X = Es F ∨ Mem X (need e) ∧ X ≠ ins true T 0 F := by rw [g]; exact need_es
    have fD : Hf 0 0 (As (dn' F)) := hf_as.mpr (by rw [_root_.zero_add]; exact (hf_un fF).2)
    -- from F(Y), Y a variable
    have var (a : 𝔐.N) : Hv (Im (un (ins true (fX a) 0 F)) (un (Es F))) := by
      have fi := fm_insX0 a fF
      rw [un_Es]
      change HG [As (dn' F), un (ins true (fX a) 0 F)] Fa
      have o : OK [As (dn' F), un (ins true (fX a) 0 F)] := (ok_nil.cons (hf_un fi).1).cons fD
      have a1 : HG [As (dn' F), un (ins true (fX a) 0 F)] (As (dn' F)) := HG.at o (by simp)
      have a2 : HG [As (dn' F), un (ins true (fX a) 0 F)] (un (ins true (fX a) 0 F)) := HG.at o (by simp)
      have a3 := a1.instX a
      rw [← (un_insX fF 0).2] at a3
      exact clash fi a2 a3
    refine pr (l4 g) he hD fun X m => ?_
    have fX' := uf he m
    have o : OK [un X] := ok_nil.cons fX'
    by_cases x : X = ins true T 0 F
    · refine K.hit ((nd _).mpr (.inl rfl)) ?_
      rcases sw_cases hT with ⟨-, a, rfl⟩ | ⟨b, rfl, l⟩ | ⟨A, rfl, sA, w⟩
      · rw [x]; exact var a
      · exact absurd l (RCA0.not_lt_zero b)
      · have fA : Fm 1 0 A := by rwa [_root_.zero_add] at w
        let c : 𝔐.N := Im (un A) (Im (un X) (un (Es F)))
        have oc : ¬ Oc (fX c) c := fun h => lt_irrefl _ (oc_lt (b := true) h)
        change Hv (Im (un X) (un (Es F)))
        refine cmp_el (a := c) (hf_un fA).1 (sh_un fA sA).1 (fun h => oc (by simp only [c, oc_Or]; exact .inl h)) (fun h => oc (by rw [show c = Im (un A) _ from rfl, oc_Or]; exact .inr h)) ?_
        change HG [un X, Ea c (un A)] (un (Es F))
        have r := (rpl_all fA sA c fF).1
        rw [← x] at r
        exact ((var c).up r.fo.1).mp r
    · exact K.th o ((nd _).mpr (.inr ⟨m, x⟩)) (by simp)
  · -- ∀X F(X)
    have H' := H; rw [g] at H'
    obtain ⟨fA, he, oF, oX⟩ := der_as.mp H'
    have fF : Fm 0 1 F := by have := w_As.mp fA; rwa [_root_.zero_add] at this
    have nd X : Mem X (need d) ↔ X = As F ∨ Mem X (need e) ∧ X ≠ ins true (fX a) 0 F := by rw [g]; exact need_as
    have aD : ¬ Oc (fX a) (Im D Fa) := by
      have := oD (fX a) fun X m => by
        rcases (nd X).mp m with rfl | ⟨m, x⟩
        · rwa [oc_As]
        · exact oX X m x
      simp only [oc_Or, oc_Ne, oc_cst]; tauto
    have fI : Hf 0 0 (ins true (fX a) 0 (un F)) := hf_insX a (by rw [_root_.zero_add]; exact (hf_un fF).1)
    have h1 : Hv (Im (Im D Fa) (ins true (fX a) 0 (un F))) := pr (l4 g) he (hf_im.mpr ⟨hN, fI⟩) fun X m => by
      change HG [Im D Fa, un X] (ins true (fX a) 0 (un F))
      have o : OK [Im D Fa, un X] := (ok_nil.cons (uf he m)).cons hN
      by_cases x : X = ins true (fX a) 0 F
      · rw [← (un_insX fF 0).1, ← x]; exact HG.at o (by simp)
      · have n : HG [Im D Fa, un X] (Im D Fa) := HG.at o (by simp)
        exact HG.exf (n.mp (K.th o ((nd _).mpr (.inr ⟨m, x⟩)) (by simp))) fI
    have h2 : HG [Im D Fa] (As (un F)) := h1.genX (hf_un fF).1 aD (oc_un fF oF).1
    have n : HG [Im D Fa] (Im D Fa) := HG.at (ok_nil.cons hN) (by simp)
    exact HG.byc (Γ := []) (n.mp (K.hit ((nd _).mpr (.inl rfl)) (by rwa [un_As])))

/-- **A derivation of the empty sequent in S gives a derivation of ⊥ in the usual system with set variables.** -/
theorem s_u2 (h : ∃ d : 𝔐.N, Der d ∧ need d = 0) : ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := by
  obtain ⟨d, h, e⟩ := h
  have := der_hv h
  rwa [e, ds_z] at this
/-- **The two systems are inconsistent together**, in every model of RCA₀. -/
theorem s_u2_iff : (∃ d : 𝔐.N, Der d ∧ need d = 0) ↔ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := ⟨s_u2, fun ⟨_, h, e⟩ => hder_bot h e⟩
end LogicUnity.CrossRepo.WeakBase.Gts.Hil
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.s_u2_iff
