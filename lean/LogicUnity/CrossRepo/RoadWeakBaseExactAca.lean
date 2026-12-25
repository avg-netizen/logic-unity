import LogicUnity.CrossRepo.RoadWeakBaseExactSen

/-!
# WEAK BASE, the exact strength, part 7: the system S₀, S with induction only for formulas without quantifiers over sets

* **`Der₀ d`**: d is a derivation of S in which each node of the induction rule has a formula A with `sh A = 0`, so without quantifiers over sets. This is S for ACA₀. `der_ax₀` … `der_as₀`: the clauses; `Der₀.der`: each is a derivation of S.
* **`Dv₀ Γ`**: some derivation of S₀ has all formulas of its end sequent in Γ. `dv_emb₀`: S₀ derives what PAT derives.
* `transport`: a command. For a theorem or definition on `Der` or `Dv` it writes the same one on `Der₀` or `Dv₀`: the term is copied with these constants replaced, and so are all lemmas on the way. **Each copy is checked by the kernel** like any other declaration; the name gets
  a ₀. Where the full induction rule is used, the copy does not type, and the lemma is proved by hand (`Dv₀.ind`, `cxi₀`, `dv_ax₀`).
* **`dv_of_prv₀`: what ACA₀ derives, S₀ derives on codes**, in every model of RCA₀.
-/

open Lean Meta Elab Command in
/-- `transport c`: c with `Der`, `Dv` replaced by `Der₀`, `Dv₀`, and all that c needs. -/
elab "transport " cs:ident+ : command => do
  let base : Name := `LogicUnity
  let bump (n : Name) : Name :=
    if `LogicUnity.CrossRepo.WeakBase.Gts.Dv |>.isPrefixOf n then n.replacePrefix `LogicUnity.CrossRepo.WeakBase.Gts.Dv `LogicUnity.CrossRepo.WeakBase.Gts.Dv₀
    else match n with | .str p s => .str p (s ++ "₀") | n => .str n "a₀"
  let used (ci : ConstantInfo) : Array Name := (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).filter base.isPrefixOf
  let memo ← IO.mkRef ({} : NameMap Bool)
  let rec needs (n : Name) (fuel : Nat) : CommandElabM Bool := do
    if let some b := (← memo.get).find? n then return b
    let env ← getEnv
    if env.contains (bump n) then memo.modify (·.insert n true); return true
    memo.modify (·.insert n false)
    match fuel, env.find? n with
    | fuel + 1, some ci =>
      let mut r := false
      for m in used ci do if ← needs m fuel then r := true
      memo.modify (·.insert n r); return r
    | _, _ => return false
  let rec go (n : Name) (fuel : Nat) : CommandElabM Unit := do
    if (← getEnv).contains (bump n) then return
    let some ci := (← getEnv).find? n | throwError "no {n}"
    match fuel with
    | 0 => throwError "too deep"
    | fuel + 1 =>
      let mut s : NameMap Name := {}
      for m in used ci do if ← needs m 10000 then go m fuel; s := s.insert m (bump m)
      let f (e : Expr) : Expr := e.replace fun | .const m ls => (s.find? m).map (.const · ls) | _ => none
      let d ← match ci with
        | .thmInfo t => pure (Declaration.thmDecl { t with name := bump n, type := f t.type, value := f t.value, all := [bump n] })
        | .defnInfo t => pure (Declaration.defnDecl { t with name := bump n, type := f t.type, value := f t.value, all := [bump n] })
        | _ => throwError "{n} is neither a theorem nor a definition"
      try liftCoreM (addDecl d) catch e => throwError "{n}: {e.toMessageData}"
  for c in cs do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo c)
    go n 10000

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### The derivations -/

theorem der₀_ex : ∃ R : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ ∀ x, R x ↔ DerT R x ∧ (hd x = L 5 → sh (q1 x) = 0) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ _ x s => DerT (fun y => ent s (pair 0 (pair 0 y)) = 1) x ∧ (hd x = L 5 → sh (q1 x) = 0))
    (by unfold DerT Ix; ddd [sig_tm.ap2, (sig_w _).ap3, (sig_sw _).ap3, sig_fresh.ap3, Gtz.fn_rem.app2, fn_need.app1, (fn_ins _).app3, fn_ng.app1, fn_sh.app1])
  refine ⟨fun x => R 0 0 x, hR.ap3 (.const 0) (.const 0) (.var 0), fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 0 x
  beta_reduce; rw [h]; refine and_congr_left fun _ => ?_
  by_cases x0 : x = 0
  · subst x0; exact iff_of_false derT_zero derT_zero
  unfold DerT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]
/-- **d is a derivation of S₀**: of S, and each formula of an induction in it is without quantifiers over sets. -/
def Der₀ (d : 𝔐.N) : Prop := der₀_ex.choose d
theorem sig_der₀ : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Der₀ (v 0) := der₀_ex.choose_spec.1
theorem der₀_iff {d : 𝔐.N} : Der₀ d ↔ DerT Der₀ d ∧ (hd d = L 5 → sh (q1 d) = 0) := der₀_ex.choose_spec.2 d

section
variable {i j s t u v a A B C F T X d e : 𝔐.N}
theorem der_ax₀ : Der₀ (dAx j s t u v) ↔ Ix j ∧ Tm 0 s ∧ Tm 0 t ∧ Tm 0 u ∧ Tm 0 v := by rw [der₀_iff]; simp [DerT]
theorem der_or₀ : Der₀ (dOr i A B d) ↔ (i = 0 ∨ i = 1) ∧ Fm 0 0 (Or' A B) ∧ Der₀ d := by rw [der₀_iff]; simp [DerT, -w_Or]
theorem der_and₀ : Der₀ (dAnd A B d e) ↔ Fm 0 0 (An A B) ∧ Der₀ d ∧ Der₀ e := by rw [der₀_iff]; simp [DerT, -w_An]
theorem der_ex₀ : Der₀ (dEx A t d) ↔ Fm 0 0 (Ex' A) ∧ Tm 0 t ∧ Der₀ d := by rw [der₀_iff]; simp [DerT, -w_Ex]
theorem der_all₀ : Der₀ (dAl A a d) ↔ Fm 0 0 (Al A) ∧ Der₀ d ∧ ¬ Oc (fv a) A ∧ ∀ X, Mem X (need d) → X ≠ ins false (fv a) 0 A → ¬ Oc (fv a) X := by
  rw [der₀_iff]; simp [DerT, -w_Al, fresh_iff, -ne_eq]
/-- **Induction, only for a formula without quantifiers over sets.** -/
theorem der_ind₀ : Der₀ (dInd A a t d e) ↔ (Fm 1 0 A ∧ Tm 0 t ∧ Der₀ d ∧ Der₀ e ∧ ¬ Oc (fv a) A ∧ ∀ X, Mem X (need e) → X ≠ ng (ins false (fv a) 0 A) → X ≠ ins false (Sc (fv a)) 0 A → ¬ Oc (fv a) X) ∧ sh A = 0 := by
  rw [der₀_iff]; simp only [DerT, fresh_iff, mem_rem, and_imp, dn_inj, hd_dn, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn]; norm_num
  intro _ _ _ _ _ _; exact forall_congr' fun X => ⟨fun h a b c => h a c b, fun h a b c => h a c b⟩
theorem der_cut₀ : Der₀ (dCut C d e) ↔ Fm 0 0 C ∧ Der₀ d ∧ Der₀ e := by rw [der₀_iff]; simp [DerT]
theorem der_xs₀ : Der₀ (dXs s t X) ↔ Tm 0 s ∧ Tm 0 t ∧ St 0 0 X := by rw [der₀_iff]; simp [DerT]
theorem der_me₀ : Der₀ (dMe A t d) ↔ Fm 0 0 (El t (Cm A)) ∧ Der₀ d := by rw [der₀_iff]; simp [DerT, -w_El]
theorem der_nm₀ : Der₀ (dNm A t d) ↔ Fm 0 0 (Nl t (Cm A)) ∧ Der₀ d := by rw [der₀_iff]; simp [DerT, -w_Nl]
theorem der_es₀ : Der₀ (dEs F T d) ↔ Fm 0 0 (Es F) ∧ St 0 0 T ∧ Der₀ d := by rw [der₀_iff]; simp [DerT, -w_Es]
theorem der_as₀ : Der₀ (dAs F a d) ↔ Fm 0 0 (As F) ∧ Der₀ d ∧ ¬ Oc (fX a) F ∧ ∀ X, Mem X (need d) → X ≠ ins true (fX a) 0 F → ¬ Oc (fX a) X := by
  rw [der₀_iff]; simp [DerT, -w_As, fresh_iff, -ne_eq]
/-- The step of `Der` is monotone. -/
theorem derT_mono {D D' : 𝔐.N → Prop} {x : 𝔐.N} (h4 : D (q4 x) → D' (q4 x)) (h5 : D (q5 x) → D' (q5 x)) (h : DerT D x) : DerT D' x :=
  h.imp id <| Or.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h4 h.2.2.2⟩) <| Or.imp (fun h => ⟨h.1, h.2.1, h4 h.2.2.1, h5 h.2.2.2⟩) <| Or.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h4 h.2.2.2⟩) <| Or.imp (fun h => ⟨h.1, h.2.1, h4 h.2.2.1, h.2.2.2⟩) <|
    Or.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h4 h.2.2.2.1, h5 h.2.2.2.2.1, h.2.2.2.2.2⟩) <| Or.imp (fun h => ⟨h.1, h.2.1, h4 h.2.2.1, h5 h.2.2.2⟩) <| Or.imp id <| Or.imp (fun h => ⟨h.1, h.2.1, h4 h.2.2⟩) <| Or.imp (fun h => ⟨h.1, h.2.1, h4 h.2.2⟩) <|
      Or.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h4 h.2.2.2⟩) fun h => ⟨h.1, h.2.1, h4 h.2.2.1, h.2.2.2⟩
/-- **A derivation of S₀ is a derivation of S.** -/
theorem Der₀.der {d : 𝔐.N} : Der₀ d → Der d := by
  refine strong1 (R := fun d => Der₀ d → Der d) (by rdd [sig_der₀.ap1, sig_der.ap1]) (fun d ih h => ?_) d
  by_cases d0 : d = 0
  · subst d0; exact (derT_zero (der₀_iff.mp h).1).elim
  exact der_iff.mpr (derT_mono (ih _ (q4_lt d0)) (ih _ (q5_lt d0)) (der₀_iff.mp h).1)
end

/-- **S₀ derives Γ**: some derivation has all formulas of its end sequent in Γ. -/
def Dv₀ (Γ : Set 𝔐.N) : Prop := ∃ d, Der₀ d ∧ ∀ X, Mem X (need d) → X ∈ Γ
theorem Dv₀.dv {Γ : Set 𝔐.N} : Dv₀ Γ → Dv Γ := fun ⟨d, h, m⟩ => ⟨d, h.der, m⟩

/-- Induction in S₀. -/
theorem Dv₀.ind {Γ : Set 𝔐.N} {A t a : 𝔐.N} (h : Dv₀ (insert (ins false (cst 0) 0 A) Γ)) (k : Dv₀ (insert (ng (ins false (fv a) 0 A)) (insert (ins false (Sc (fv a)) 0 A) Γ))) (f : Fm 1 0 A) (s0 : sh A = 0) (ht : Tm 0 t) (oA : ¬ Oc (fv a) A)
    (o : ∀ X ∈ Γ, ¬ Oc (fv a) X) : Dv₀ (insert (ins false t 0 A) Γ) := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨e, k, n⟩ := k
  refine ⟨dInd A a t d e, der_ind₀.mpr ⟨⟨f, ht, h, k, oA, fun X x q q' => o X (((n X x).resolve_left q).resolve_left q')⟩, s0⟩, fun X x => ?_⟩
  rcases need_ind.mp x with e | ⟨x, q⟩ | ⟨x, q, q'⟩
  exacts [.inl e, .inr ((m X x).resolve_left q), .inr (((n X x).resolve_left q).resolve_left q')]

/-- A formula of PAT has no quantifier over sets. -/
theorem sh_emb {A K : 𝔐.N} (h : Gtz.Fm K A) : sh A = 0 := by
  refine Gtz.Hil.fm_ind (R := fun A _ _ => sh A = 0) (by gdd [fn_sh.app1]) ?_ ?_ ?_ ?_ ?_ ?_ h 0
  · intro s t K k _ _; exact sh_Eq _ _
  · intro s t K k _ _; exact sh_Ne _ _
  · intro A B K k _ _ h h'; rw [sh_An, up_eq]; simp [h, h']
  · intro A B K k _ _ h h'; rw [sh_Or, up_eq]; simp [h, h']
  · intro F K k _ h; rw [sh_Al, up_eq]; exact h
  · intro F K k _ h; rw [sh_Ex, up_eq]; exact h
/-- **A derivation of PAT is a derivation of S₀.** -/
theorem der_emb₀ {d : 𝔐.N} : Gtz.Der d → Der₀ d := by
  refine strong1 (R := fun d => Gtz.Der d → Der₀ d) (by rdd [Gtz.sig_der.ap1, sig_der₀.ap1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact Gtz.derT_zero (Gtz.der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  have k := (der_emb h).1
  rcases Gtz.der_iff.mp h with ⟨g, w⟩ | ⟨g, w⟩ | ⟨g, w⟩ | ⟨g, w⟩ | ⟨g, w⟩ | ⟨g, w⟩ | ⟨g, w⟩ <;> rw [g] at k ⊢
  · exact der_ax₀.mpr (der_ax.mp k)
  · have k := der_or.mp k; exact der_or₀.mpr ⟨k.1, k.2.1, i4 w.2.2⟩
  · have k := der_and.mp k; exact der_and₀.mpr ⟨k.1, i4 w.2.1, i5 w.2.2⟩
  · have k := der_ex.mp k; exact der_ex₀.mpr ⟨k.1, k.2.1, i4 w.2.2⟩
  · have k := der_all.mp k; exact der_all₀.mpr ⟨k.1, i4 w.2.1, k.2.2⟩
  · have k := der_ind.mp k; exact der_ind₀.mpr ⟨⟨k.1, k.2.1, i4 w.2.2.1, i5 w.2.2.2.1, k.2.2.2.2⟩, sh_emb w.1⟩
  · have k := der_cut.mp k; exact der_cut₀.mpr ⟨k.1, i4 w.2.1, i5 w.2.2⟩
/-- **S₀ derives what PAT derives.** -/
theorem dv_emb₀ {Γ : Set 𝔐.N} (h : Gtz.Std.Dv Γ) : Dv₀ Γ := by
  obtain ⟨d, h, m⟩ := h
  exact ⟨d, der_emb₀ h, fun X x => m X ((der_emb h).2.1 ▸ x)⟩

transport idn_fm Dv.impE Dv.idn
end LogicUnity.CrossRepo.WeakBase.Gts

/-! ### The axioms of ACA₀ -/

namespace LogicUnity.CrossRepo.WeakBase.Gts.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (Cd cd_fv cd_zero)
open LogicUnity.CrossRepo.WeakBase.Unprov (cT gc cd_cons SOx)
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [local simp] tt_tm
local macro "stt" : tactic => `(tactic| (intro X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]; tauto))
local notation "I1" => (Sc (cst 0) : Model.N 𝔐)

transport Dv.idm Dv.one leib dv_cl dv_of_drv cxc Dv.inst

section
variable {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N}
/-- The axiom of induction in S₀, on codes, for a formula without quantifiers over sets. The proof is that of `cxi`. -/
theorem cxi₀ (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm (n+1) k) (ar : Arith φ) : Dv₀ {gC C c (φ.at .zero ⋏ (φ ⟹ φ.next).all ⟹ φ.all)} := by
  have c1 : Cd I1 := cd_zero.succ
  have F := (fo_gd hc H (φ.at .zero ⋏ (φ ⟹ φ.next).all ⟹ φ.all)).f
  have G := (fo_gd hc H (φ ⟹ φ.next).all).g
  have K := (fo_gd hc H φ.all).f
  rw [gC_imp, gC_and, ng_An, gC_at] at F ⊢
  change Fm 0 0 (Or' (Or' (ng (gC C (Fin.cons (cst 0) c) φ)) _) _) at F
  change Dv₀ {Or' (Or' (ng (gC C (Fin.cons (cst 0) c) φ)) _) _}
  refine (Dv₀.or (Γ := ∅) (Dv₀.or ?_ (w_Or.mp F).1) F).mono (by stt)
  rw [gC_all, ng_Al] at G ⊢
  rw [gC_all] at K ⊢
  have b : Bd ({ng (gC C (Fin.cons (cst 0) c) φ), Ex' (ng (gn C c (φ ⟹ φ.next)))} : Set 𝔐.N) := by
    have := (bd_empty (𝔐 := 𝔐)).ins (Ex' (ng (gn C c (φ ⟹ φ.next)))) |>.ins (ng (gC C (Fin.cons (cst 0) c) φ))
    simpa using this
  obtain ⟨a, na⟩ := (b.ins (gn C c φ)).new
  have o1 := (na _ (.inl rfl)).1
  have o2 := fun X m => (na X (.inr m)).1
  refine (Dv₀.all (a := a) ?_ K o1 o2).mono (by stt)
  refine Dv₀.ind (a := a) (t := fv a) ?_ ?_ (fm_gn hc H φ) (sh_cG φ ar).1 tm_fv o1 o2
  · rw [(ins_gn hc H φ _).1]; exact Dv₀.idm (fo_gd (cd_cons hc cd_zero) H φ) (by simp) (by simp)
  · rw [(ins_gn hc H φ _).1, (ins_gn hc H φ _).1]
    have ha := cd_cons hc (cd_fv a)
    have hS := cd_cons hc (cd_fv a).succ
    have c1a : Cd (Ad (fv a) I1) := ⟨fun j => tm_Ad.mpr ⟨tm_fv, c1.tm j⟩, fun s k => by rw [Std.ins_Ad, Std.ins_fv, c1.ins]⟩
    have hA := cd_cons hc c1a
    refine (Dv₀.exi (t := fv a) (A := ng (gn C c (φ ⟹ φ.next))) (Γ := {ng (gC C (Fin.cons (fv a) c) φ), gC C (Fin.cons (Sc (fv a)) c) φ}) ?_ G tm_fv).mono (by stt)
    rw [(ins_gn hc H _ _).2]
    have g := (fo_gd ha H (φ ⟹ φ.next)).g
    rw [gC_imp, ng_Or, nn_gC, gC_next] at g ⊢
    refine Dv₀.and (Dv₀.idm (fo_gd ha H φ) (by simp) (by simp)) ?_ g
    refine (leib₀ (Γ := {ng (gC C (Fin.cons (fv a) c) φ)}) φ H hA hS ?_ fun i => Fin.cases (Dv₀.one tm_fv) (fun i => Dv₀.refl (hc i).tm0 (.inl rfl)) i).mono (by stt)
    have := (bd_empty (𝔐 := 𝔐)).ins (ng (gC C (Fin.cons (fv a) c) φ)); simpa using this
end
/-- **Each axiom of ACA₀ has a derivation in S₀ on codes.** -/
theorem dv_ax₀ {χ : Sentence} (h : χ ∈ ACA) : Dv₀ {(sC χ : 𝔐.N)} := by
  rcases h with ((h | ⟨m, k, θ, hθ, rfl⟩) | ⟨m, k, θ, ψ, hθ, -, rfl⟩) | ⟨m, k, φ, a, rfl⟩
  · have := dv_emb₀ (Unprov.dv_ax (.inl h) (nil : Fin 0 → 𝔐.N))
    rwa [← gC_ar (C := nil) (fun i => i.elim0) χ (basic_ar h)] at this
  · exact dv_cl₀ _ fun C c H hc => cxi₀ hc H θ.ex (.not (.all (.not hθ.arith)))
  · refine dv_cl₀ _ fun C c H hc => ?_
    have F := fm_gC hc H (Fml.all (θ.ex ⟺ ψ.all) ⟹ Fml.exS (.all (v0 ε X0 ⟺ θ.ex.upS)))
    rw [gC_imp] at F ⊢
    exact (Dv₀.orr (Γ := ∅) ((cxc₀ hc H θ.ex (.not (.all (.not hθ.arith)))).mono (by stt)) F).mono (by stt)
  · exact dv_cl₀ _ fun C c H hc => cxc₀ hc H φ a
/-- **What ACA₀ derives, S₀ derives on codes**, in every model of RCA₀. -/
theorem dv_of_prv₀ {φ : Sentence} (p : Prv ACA φ) : Dv₀ {(sC φ : 𝔐.N)} := by
  obtain ⟨l, m, d⟩ := p
  have key : ∀ (l : List Sentence) (Γ : Set 𝔐.N), (∀ ψ ∈ l, ψ ∈ ACA) → Dv₀ (Γ ∪ Ng nil nil l) → Dv₀ Γ := by
    intro l
    induction l with
    | nil => intro Γ _ h; exact h.mono (by rintro X (h | ⟨_, h, _⟩); exacts [h, by simp at h])
    | cons ψ l ih =>
      intro Γ m h
      refine Dv₀.cut (C := gC nil nil ψ) ((dv_ax₀ (m ψ (by simp))).mono (by rintro X rfl; exact .inl rfl)) ?_ (fm_gC (fun i => i.elim0) (fun i => i.elim0) ψ)
      refine ih _ (fun ψ h => m ψ (by simp [h])) (h.mono ?_)
      rw [ng_cons]; rintro X (h | rfl | h); exacts [.inl (.inr h), .inl (.inl rfl), .inr h]
  exact key l _ m ((dv_of_drv₀ d (fun i => i.elim0) fun i => i.elim0).mono (by rintro X (rfl | h); exacts [.inl rfl, .inr h]))
end LogicUnity.CrossRepo.WeakBase.Gts.Unp
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.dv_of_prv₀
