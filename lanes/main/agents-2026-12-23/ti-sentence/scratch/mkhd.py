import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsHilDrv.lean').read()
def R(a,b,n):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
i=s.index("universe u"); s=s[i:]
R("namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil\nopen LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0","namespace LogicUnity.CrossRepo.WeakBase.Ram.Hil\nopen LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Ram RCA0\nopen LogicUnity.CrossRepo.WeakBase.Gts (rel_ex2 sig_ap4)",1)
R("end LogicUnity.CrossRepo.WeakBase.Gts.Hil","end LogicUnity.CrossRepo.WeakBase.Ram.Hil",1)
R("variable {𝔐 : Model.{u}} [RCA0 𝔐]\n","variable {𝔐 : Model.{u}} [RCA0 𝔐] {V : 𝔐.N}\n",1)
s=re.sub(r'\bDv\b(?=\.)','DV',s); s=re.sub(r'\bDv\b','DV V',s)
# the new axioms
R("  idn : DV V {A, ng A}\n","  idn : ∀ {W : 𝔐.N}, DV W {A, ng A}\n",1)
R("open Classical in\n/-- **The axiom number i**, with the data a, b, c. -/","""/-- **The axiom of transfinite induction for A(x) up to N**: ∀x(∀y(y ≺ x → A(y)) → A(x)) → ∀x(x ≺ N → A(x)). A has the open place 0; under ∀y this is the place of y. -/
abbrev prg (A : 𝔐.N) : 𝔐.N := Al (Im (Al (Im (Lt' (bv 0) (bv 1)) A)) A)
abbrev tix (A N : 𝔐.N) : 𝔐.N := Im (prg A) (Al (Im (Lt' (bv 0) (cst N)) A))
/-- **A clause for ≺ as a usual formula**: L₁ → (L₂ → … ), where an inequation s ≠ t stands as the premise s = t, an equation s = t as the premise ¬ s = t, and an equation at the end as itself. -/
def hf1 : List Tt.Li → 𝔐.N
  | [] => Fa
  | [(true, s, t)] => Eq' (tc s) (tc t)
  | (true, s, t) :: l :: c => Im (Nt (Eq' (tc s) (tc t))) (hf1 (l :: c))
  | (false, s, t) :: c => Im (Eq' (tc s) (tc t)) (hf1 c)
/-- The list of these formulas. -/
def hcl : 𝔐.N := cla.foldr (fun c x => cons (hf1 c) x) 0
theorem mem_hcl {A : 𝔐.N} : Mem A hcl ↔ ∃ c ∈ cla, A = hf1 c := by
  unfold hcl
  induction cla with
  | nil => simp
  | cons l c h => rw [List.foldr_cons, mem_cons, h]; simp
theorem hf_hf1 (c : List Tt.Li) : Hf 0 0 (hf1 c : 𝔐.N) := by
  induction c with
  | nil => simp [hf1]
  | cons l c h =>
    obtain ⟨b, s, t⟩ := l
    cases b
    · simp [hf1, tm_tc, h]
    · cases c with
      | nil => simp [hf1, tm_tc]
      | cons l c => simp [hf1, tm_tc, h]
open Classical in
/-- **The axiom number i**, with the data a, b, c. -/""",1)
R("  else cax a\n","  else if i = L 15 then cax a\n  else if i = L 16 then a\n  else if i = L 17 then Eq' (cst (a + 1)) (Sc (cst a))\n  else tix a b\n",1)
R("A(x) **without quantifiers over sets** in comprehension. -/","A(x) **without quantifiers over sets** in comprehension; a clause for ≺; any number a in \"the constant a + 1 is S of the constant a\"; **any A(x) and any notation N in transfinite induction**. -/",1)
R("(i = L 15 ∧ Hf 1 0 a ∧ sh a = 0)\n","(i = L 15 ∧ Hf 1 0 a ∧ sh a = 0) ∨\n  (i = L 16 ∧ Mem a hcl) ∨ i = L 17 ∨ (i = L 18 ∧ Hf 1 0 a ∧ Vn b)\n",1)
R("ddd [sig_tm.ap2, sig_vb.ap2,","ddd [sig_mem.ap2, sig_vn.ap1, sig_tm.ap2, sig_vb.ap2,",1)
R("(Al (Eqv (El (bv 0) (bX 0)) A)))) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩\nend","""(Al (Eqv (El (bv 0) (bX 0)) A)))) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- **The clauses for ≺.** -/
theorem hder_cla : (HDer (hAx (L 16) A b c) ↔ ∃ c ∈ cla, A = hf1 c) ∧ fml (hAx (L 16) A b c) = A := ⟨by rw [hder_ax, ← mem_hcl]; simp [axc], by simp [axf]⟩
/-- The constant n + 1 is S of the constant n, for all n. -/
theorem hder_cst (n : 𝔐.N) : HDer (hAx (L 17) n b c) ∧ fml (hAx (L 17) n b c) = Eq' (cst (n + 1)) (Sc (cst n)) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- **Transfinite induction for every formula A(x) up to every notation N**: ∀x(∀y(y ≺ x → A(y)) → A(x)) → ∀x(x ≺ N → A(x)). -/
theorem hder_ti {N : 𝔐.N} : (HDer (hAx (L 18) A N c) ↔ Hf 1 0 A ∧ Vn N) ∧ fml (hAx (L 18) A N c) = Im (Al (Im (Al (Im (Lt' (bv 0) (bv 1)) A)) A)) (Al (Im (Lt' (bv 0) (cst N)) A)) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
end""",1)
R("| ⟨rfl, ha, hb, hc⟩ | ⟨rfl, ha, -⟩\n","| ⟨rfl, ha, hb, hc⟩ | ⟨rfl, ha, -⟩ | ⟨rfl, ha⟩ | rfl | ⟨rfl, ha, -⟩\n",1)
R("      simp [axf, hb, o]\n","""      simp [axf, hb, o]
    · obtain ⟨c, -, rfl⟩ := mem_hcl.mp ha; simpa [axf] using hf_hf1 c
    · simp [axf]
    · have hb : Hf (1 + 1) 0 a := hf_up ha
      have o2 : (1 : 𝔐.N) < 1 + 1 := lt_succ_self 1
      simp [axf, ha, hb, o, o2, o.trans o2]
""",1)
R("/-- **What is derived is a formula** of","""/-- One more open place for a number may be allowed. -/
theorem hf_up {K J A : 𝔐.N} (h : Hf K J A) : Hf (K + 1) J A := by
  have m {K t : 𝔐.N} (h : Tm K t) : Tm (K + 1) t := tm_mono h (lt_succ_self K).le
  exact hf_ind3 (R := fun A K J => Hf (K + 1) J A) (by gdd [sig_hf.ap3]) (fun _ _ => hf_fa) (fun _ _ _ _ a b => hf_eq.mpr ⟨m a, m b⟩) (fun t Y _ _ a b => hf_el.mpr ⟨m a, b⟩) (fun _ _ _ _ _ _ a b => hf_im.mpr ⟨a, b⟩)
    (fun _ _ _ _ a => hf_al.mpr a) (fun _ _ _ _ a => hf_as.mpr a) A K J h
/-- **What is derived is a formula** of""",1)
R("  · intro _; rw [ins_cst]\n","  · intro _ _; rw [ins_cst]\n",1)
R("rw [ins_Ad, ins_Mu, a, b]; exact ⟨rfl, rfl⟩","rw [ins_Ad, ins_Mu, ins_Ch, a, b]; exact ⟨rfl, rfl, rfl⟩",1)
R("/-- A usual formula A(x) with one open place, translated. -/","""/-! ### The clauses and transfinite induction in S + TI -/

/-- A clause as a formula follows from the clause as a sequent. -/
theorem dv_hf1 (c : List Tt.Li) : ∀ Γ : Set 𝔐.N, DV V (Γ ∪ {X | ∃ l ∈ c, X = lc l}) → DV V (insert (tr (hf1 c)) Γ) := by
  induction c with
  | nil => exact fun Γ h => h.mono (by intro X; simp; tauto)
  | cons l c ih =>
    intro Γ h
    obtain ⟨b, s, t⟩ := l
    have e : Fo (Eq' (tc s) (tc t) : 𝔐.N) := fo_eq (tm_tc s) (tm_tc t)
    have e' : tr (Eq' (tc s) (tc t) : 𝔐.N) = Eq' (tc s) (tc t) := tr_Eq (tm_tc s) (tm_tc t)
    have r : Fo (tr (hf1 c) : 𝔐.N) := fo_fm (fm_tr (hf_hf1 c))
    cases b
    · rw [hf1, tr_Im, e']
      refine ipI ?_ e r
      rw [ng_Eq, Set.insert_comm]
      refine ih _ (h.mono ?_)
      rintro X (m | ⟨l, m, rfl⟩)
      · exact .inl (.inr m)
      · rcases List.mem_cons.mp m with rfl | m
        exacts [.inl (.inl rfl), .inr ⟨l, m, rfl⟩]
    · cases c with
      | nil => rw [hf1, e']; exact h.mono (by intro X; simp [lc, or_comm])
      | cons l c =>
        rw [hf1, tr_Im, tr_Im, e', tr_Fa]
        refine ipI (ipL ?_ (dv_00 (.inl rfl)) e fo_bot) (Fo.ip e fo_bot) r
        rw [Set.insert_comm]
        refine ih _ (h.mono ?_)
        rintro X (m | ⟨l', m, rfl⟩)
        · exact .inl (.inr m)
        · rcases List.mem_cons.mp m with rfl | m
          exacts [.inl (.inl rfl), .inr ⟨l', m, rfl⟩]
theorem dv_cla (hV : ∀ G : 𝔐.N, Mem G (kc cla) → Mem G V) {c : List Tt.Li} (hc : c ∈ cla) : DV V {tr (hf1 c)} := by
  refine (dv_hf1 (Γ := ∅) c (DV.vx (G := cc c) (hV _ (mem_kc.mpr ⟨c, hc, rfl⟩)) fun X m => .inr (mem_cc.mp m))).mono (by simp)
/-- **The axiom of transfinite induction, translated**, from the rule. -/
theorem dv_ti {A N : 𝔐.N} (f : Fm 1 0 A) (hN : Vn N) : DV V {Ip (Al (Ip (Al (Ip (Lt' (bv 0) (bv 1)) A)) A)) (Al (Ip (Lt' (bv 0) (cst N)) A))} := by
  have o : (0 : 𝔐.N) < 1 := by simpa using lt_succ_self (0 : 𝔐.N)
  have o2 : (1 : 𝔐.N) < 1 + 1 := lt_succ_self 1
  have e1 : (0 : 𝔐.N) + 1 = 1 := _root_.zero_add _
  have f2 : Fm (1 + 1) 0 A := fm_up f
  have b0 : Tm 1 (bv 0 : 𝔐.N) := tm_bv.mpr o
  have fL {K s t : 𝔐.N} (hs : Tm K s) (ht : Tm K t) : Fm K 0 (Lt' s t) := w_Eq.mpr ⟨tm_Ch.mpr ⟨hs, ht⟩, tm_Sc.mpr tm_zero⟩
  have iL {K s t : 𝔐.N} (hs : Tm K s) (ht : Tm K t) : Ip (Lt' s t) A = Or' (Nt' s t) A := by unfold Ip; rw [ng_Eq]
  have f1 : Fm (1 + 1) 0 (Ip (Lt' (bv 0) (bv 1)) A) := fm_Ip (fL (tm_bv.mpr (o.trans o2)) (tm_bv.mpr o2)) f2
  have f3 : Fm 1 0 (Ip (Al (Ip (Lt' (bv 0) (bv 1)) A)) A) := fm_Ip (w_Al.mpr f1) f
  have f4 : Fm 1 0 (Ip (Lt' (bv 0) (cst N)) A) := fm_Ip (fL b0 tm_cst) f
  let P : 𝔐.N := Ip (Al (Ip (Lt' (bv 0) (bv 1)) A)) A
  let Q : 𝔐.N := Ip (Lt' (bv 0) (cst N)) A
  refine (ipI (Γ := ∅) ?_ (fo_fm (fm_al f3)) (fo_fm (fm_al f4))).mono (by simp)
  have g := (w_ng _ _ _ (fm_al f3)).1
  rw [ng_Al] at g ⊢
  let b : 𝔐.N := Ex' (ng P) + Q
  let a : 𝔐.N := Ex' (ng P) + fv b + A
  have ob : ¬ Oc (fv b) Q := oc_new false le_add_self
  have oP : ¬ Oc (fv b) (Ex' (ng P)) := oc_new false le_self_add
  refine (DV.all (a := b) (A := Q) (Γ := {Ex' (ng P)}) ?_ (fm_al f4) ob (by simpa using oP)).mono (by intro X; simp; tauto)
  have hb := tm_fv (𝔐 := 𝔐) (k := 0) (a := b)
  have ha := tm_fv (𝔐 := 𝔐) (k := 0) (a := a)
  have eQ : ins false (fv b) 0 Q = Or' (Nt' (fv b) (cst N)) (ins false (fv b) 0 A) := by
    change ins false (fv b) 0 (Ip _ _) = _; rw [ins_Ip (fL b0 tm_cst), Ip]; simp [ins_bv]
  rw [eQ]
  have fQ := fm_ins0 hb f4
  change Fm 0 0 (ins false (fv b) 0 Q) at fQ
  rw [eQ] at fQ
  refine DV.or ?_ fQ
  refine DV.ti (a := a) ?_ f hb hN (oc_new false le_add_self) (by simp only [Set.mem_singleton_iff, forall_eq]; exact oc_new false (le_self_add.trans le_self_add))
  -- ¬∀y≺a A(y), A(a), ∃x¬(∀y≺x A(y) → A(x))
  have fA := fm_ins0 ha f
  have fPb : Fm 0 0 (Pb A (fv a)) := w_Al.mpr (w_Or.mpr ⟨w_Ne.mpr ⟨tm_Ch.mpr ⟨by rw [e1]; exact b0, tm_fv⟩, tm_Sc.mpr tm_zero⟩, by rwa [e1]⟩)
  refine (DV.exi (t := fv a) (A := ng P) (Γ := {ng (Pb A (fv a)), ins false (fv a) 0 A}) ?_ g ha).mono (by intro X; simp; tauto)
  have eP : ins false (fv a) 0 (ng P) = ng (Ip (Pb A (fv a)) (ins false (fv a) 0 A)) := by
    rw [ins_ng f3]
    rw [ins_Ip (w_Al.mpr f1), ins_Al, ic_n1, e1, ins_Ip (fL (tm_bv.mpr (o.trans o2)) (tm_bv.mpr o2)), (ins_id f).1, Pb]
    simp [ins_bv, Ip, o.ne]
  rw [eP]
  exact ipL ((fo_fm fPb).idn.mono (by intro X; simp; tauto)) ((fo_fm fA).idn.mono (by intro X; simp; tauto)) (fo_fm fPb) (fo_fm fA)

/-- A usual formula A(x) with one open place, translated. -/""",1)
R("theorem ax_dv {i a b c : 𝔐.N} (h : axc i a b c) : DV V {tr (axf i a b c)}","theorem ax_dv {i a b c K : 𝔐.N} (h : axc i a b c) (hK : a < K) : DV (VK K) {tr (axf i a b c)}",1)
R("| ⟨rfl, ha, hb, hc⟩ | ⟨rfl, ha, h0⟩\n","| ⟨rfl, ha, hb, hc⟩ | ⟨rfl, ha, h0⟩ | ⟨rfl, ha⟩ | rfl | ⟨rfl, ha, hN⟩\n",1)
R("  · have := dv_1a (fo_fm","  · have := dv_1a (V := VK K) (fo_fm",1)
R("simpa [axf, e, Iq, Bt] using this\n","""simpa [axf, e, Iq, Bt] using this
  · obtain ⟨c, hc, rfl⟩ := mem_hcl.mp ha
    have := dv_cla (V := VK K) (fun G m => mem_VK.mpr (.inl m)) hc; simpa [axf] using this
  · rw [show axf (L 17) a b c = Eq' (cst (a + 1)) (Sc (cst a)) by simp [axf], tr_Eq (K := 0) tm_cst (tm_Sc.mpr tm_cst)]
    exact DV.vx (mem_VK.mpr (.inr ⟨a, hK, rfl⟩)) fun X m => by simpa [nsq] using m
  · have o : (0 : 𝔐.N) < 1 := by simpa using lt_succ_self (0 : 𝔐.N)
    have o2 : (1 : 𝔐.N) < 1 + 1 := lt_succ_self 1
    have e {K s t : 𝔐.N} (hs : Tm K s) (ht : Tm K t) : tr (Lt' s t) = Lt' s t := tr_Eq (tm_Ch.mpr ⟨hs, ht⟩) (tm_Sc.mpr tm_zero)
    have := dv_ti (V := VK K) (fm_tr ha) hN
    simpa [axf, e (K := 1 + 1) (tm_bv.mpr (o.trans o2)) (tm_bv.mpr o2), e (K := 1) (tm_bv.mpr o) (tm_cst (a := b))] using this
""",1)
i=s.index("theorem ax_dv"); j=s.index("theorem dv_iff1")
s=s[:i]+re.sub(r"have := (dv_\w+) (?!\(V)",r"have := \1 (V := VK K) ",s[i:j])+s[j:]
R("theorem dv_iff1 ","theorem q2_lt' {x : 𝔐.N} (h : x ≠ 0) : q2 x < x := (hd_le _).trans_lt ((tl_le _).trans_lt (tl_lt h))\ntheorem dv_iff1 ",1)
# d ↦ V = VK d
R("∃ e, Der e ∧ ∀ X, X < need e → Mem X (need e) → X = A :=","∃ e, Der V e ∧ ∀ X, X < need e → Mem X (need e) → X = A :=",1)
R("/-- **What the coded usual system derives, S derives**, inside the model. -/\ntheorem hder_dv {d : 𝔐.N} (h : HDer d) : DV V {tr (fml d)} := by\n","/-- **What the coded usual system derives, S + TI derives**, inside the model, from the list `VK d`. -/\ntheorem hder_dv {d : 𝔐.N} (h : HDer d) : DV (VK d) {tr (fml d)} := by\n  let V := VK d\n",1)
R("HDer x → Der e ∧","HDer x → Der V e ∧",1)
R("sig_der.ap1","sig_der.ap2",1)
R("exact ax_dv (hder_ax.mp H)","exact ax_dv (hder_ax.mp H) (((by have := q2_lt' (x := x) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q2 x = a by rw [g]; simp] at this : a < x)).trans_le (le_add_self.trans lk))",1)
R("∃ e, Der e ∧ ∀ X, Mem X (need e) → X = tr (fml d)","∃ e, Der (VK d) e ∧ ∀ X, Mem X (need e) → X = tr (fml d)",1)
R("/-- **If the coded usual system derives ⊥, S has","/-- **If the coded usual system derives ⊥, S + TI has",1)
R("∃ e : 𝔐.N, Der e ∧ need e = 0","∃ e : 𝔐.N, Der (VK d) e ∧ need e = 0",1)
R("/-! ### The axioms in S -/","/-! ### The axioms in S + TI -/",1)
s=s.replace("**Comprehension in S**","**Comprehension in S + TI**").replace("**S derives the translation of each axiom.**","**S + TI derives the translation of each axiom**; the list `VK K` for a K above the data of the axiom.")
head='''import RoadWeakBaseRamCla
import RoadWeakBaseRamHilFm

/-!
# WEAK BASE: second-order arithmetic with arithmetical comprehension and transfinite induction for all formulas below each notation < φ(1,0,0,0), in its usual form, and that its derivations go into S + TI, in every model of RCA₀

The system, a Hilbert calculus for the formulas of `RoadWeakBaseRamHilFm` (number and set variables, no set terms), written with the numbers of Kleene's axioms where he has one; this is the system of `RoadWeakBaseGtsHilDrv` and three more axioms:
* propositional and quantifier axioms and rules for both sorts; the arithmetical axioms for S, +, ·, =; s = t → (s ∈ Y → t ∈ Y);
* induction for every formula; comprehension ¬∀X¬∀x(x ∈ X ↔ A(x)) for every A without quantifiers over sets;
* new, **`hder_cla`**: the 48 clauses `cla` for ≺ (`RoadWeakBaseRamCla`), as implications (`hf1`); **`hder_cst`**: the constant n + 1 is S of the constant n;
* new, **`hder_ti`**: **∀x(∀y(y ≺ x → A(y)) → A(x)) → ∀x(x ≺ N → A(x)) for every formula A(x), also with quantifiers over sets, and every notation N below φ(1,0,0,0)**.

* `HDer d`: d is a derivation; `fml d`: the formula that it derives.
* **`hder_dv`**: S + TI derives the translation of `fml d`, from the list `VK d`. **`hder_bot`**: if d derives ⊥, then S + TI has a derivation of the empty sequent from `VK d`.

Made from `RoadWeakBaseGtsHilDrv` by a script. Nothing here says how strong the system is.
-/

'''
open('RoadWeakBaseRamHilDrv.lean','w').write(head+s)
