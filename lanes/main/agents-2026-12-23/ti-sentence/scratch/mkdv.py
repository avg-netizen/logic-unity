import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsDv.lean').read()
def R(a,b,n):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
i=s.index("universe u"); s=s[i:]
R("namespace LogicUnity.CrossRepo.WeakBase.Gts\nopen LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0","namespace LogicUnity.CrossRepo.WeakBase.Ram\nopen LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0",1)
R("open LogicUnity.CrossRepo.WeakBase.Gtz.Hil (mns_of","open LogicUnity.CrossRepo.WeakBase.Gts (rel_ex2 sig_ap4)\nopen LogicUnity.CrossRepo.WeakBase.Gtz.Hil (mns_of",1)
R("end LogicUnity.CrossRepo.WeakBase.Gts","end LogicUnity.CrossRepo.WeakBase.Ram",1)
R("variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]","variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐] {V : 𝔐.N}",1)
s=s.replace("Gts.ng","Ram.ng")
R("/-- **S derives Γ**: some derivation has all formulas of its end sequent in Γ. -/\ndef Dv (Γ : Set 𝔐.N) : Prop := ∃ d, Der d ∧ ∀ X, Mem X (need d) → X ∈ Γ","/-- **S + TI derives Γ, with the list V of further axioms**: some derivation has all formulas of its end sequent in Γ. -/\ndef DV (V : 𝔐.N) (Γ : Set 𝔐.N) : Prop := ∃ d, Der V d ∧ ∀ X, Mem X (need d) → X ∈ Γ",1)
s=re.sub(r'\bDv\b(?=\.|\n)','DV',s); s=re.sub(r'\bDv\b','DV V',s)
R("Der d","Der V d",1+1-1) if s.count("Der d")==1 else None
s=s.replace("∃ d : 𝔐.N, Der d ∧","∃ d : 𝔐.N, Der V d ∧").replace("∃ e, Der e ∧","∃ e, Der V e ∧").replace("    Der e ∧ ∀ X, X < need e","    Der V e ∧ ∀ X, X < need e").replace("sig_der.ap1","sig_der.ap2")
R("theorem empty (h : DV V (∅","""/-- A sequent of V. -/
theorem vx {G : 𝔐.N} (h : Mem G V) (k : ∀ X, Mem X G → X ∈ Γ) : DV V Γ := ⟨dVx G, der_vx.mpr h, fun X m => k X (by rwa [need_vx] at m)⟩
/-- **Transfinite induction along the notations below N**, N a notation: from ¬∀y≺a A(y), A(a) to ¬ t ≺ N, A(t). -/
theorem ti {N : 𝔐.N} (h : DV V (insert (ng (Pb A (fv a))) (insert (ins false (fv a) 0 A) Γ))) (f : Fm 1 0 A) (ht : Tm 0 t) (hN : Vn N) (oA : ¬ Oc (fv a) A) (o : ∀ X ∈ Γ, ¬ Oc (fv a) X) :
    DV V (insert (Nt' t (cst N)) (insert (ins false t 0 A) Γ)) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dTi A a t N d, der_ti.mpr ⟨f, ht, hN, h, oA, fun X x q q' => o X (((m X x).resolve_left q).resolve_left q')⟩, fun X x => ?_⟩
  rcases need_ti.mp x with e | e | ⟨x, q, q'⟩
  exacts [.inl e, .inr (.inl e), .inr (.inr (((m X x).resolve_left q).resolve_left q'))]
theorem empty (h : DV V (∅""",1)
R("∃ d : 𝔐.N, Der V d ∧ need d = 0","∃ d : 𝔐.N, Der V d ∧ need d = 0",1)
R("@[simp] theorem oc_Eq ","@[simp] theorem oc_Ch : Oc a (Ch A B) ↔ Oc a A ∨ Oc a B := oc_nd (by simp)\n@[simp] theorem oc_Eq ",1)
R("@[simp] theorem so_Eq ","@[simp] theorem so_Ch : sbo hG b q k (Ch A B) = Ch (sbo hG b q k A) (sbo hG b q k B) := so_nd _ _ _ _ _ _ (by simp)\n@[simp] theorem so_Eq ",1)
R("theorem tm_mono {t : 𝔐.N} (h : Tm k t) (l : k ≤ j) : Tm j t := Gtz.Hil.tm_mono h l","""theorem tm_mono {t : 𝔐.N} (h : Tm k t) (l : k ≤ j) : Tm j t :=
  tm_ind (R := fun t k => k ≤ j → Tm j t) (by gdd [sig_tm.ap2]) (fun _ _ _ => tm_cst) (fun _ _ _ => tm_fv) (fun a k h l => tm_bv.mpr (h.trans_le l)) (fun _ _ _ a l => tm_Sc.mpr (a l))
    (fun _ _ _ _ _ a b => by rw [← forall_and, ← forall_and]; exact fun l => ⟨tm_Ad.mpr ⟨a l, b l⟩, tm_Mu.mpr ⟨a l, b l⟩, tm_Ch.mpr ⟨a l, b l⟩⟩) t k h l""",1)
# inductions on terms
R("  · intro _; exact so_cst hl\n","  · intro _ _; exact so_cst hl\n",1)
R("  · intro _ _; rw [ins_cst]; exact tm_zero\n","  · intro _ _ _; rw [ins_cst]; exact tm_cst\n",1)
R("rw [← forall_and]; intro e; rw [ins_Ad, ins_Mu]; exact ⟨tm_Ad.mpr ⟨a e, b e⟩, tm_Mu.mpr ⟨a e, b e⟩⟩","rw [← forall_and, ← forall_and]; intro e; rw [ins_Ad, ins_Mu, ins_Ch]; exact ⟨tm_Ad.mpr ⟨a e, b e⟩, tm_Mu.mpr ⟨a e, b e⟩, tm_Ch.mpr ⟨a e, b e⟩⟩",1)
R("  · intro _; rw [opn, so_cst (lc_opn _)]; exact tm_zero\n","  · intro _ _; rw [opn, so_cst (lc_opn _)]; exact tm_cst\n",1)
R("rw [so_Ad, so_Mu]; exact ⟨tm_Ad.mpr ⟨a, b⟩, tm_Mu.mpr ⟨a, b⟩⟩","rw [so_Ad, so_Mu, so_Ch]; exact ⟨tm_Ad.mpr ⟨a, b⟩, tm_Mu.mpr ⟨a, b⟩, tm_Ch.mpr ⟨a, b⟩⟩",1)
R("  · intro _; rw [opn, so_cst (lc_opn _)]\n","  · intro _ _; rw [opn, so_cst (lc_opn _)]\n",1)
R("rw [so_Ad, so_Mu, a, b]; exact ⟨rfl, rfl⟩","rw [so_Ad, so_Mu, so_Ch, a, b]; exact ⟨rfl, rfl, rfl⟩",1)
head='''import LogicUnity.CrossRepo.RoadWeakBaseRamDrv
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilIdn

/-!
# WEAK BASE, the system S + TI: derived rules, and A, ¬A for every formula, inside every model of RCA₀

This is `RoadWeakBaseGtsDv` for S + TI (made from it by a script), with a list V of further axioms.
* **`DV V Γ`**: some derivation from V has all formulas of its end sequent in Γ. The rules in this form as there; new: **`DV.vx`** (a sequent of V), **`DV.ti`** (transfinite induction along the notations below N), `DV.wk`: more axioms.
* **`idn_fm`: S + TI derives A, ¬A for every A with `Fm 0 0 A`**.
-/

'''
R("end DV\n","""/-- **More axioms.** -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Ram.der_wk {W d : 𝔐.N} (h : ∀ G, Mem G V → Mem G W) : Der V d → Der W d := by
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
""",1)
open('RoadWeakBaseRamDv.lean','w').write(head+s)
