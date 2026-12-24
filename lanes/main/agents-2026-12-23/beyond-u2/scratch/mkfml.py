L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsFml.lean').read()
i=s.index("/-! ### Terms -/"); body=s[i:s.index("end LogicUnity.CrossRepo.WeakBase.Gts")].replace("Gtz.mk","mk")
def R(a,b,n=1):
    global body
    assert body.count(a)==n,(a,body.count(a)); body=body.replace(a,b)
R("(t = Mu (p1 t) (p2 t) ∧ t = mk (L 5) (p1 t) (p2 t)))","(t = Mu (p1 t) (p2 t) ∧ t = mk (L 5) (p1 t) (p2 t)) ∨ (t = Ch (p1 t) (p2 t) ∧ t = mk (L 19) (p1 t) (p2 t)))",3)
a=body.index("theorem ct_M (h"); b=body.index("end\n/-- Induction on evaluated")
m=body[a:b]
body=body[:b]+m.replace("ct_M","ct_C").replace("L 5","L 19").replace(".inr ⟨by simp, by rw [p1_nd, p2_nd, e",".inr (.inr ⟨by simp, by rw [p1_nd, p2_nd, e").replace("ndN_L]⟩, by simpa using h,","ndN_L]⟩), by simpa using h,")+body[b:]
a=body.index("theorem ct_M (h"); b=body.index("theorem ct_C (h")
body=body[:a]+m.replace(".inr ⟨by simp, by rw [p1_nd, p2_nd, e",".inr (.inl ⟨by simp, by rw [p1_nd, p2_nd, e").replace("ndN_L]⟩, by simpa using h,","ndN_L]⟩), by simpa using h,")+body[b:]
R("R (mk (L 4) s t) k ∧ R (mk (L 5) s t) k)","R (mk (L 4) s t) k ∧ R (mk (L 5) s t) k ∧ R (mk (L 19) s t) k)")
R("R (Ad s t) k ∧ R (Mu s t) k)","R (Ad s t) k ∧ R (Mu s t) k ∧ R (Ch s t) k)")
R("⟨⟨-, e⟩ | ⟨-, e⟩, w1, w2⟩","⟨⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩, w1, w2⟩")
R("⟨e | e, w1, w2⟩","⟨e | e | e, w1, w2⟩")
R("(ad _ _ _ w1 w2 (i1 w1) (i2 w2)).2]","(ad _ _ _ w1 w2 (i1 w1) (i2 w2)).2.1, (ad _ _ _ w1 w2 (i1 w1) (i2 w2)).2.2]",2)
R("rw [← forall_and]; intro e; rw [i e, j e, mk_A, mk_M]; simp","simp only [← forall_and]; intro e; rw [i e, j e, mk_A, mk_M, mk_C]; simp")
R("  · intro s t k _ _ i j; rw [rep_mk (by simp), rep_mk (by simp), rep_mk (by simp), rep_mk (by simp), i.1, i.2, j.1, j.2]; simp","  · intro s t k _ _ i j; refine ⟨?_, ?_, ?_⟩ <;> rw [rep_mk (by simp), rep_mk (by simp), i.1, i.2, j.1, j.2] <;> simp")
R("rw [← forall_and]; intro e; rw [rep_mk (by simp), rep_mk (by simp)]; exact ⟨ct_A (i e) (j e), ct_M (i e) (j e)⟩","simp only [← forall_and]; intro e; rw [rep_mk (by simp), rep_mk (by simp), rep_mk (by simp)]; exact ⟨ct_A (i e) (j e), ct_M (i e) (j e), ct_C (i e) (j e)⟩")
R("exact ⟨ct_A h h', ct_M h h'⟩","exact ⟨ct_A h h', ct_M h h', ct_C h h'⟩")
R("rw [ev_A, ev_M]; exact ⟨ct_A i j, ct_M i j⟩","rw [ev_A, ev_M, ev_C]; exact ⟨ct_A i j, ct_M i j, ct_C i j⟩")
R("(l : 6 ≤ j) : ev ρ (nd j A B)","(l : 6 ≤ j) (l' : j ≠ 19 := by omega) : ev ρ (nd j A B)")
R("simp [mk_ndN l]","simp [mk_ndN l l']")
R("theorem ev_M : ev ρ (Mu A B) = mk (L 5) (ev ρ A) (ev ρ B) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp\n","theorem ev_M : ev ρ (Mu A B) = mk (L 5) (ev ρ A) (ev ρ B) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp\ntheorem ev_C : ev ρ (Ch A B) = mk (L 19) (ev ρ A) (ev ρ B) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp\n")
R("(k : ev ρ t = cst v) : ev ρ (Mu s t) = cst (u * v) := by rw [ev_M, h, k, mk_M]\n","""(k : ev ρ t = cst v) : ev ρ (Mu s t) = cst (u * v) := by rw [ev_M, h, k, mk_M]
theorem ev_Ch (h : ev ρ s = cst u) (k : ev ρ t = cst v) : ev ρ (Ch s t) = cst (chi u v) := by rw [ev_C, h, k, mk_C]
/-- **s ≺ t is true under ρ if and only if the values are notations and the first is smaller.** -/
theorem tru_Lt (h : ev ρ s = cst u) (k : ev ρ t = cst v) : Tru (ev ρ (Lt' s t)) ↔ Vn u ∧ Vn v ∧ vLt u v := by
  rw [Lt', ev_Eq, ev_Ch h k, ev_Sc (ev_cst ρ 0), tru_Eq, _root_.zero_add, chi_one]
theorem tru_Nt (h : ev ρ s = cst u) (k : ev ρ t = cst v) : Tru (ev ρ (Nt' s t)) ↔ ¬ (Vn u ∧ Vn v ∧ vLt u v) := by
  rw [Nt', ev_Ne, ev_Ch h k, ev_Sc (ev_cst ρ 0), tru_Ne, _root_.zero_add, ← chi_one]
""")
R("(z : ∀ k, R (cst 0) k) (f","(z : ∀ a k, R (cst a) k) (f")
R("exacts [z _, f _ _","exacts [z _ _, f _ _")
R("?_ ?_ ?_ ?_ ?_\n  · intro k; simp\n  · intro a k; simp\n  · intro a k l; simpa using l","?_ ?_ ?_ ?_ ?_\n  · intro a k; simp\n  · intro a k; simp\n  · intro a k l; simpa using l")
# ev_S etc. are stated before ev_Sc in the source; Lt needs ev_Eq, which stands before
pre='''import LogicUnity.CrossRepo.RoadWeakBaseRamTrm
import LogicUnity.CrossRepo.RoadWeakBaseGtsFml

/-!
# WEAK BASE, the system S + TI: which numbers are formulas, and their values, in every model of RCA₀

`RoadWeakBaseGtsFml` for the language with the function symbol χ of `RoadWeakBaseRamTrm`; the same names, in the namespace `Ram`.
* `Fm k j A`: A is a formula. `Cl k j A`: the same for evaluated formulas. `Vs B`: B is a value for a set variable. `ev ρ x`: x under the assignment ρ.
* `ev_ins`, `ev_upd`, `ev_ng`, `sh_ev`, `cl_ev`, `cl_rep`, `cl_inst`: the laws, as there.
* New: **`tru_Lt`, `tru_Nt`**: the formula s ≺ t (`Lt' s t`), and ¬ s ≺ t, are true under ρ exactly if they should be.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Gts (rel_ex2 sig_ap4)
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

'''
open('RoadWeakBaseRamFml.lean','w').write(pre+body+"end LogicUnity.CrossRepo.WeakBase.Ram\n")
