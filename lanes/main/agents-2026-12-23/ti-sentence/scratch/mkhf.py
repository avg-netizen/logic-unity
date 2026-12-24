L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsHilFm.lean').read()
def R(a,b,n):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
i=s.index("universe u"); s=s[i:]
R("namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil\nopen LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0","namespace LogicUnity.CrossRepo.WeakBase.Ram.Hil\nopen LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Ram RCA0\nopen LogicUnity.CrossRepo.WeakBase.Gts (rel_ex2 sig_ap4)",1)
R("end LogicUnity.CrossRepo.WeakBase.Gts.Hil","end LogicUnity.CrossRepo.WeakBase.Ram.Hil",1)
R("The translation to S**","The translation to S + TI**",1)
R("  · intro _ _; rw [nxt, so_cst lc_nxt]; exact tm_zero\n","  · intro _ _ _; rw [nxt, so_cst lc_nxt]; exact tm_cst\n",1)
R("rw [← forall_and]; intro l; rw [so_Ad, so_Mu]; exact ⟨tm_Ad.mpr ⟨a l, b l⟩, tm_Mu.mpr ⟨a l, b l⟩⟩","rw [← forall_and, ← forall_and]; intro l; rw [so_Ad, so_Mu, so_Ch]; exact ⟨tm_Ad.mpr ⟨a l, b l⟩, tm_Mu.mpr ⟨a l, b l⟩, tm_Ch.mpr ⟨a l, b l⟩⟩",1)
R("  · intro _; exact tr_lf (by simp)\n","  · intro _ _; exact tr_lf (by simp)\n",1)
R("rw [tr_bin (by simp) (by norm_num), tr_bin (by simp) (by norm_num), a, b]; exact ⟨rfl, rfl⟩\ntheorem tr_vb","rw [tr_bin (by simp) (by norm_num), tr_bin (by simp) (by norm_num), tr_bin (by simp) (by norm_num), a, b]; exact ⟨rfl, rfl, rfl⟩\ntheorem tr_vb",1)
R("  · intro _; rw [ins_cst]; exact tr_lf (by simp)\n","  · intro _ _; rw [ins_cst]; exact tr_lf (by simp)\n",1)
R("rw [ins_Ad, ins_Mu, tr_bin (by simp) (by norm_num), tr_bin (by simp) (by norm_num), a, b]; exact ⟨rfl, rfl⟩","rw [ins_Ad, ins_Mu, ins_Ch, tr_bin (by simp) (by norm_num), tr_bin (by simp) (by norm_num), tr_bin (by simp) (by norm_num), a, b]; exact ⟨rfl, rfl, rfl⟩",1)
head='''import RoadWeakBaseRamDv
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilFm

/-!
# WEAK BASE: the formulas of the usual second-order arithmetic with a function symbol χ for ≺, as codes, in every model of RCA₀

This is `RoadWeakBaseGtsHilFm` for the terms of S + TI (made from it by a script): 0, S, +, ·, χ, variables, and a constant for each number.
* **`Hf k j A`**: A is built from ⊥, s = t and t ∈ Y by →, ∀x and ∀Y; Y is a set variable, there are no set terms. `nxt k A`: A(Sx).
* **`tr`**: the translation to S + TI, ⊥ ↦ 0 ≠ 0, A → B ↦ ¬A ∨ B, the rest unchanged. `fm_tr`, `tr_ins`, `tr_insX`, `oc_tr`, `sh_tr` as there.
-/

'''
open('RoadWeakBaseRamHilFm.lean','w').write(head+s)
