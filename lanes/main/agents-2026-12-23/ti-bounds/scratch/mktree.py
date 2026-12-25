# RoadWeakBaseTibTree.lean from RoadWeakBaseFiniteSetsTree.lean (system S), for S + TI
import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseFiniteSetsTree.lean').read()
def R(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
def cut(a,b):
    global s
    i=s.index(a); j=s.index(b,i); s=s[:i]+s[j:]
# shared arithmetic stays in the file of S
cut("/-- What one step may add. -/","section\nvariable {V D R d")
cut("theorem bd_V (V","/-- The values of the parts of a leaf")
cut("theorem p1_le","/-- **The chain of n cuts")
cut("/-- The bound after a repetition. -/","/-- What holds of the last rule")
cut("/-- What k has to be","/-- **The weight along the sequence")
i=s.index("/-!\n# WEAK"); j=s.index("universe u")
s=s[:i]+'''/-!
# WEAK BASE, the system S + TI: the size of the trees in the reduction, in every model of RCA₀

`RoadWeakBaseFiniteSetsTree` for the system S + TI. `lD T`: the largest code of a derivation at a leaf. `lR T`: the largest number in an assignment at a leaf, or at one of the three nodes for transfinite induction. `wg T`: the weight.
* New weights, for d = `dTi A a t N e`: d + n + 2 at `sT d ρ n` and `sW d ρ n`, d + m + 3 at `sU d ρ n m`. Here n and m are codes of notations.
* **`step_wgT`**: the step at these three nodes. At `sW d ρ n` (Γ, ∀y(y ≺ n → A(y))) the premise is `sU d ρ n m` for the number m that the assignment gives. That m ≺ n bounds nothing; what counts is m ≤ V, with
  V = (R + c₀)^(32^D), the bound for the values, because m is 0 or a value of a term of the derivation.
* **`step_wg`**, **`seq_wg`**: as for S. Along T, ch 0 T, … three times the weight of the tree number i is at most 2^(k^(i+1)), for one k.
-/

'''+s[j:]
R("import LogicUnity.CrossRepo.RoadWeakBaseFiniteSetsCode","import LogicUnity.CrossRepo.RoadWeakBaseTibCode")
R("namespace LogicUnity.CrossRepo.WeakBase.Gts.Fns\nopen LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0",
"namespace LogicUnity.CrossRepo.WeakBase.Ram.Tib\nopen LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0\nopen LogicUnity.CrossRepo.WeakBase.Gts.Fns (bB cz bd fn_bd VV bd_V bd_n V_bd oneR oneB le_VV p1_le qd qd_mono le_qd kk two_step)")
R("end LogicUnity.CrossRepo.WeakBase.Gts.Fns","end LogicUnity.CrossRepo.WeakBase.Ram.Tib")
# the list Λ of further axioms
s=re.sub(r"\bDer (?=[a-z(])","Der Λ ",s)
s=re.sub(r"\bGd (?=(true|false|s)\b)","Gd Λ ",s)
R("variable {V D R d ρ T U C w : 𝔐.N}","variable {Λ V D R d ρ T U C w A a t N f : 𝔐.N}")
s=s.replace("Gtz.p1","p1")
# measures
R("/-- One step of the recursions: at a leaf, at `sR` and `sE`, at a cut, at C, ¬C and at its premise. -/","/-- One step of the recursions: at a leaf, at `sR` and `sE`, at a cut, at C, ¬C and at its premise, at the three nodes for transfinite induction. -/")
R("(j : 𝔐.N → 𝔐.N → 𝔐.N) (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in","(j : 𝔐.N → 𝔐.N → 𝔐.N) (g g' : 𝔐.N → 𝔐.N) (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in")
R("else if hd x = L 5 then j (q1 x) (q2 x) else k","else if hd x = L 5 then j (q1 x) (q2 x) else if hd x = L 6 ∨ hd x = L 7 then g x else if hd x = L 8 then g' x else k")
R("theorem ms_ex {l r i : 𝔐.N → 𝔐.N}","theorem ms_ex {l r i g g' : 𝔐.N → 𝔐.N}")
R("(hj : Fn fun v : Fin 2 → 𝔐.N => j (v 0) (v 1)) :","(hj : Fn fun v : Fin 2 → 𝔐.N => j (v 0) (v 1)) (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (hg' : Fn fun v : Fin 1 → 𝔐.N => g' (v 0)) :")
R("msT l r k i j F x","msT l r k i j g g' F x"); R("msT l r k i j (fun","msT l r k i j g g' (fun")
R("hi.app1, hj.app2]","hi.app1, hj.app2, hg.app1, hg'.app1]")
R("(fun _ _ => 0) F x","(fun _ _ => 0) q4 q4 F x"); R("(Fn.max (.var 1) (.var 2)) (by ddd) (by ddd)","(Fn.max (.var 1) (.var 2)) (by ddd) (by ddd) (GG) (GG)",2)
s=s.replace("(GG) (GG)","(by ddd) (by ddd)",1).replace("(GG) (GG)","(by ddd [Fn.max, fn_mx.app1]) (by ddd [Fn.max, fn_mx.app1])",1)
R("(fun _ m => m) F x","(fun _ m => m) (fun x => max (q1 x) (mx (q5 x))) (fun x => max (max (q1 x) (q2 x)) (mx (q5 x))) F x")
R("(fun C _ => fr C + fr C + 1) F x","(fun C _ => fr C + fr C + 1) (fun x => q4 x + q1 x + (1 + 1)) (fun x => q4 x + q2 x + (1 + 1 + 1)) F x")
R("(by ddd [fn_fr.app1]) (by ddd [fn_fr.app1]) (by ddd [fn_fr.app1])\n","(by ddd [fn_fr.app1]) (by ddd [fn_fr.app1]) (by ddd [fn_fr.app1]) (by ddd) (by ddd)\n")
new=""
for (m,ex,vals) in [("lD","lD_ex",("d","d","d")),("lR","lR_ex",("max n (mx ρ)","max n (mx ρ)","max (max n m) (mx ρ)")),("wg","wg_ex",("d + n + (1 + 1)","d + n + (1 + 1)","d + m + (1 + 1 + 1)"))]:
    for (nm,nd,v) in zip("TWU",("sT d ρ n","sW d ρ n","sU d ρ n m"),vals):
        new+=f"@[simp] theorem {m}_{nm} : {m} ({nd}) = {v} := by rw [{m}, {ex}.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp\n"
R("/-- The node `sR` taken n times adds n to the weight. -/",new+"/-- The node `sR` taken n times adds n to the weight. -/")
R("variable (C T U d ρ m : 𝔐.N)","variable (C T U d ρ n m : 𝔐.N)")
# leaves
R("⟨F, a, e, rfl⟩ <;>\n    simp only [hdL,","⟨F, a, e, rfl⟩ | ⟨A, a, t, N, e, rfl⟩ | ⟨G, rfl⟩ <;>\n    simp only [hdL,")
R("/-- The steps at C, ¬C and at its premise. -/","""  · -- transfinite induction: a true literal, or the node for the value v of t
    have v := P t (dn_ge _ _ _ _ _ _).2.1
    have q : lD (sT (dTi A a t N e) ρ (p1 (ev ρ t))) ≤ D ∧ lR (sT (dTi A a t N e) ρ (p1 (ev ρ t))) ≤ V ∧ wg (sT (dTi A a t N e) ρ (p1 (ev ρ t))) ≤ dTi A a t N e + bd V D := by
      rw [lD_T, lR_T, wg_T]
      exact ⟨hD, max_le v rV, (add_le_add_left (add_le_add_right v _) _).trans ((le_of_eq (by ring)).trans (add_le_add_right (((le_iff _ _).mpr ⟨V + (1 + 1), by ring⟩ : V + (1 + 1) ≤ V + V + (1 + 1 + 1 + 1)).trans (bd_V V D)) _))⟩
    by_cases c : Tru (ev ρ (Nt' t (cst N)))
    · rw [if_pos c] at H; obtain ⟨H1, -, H3⟩ := hdr_tri H
      rw [H3]; exact ⟨k (by norm_num) H1, zero_le, q⟩
    · rw [if_neg c] at H; obtain ⟨H1, -, H3⟩ := hdr_tri H
      rw [H3]; exact ⟨k (by norm_num) H1, zero_le, q⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; exact ⟨k (by norm_num) H1, zero_le, one ρ rV h4⟩
/-- **The step at the three nodes for transfinite induction.** The premise number m of `sW d ρ n` is bounded because it is at most V, not because of m ≺ n. -/
theorem step_wgT {n : 𝔐.N} (hD : dTi A a t N f ≤ D) (hR : mx ρ ≤ V) (hn : n ≤ V) (V1 : 1 ≤ V) (hA : fr (ev ρ A) ≤ V) {m : 𝔐.N} (hm : m ≤ V) :
    Sm V D (sT (dTi A a t N f) ρ n) m ∧ Sm V D (sW (dTi A a t N f) ρ n) m ∧ ∀ m', m' ≤ V → Sm V D (sU (dTi A a t N f) ρ n m') m := by
  classical
  have hf : f ≤ D := (le_self_add.trans (dn_ge _ _ _ _ _ _).1).trans hD
  refine ⟨?_, ?_, fun m' hm' => ?_⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri (hdr_T (d := dTi A a t N f) (ρ := ρ) n)
    refine sm_of (by rw [H3]; exact zero_le) ?_ ?_ ?_ (by rw [H1]; exact one_ne' (by norm_num)) <;> rw [ch_T, q1_dn, q2_dn, q4_dn]
    · rw [lD_K, lD_W, lD_L]; exact max_le hD hf
    · rw [lR_K, lR_W, lR_L, mx_upd]; exact max_le (max_le hn hR) (max_le hn hR)
    · rw [wg_K, wg_W, wg_L, wg_T]
      have b : fr (Bf (ev ρ A) n) ≤ V + (1 + 1) := by rw [Bf, fr_Al, fr_Or, fr_Ne, max_eq_right zero_le, add_assoc]; exact add_le_add_left hA _
      refine (add_le_add (add_le_add_right hf _) b).trans ((le_iff _ _).mpr ⟨V * V + D * V + V + V + V + D + (1 + 1), by unfold bd; ring⟩)
  · obtain ⟨H1, -, H3⟩ := hdr_tri (hdr_W (d := dTi A a t N f) (ρ := ρ) n)
    refine sm_of (by rw [H3]; exact zero_le) ?_ ?_ ?_ (by rw [H1]; exact one_ne' (by norm_num)) <;> rw [ch_W]
    · rw [lD_U]; exact hD
    · rw [lR_U]; exact max_le (max_le hn hm) hR
    · rw [wg_U, wg_W]
      refine (add_le_add_left (add_le_add_right hm _) _).trans ((le_of_eq (by ring)).trans (add_le_add (le_self_add.trans le_self_add) (((le_iff _ _).mpr ⟨V + 1, by ring⟩ : V + (1 + 1 + 1) ≤ V + V + (1 + 1 + 1 + 1)).trans (bd_V V D))))
  · obtain ⟨H1, -, H3⟩ := hdr_tri (hdr_U (d := dTi A a t N f) (ρ := ρ) n m')
    refine sm_of (by rw [H3]; split_ifs; exacts [V1, zero_le]) ?_ ?_ ?_ (by rw [H1]; exact one_ne' (by norm_num)) <;> rw [ch_U] <;> split_ifs
    · rw [lD_T]; exact hD
    · rw [lD_I]; exact zero_le
    · rw [lR_T]; exact max_le hm' hR
    · rw [lR_I]; exact zero_le
    · rw [wg_T, wg_U]; exact (add_le_add_right le_self_add _).trans le_self_add
    · rw [wg_I, wg_U, fr_Ne]; exact ((le_iff _ _).mpr ⟨1, by ring⟩ : (0 : 𝔐.N) + 0 + (1 + 1) ≤ 1 + 1 + 1).trans (le_add_self.trans le_self_add)
/-- The steps at C, ¬C and at its premise. -/""")
# validity of Λ for the step at a cut
R("theorem step_wgK {s : Bool} {m : 𝔐.N} (gT","theorem step_wgK (hΛ : Val Λ) {s : Bool} {m : 𝔐.N} (gT")
R("(step T gT 0 0)","(step hΛ T gT 0 0)")
R("theorem step_wg (D R : 𝔐.N) {s : Bool}","theorem step_wg (hΛ : Val Λ) (D R : 𝔐.N) {s : Bool}")
R("exact step_wgK g dT","exact step_wgK hΛ g dT")
R("    refine tree_ind3 (R := fun T m _ => lD T ≤ D → lR T ≤ R → m ≤ VV D R → Sm (VV D R) D T m) (by ddd [fn_lD.app1, fn_lR.app1, sig_sm]) ?_ ?_ ?_ E ?_ ?_\n",
"    refine tree_ind3 (R := fun T m _ => lD T ≤ D → lR T ≤ R → m ≤ VV D R → Sm (VV D R) D T m) (by ddd [fn_lD.app1, fn_lR.app1, sig_sm]) ?_ ?_ ?_ ?_ E ?_ ?_\n")
R("    · intro U _ i m _ hD hR hm; rw [lD_R]","""    · intro _ A a t N f ρ n _ _ m _
      have A1 (h : dTi A a t N f ≤ D) (r : mx ρ ≤ R) : fr (ev ρ A) ≤ VV D R := (fr_le _).trans (ev_VV ((dn_ge _ _ _ _ _ _).2.2.2.trans h) r)
      refine ⟨fun hD hR hm => ?_, fun hD hR hm => ?_, fun m' hD hR hm => ?_⟩
      · rw [lD_T] at hD; rw [lR_T] at hR
        have r := (le_max_right _ _).trans hR
        exact (step_wgT hD (r.trans RV) (((le_max_left _ _).trans hR).trans RV) V1 (A1 hD r) hm).1
      · rw [lD_W] at hD; rw [lR_W] at hR
        have r := (le_max_right _ _).trans hR
        exact (step_wgT hD (r.trans RV) (((le_max_left _ _).trans hR).trans RV) V1 (A1 hD r) hm).2.1
      · rw [lD_U] at hD; rw [lR_U] at hR
        have r := (le_max_right _ _).trans hR
        have r' := (le_max_left _ _).trans hR
        exact (step_wgT hD (r.trans RV) (((le_max_left _ _).trans r').trans RV) V1 (A1 hD r) hm).2.2 m' (((le_max_right _ _).trans r').trans RV)
    · intro U _ i m _ hD hR hm; rw [lD_R]""")
R("theorem seq_wg {s : Bool}","theorem seq_wg {Λ : 𝔐.N} (hΛ : Val Λ) {s : Bool}")
R("step_wg D (lR (F i))","step_wg hΛ D (lR (F i))")
R("-lD_I, -lR_I, -wg_I] at H ⊢","-lD_I, -lR_I, -wg_I, -lD_T, -lR_T, -wg_T] at H ⊢")
open(L+'RoadWeakBaseTibTree.lean','w').write(s)
