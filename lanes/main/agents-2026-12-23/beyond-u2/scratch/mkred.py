import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsRed.lean').read()
i=s.index("/-! ### The cuts allowed below a bound -/")
body=s[i:s.index("end LogicUnity.CrossRepo.WeakBase.Gts")]
def R(a,b,n=1):
    global body
    assert body.count(a)==n,(a,body.count(a)); body=body.replace(a,b)
body=re.sub(r"\bDer (?=[a-z(])","Der V ",body)
body=re.sub(r"\bGd (?=(true|false|s)\b)","Gd V ",body)
body=re.sub(r"\bStC (?=(true|false|s)\b)","StC V ",body)
R("variable {j s t u v ρ : 𝔐.N}","variable {V j s t u v ρ : 𝔐.N}")
R("""open Classical in
/-- The first true literal among""","""open Classical in
theorem ftr_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ ρ l, l ≠ 0 → F ρ l = if Tru (ev ρ (hd l)) then ev ρ (hd l) else F ρ (tl l) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun ρ l s => if Tru (ev ρ (hd l)) then ev ρ (hd l) else ent s (pair ρ (tl l))) (by ddd [sig_tru, fn_ev.app2])
  refine ⟨F, hF, fun ρ l l0 => ?_⟩
  obtain ⟨s, h, val⟩ := e ρ l
  rw [h, val _ _ (add_lt_add_right (tl_lt l0) ρ)]
/-- The first true literal among the values of the entries of l. -/
noncomputable def ftr (ρ l : 𝔐.N) : 𝔐.N := ftr_ex.choose ρ l
theorem fn_ftr : Fn fun v : Fin 2 → 𝔐.N => ftr (v 0) (v 1) := ftr_ex.choose_spec.1
open Classical in
theorem ftr_spec {ρ : 𝔐.N} (l Y : 𝔐.N) : Mem Y l → Tru (ev ρ Y) → Tru (ftr ρ l) ∧ ∃ X, X < l ∧ Mem X l ∧ ftr ρ l = ev ρ X := by
  refine strong1 (R := fun l => Mem Y l → Tru (ev ρ Y) → Tru (ftr ρ l) ∧ ∃ X, X < l ∧ Mem X l ∧ ftr ρ l = ev ρ X) (by ddd [sig_mem.ap2, sig_tru, fn_ev.app2, fn_ftr.app2]) (fun l ih m y => ?_) l
  obtain ⟨l0, m'⟩ := mem_iff.mp m
  have e := ftr_ex.choose_spec.2 ρ l l0
  change ftr ρ l = if _ then _ else ftr ρ (tl l) at e
  by_cases c : Tru (ev ρ (hd l))
  · rw [if_pos c] at e; exact ⟨e ▸ c, _, mem_lt (mem_iff.mpr ⟨l0, .inl rfl⟩), mem_iff.mpr ⟨l0, .inl rfl⟩, e⟩
  · rw [if_neg c] at e
    obtain ⟨a, X, -, b, d⟩ := ih _ (tl_lt l0) (m'.resolve_left fun q => c (q ▸ y)) y
    have b' : Mem X l := mem_iff.mpr ⟨l0, .inr b⟩
    exact ⟨e ▸ a, X, mem_lt b', b', e.trans d⟩
open Classical in
/-- The first true literal among""")
R("else if hd d = L 11 then Gtz.tri (L 1) (ev ρ (As (q1 d))) 0 else Gtz.tri (L 3) 0 0","""else if hd d = L 11 then Gtz.tri (L 1) (ev ρ (As (q1 d))) 0
  else if hd d = L 12 then (if Tru (ev ρ (Nt' (q3 d) (cst (q5 d)))) then Gtz.tri (L 0) (ev ρ (Nt' (q3 d) (cst (q5 d)))) 0 else Gtz.tri (L 3) 0 0)
  else if hd d = L 13 then Gtz.tri (L 0) (ftr ρ (q1 d)) 0 else Gtz.tri (L 3) 0 0""")
R("ddd [fn_ftl.app2, fn_need","ddd [fn_ftr.app2, fn_ftl.app2, fn_need")
R("else if hd x = L 5 then Gtz.tri (L 2) (ng (q1 x)) (q2 x)\n","""else if hd x = L 5 then Gtz.tri (L 2) (ng (q1 x)) (q2 x)
  else if hd x = L 6 then Gtz.tri (L 3) 0 0 else if hd x = L 7 then Gtz.tri (L 1) (Pf x) 0 else if hd x = L 8 then Gtz.tri (L 2) (Pf x) (if chi (q2 x) (q1 x) = 1 then 1 else 0)
""")
R("fn_hdI.app1, fn_ng.app1])","fn_hdI.app1, fn_ng.app1, fn_Pf.app1, fn_chi.app2])")
R("open Classical in\ntheorem hdr_K","""theorem hdr_T (n : 𝔐.N) : hdr (sT d ρ n) = Gtz.tri (L 3) 0 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
theorem hdr_W (n : 𝔐.N) : hdr (sW d ρ n) = Gtz.tri (L 1) (Bf (ev ρ (q1 d)) n) 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [Pf]
open Classical in
theorem hdr_U (n m : 𝔐.N) : hdr (sU d ρ n m) = Gtz.tri (L 2) (Of (ev ρ (q1 d)) n m) (if chi m n = 1 then 1 else 0) := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [Pf]
open Classical in
theorem hdr_K""")
R("else if hd d = L 11 then sL (q4 d) (upd ρ (fX (q2 d)) m) else sL (q4 d) ρ","else if hd d = L 11 then sL (q4 d) (upd ρ (fX (q2 d)) m) else if hd d = L 12 then sT d ρ (p1 (ev ρ (q3 d))) else sL (q4 d) ρ")
R("else if hd x = L 5 then sI (Sub (q1 x) (q2 x))\n","""else if hd x = L 5 then sI (Sub (q1 x) (q2 x))
  else if hd x = L 6 then sK (Bf (ev (q5 x) (q1 (q4 x))) (q1 x)) (sW (q4 x) (q5 x) (q1 x)) (sL (q4 (q4 x)) (upd (q5 x) (fv (q2 (q4 x))) (q1 x))) else if hd x = L 7 then sU (q4 x) (q5 x) (q1 x) m
  else if hd x = L 8 then (if chi (q2 x) (q1 x) = 1 then sT (q4 x) (q5 x) (q2 x) else sI (Ne' (cst (chi (q2 x) (q1 x))) (cst 1)))
""")
R("(by unfold chT; ddd [","(by unfold chT upd; ddd [fn_Bf.app2, fn_ev.app2, fn_chi.app2, ")
R("open Classical in\ntheorem ch_K","""theorem ch_T (n : 𝔐.N) : ch m (sT d ρ n) = sK (Bf (ev ρ (q1 d)) n) (sW d ρ n) (sL (q4 d) (upd ρ (fv (q2 d)) n)) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
theorem ch_W (n : 𝔐.N) : ch m (sW d ρ n) = sU d ρ n m := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
open Classical in
theorem ch_U (n m' : 𝔐.N) : ch m (sU d ρ n m') = if chi m' n = 1 then sT d ρ m' else sI (Ne' (cst (chi m' n)) (cst 1)) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
open Classical in
theorem ch_K""")
R("def StC V (s : Bool) (T m X e : 𝔐.N)","def StC V (s : Bool) (T m X e : 𝔐.N)",0) if False else None
R("def StC (s : Bool) (T m X e : 𝔐.N)","def StC (V : 𝔐.N) (s : Bool) (T m X e : 𝔐.N)")
R("theorem sig_StC (s : Bool)","theorem sig_StC {V : 𝔐.N} (s : Bool)")
R("theorem chn_spec {A","theorem chn_spec {V A")
R("theorem step_K {s : Bool} {C","theorem step_K {V : 𝔐.N} {s : Bool} {C")
R("theorem step_R {s : Bool} {U","theorem step_R {s : Bool} {V U")
R("theorem rn_spec {s : Bool} {T","theorem rn_spec {s : Bool} {V T"); R("theorem rn_tb {s : Bool} {T","theorem rn_tb {s : Bool} {V T")
R("theorem step_E {U","theorem step_E {V U"); R("theorem step_I {C","theorem step_I {V C"); R("theorem step_J {C","theorem step_J {V C")
R("theorem step_one {d","theorem step_one {V d")
R("/-- **The step at a leaf.** -/\ntheorem step_L {d : 𝔐.N} (h : Der V d) (ρ","""theorem ne01 : (0 : 𝔐.N) ≠ 1 := fun e => one_ne e.symm
/-- **The step at the three nodes for transfinite induction.** -/
theorem step_ti {V A a t N f ρ n : 𝔐.N} (h : Der V (dTi A a t N f)) (hn : Vn n) (m X : 𝔐.N) :
    (StH false (sT (dTi A a t N f) ρ n) ∧ (¬ kd (sT (dTi A a t N f) ρ n) = L 0 → StC V false (sT (dTi A a t N f) ρ n) m X (ch m (sT (dTi A a t N f) ρ n)))) ∧
    (StH false (sW (dTi A a t N f) ρ n) ∧ (¬ kd (sW (dTi A a t N f) ρ n) = L 0 → StC V false (sW (dTi A a t N f) ρ n) m X (ch m (sW (dTi A a t N f) ρ n)))) ∧
    ∀ m', StH false (sU (dTi A a t N f) ρ n m') ∧ (¬ kd (sU (dTi A a t N f) ρ n m') = L 0 → StC V false (sU (dTi A a t N f) ρ n m') m X (ch m (sU (dTi A a t N f) ρ n m'))) := by
  classical
  obtain ⟨-, -, -, hf, hA, fr⟩ := der_ti.mp h
  have o := (vn_dO f hf).1
  have n21 : ¬ (L 2 : 𝔐.N) = L 1 := one_ne' (by norm_num)
  refine ⟨?_, ?_, fun m' => ?_⟩
  · obtain ⟨H1, -, -⟩ := hdr_tri (hdr_T (d := dTi A a t N f) (ρ := ρ) n)
    rw [ch_T, q1_dn, q2_dn, q4_dn]
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨.inr rfl, gd_W.mpr ⟨h, hn⟩, gd_L.mpr hf⟩, by rw [tO_K, tO_W, tO_L, tO_T]; exact ti_cut o hn, ?_, fun k => .inl ?_⟩⟩
    · rw [tb_K, tb_W, tb_L, tb_T, dh_ti, show rk' false (Bf (ev ρ A) n) = up (up (sh A)) from sh_Bf]
      exact max_le (max_le le_rfl (le_max_left _ _)) (le_max_right _ _)
    · rcases in_K.mp k with ⟨k, c⟩ | ⟨k, c⟩
      · obtain ⟨f1, k⟩ := in_W.mp k; exact in_T.mpr ⟨f1, .inl (k.resolve_right c)⟩
      · have u : ev (upd ρ (fv a) n) (fv a) = cst n := by rw [ev_fv, get_same]
        have q := ev_upd (ρ := ρ) (m := n) A hA
        obtain ⟨f1, Y, y, rfl⟩ := in_L.mp k
        by_cases c1 : Y = ng (Pb A (fv a))
        · exact absurd (by rw [c1, ev_ng, ev_Pb u, q]) c
        by_cases c2 : Y = ins false (fv a) 0 A
        · exact in_T.mpr ⟨f1, .inr (by rw [c2, ev_ins u, q])⟩
        · exact in_T.mpr ⟨f1, .inl ⟨Y, mem_tt.mpr ⟨y, c1, c2⟩, ev_upd Y (fr Y y c1 c2)⟩⟩
  · have H := hdr_W (d := dTi A a t N f) (ρ := ρ) n
    rw [q1_dn] at H
    obtain ⟨H1, H2, -⟩ := hdr_tri H
    rw [ch_W]
    refine ⟨.inr (.inl ⟨H1, by rw [H2]; exact cj_Bf, by rw [H2]; exact in_W.mpr ⟨cj_nfls (.inl cj_Bf), .inr rfl⟩⟩), fun _ => ⟨gd_U.mpr ⟨h, hn⟩, ?_, by rw [tb_U, tb_W], fun k => ?_⟩⟩
    · rw [tO_U, tO_W]; split_ifs with c
      · obtain ⟨c1, -, c3⟩ := chi_one.mp c; exact tiJ_lt o c1 hn c3
      · have w := vn_vs o (vn_vw hn); exact below_vw vn_one vn_one (one_vw w) (one_vw w)
    · obtain ⟨f1, k | k⟩ := in_U.mp k
      · exact .inl (in_W.mpr ⟨f1, .inl k⟩)
      · exact .inr ⟨by rw [H1]; exact one_ne' (by norm_num), by rw [Adf, H1, H2, if_pos rfl, sub_Bf, k]⟩
  · have H := hdr_U (d := dTi A a t N f) (ρ := ρ) n m'
    rw [q1_dn] at H
    obtain ⟨H1, H2, H3⟩ := hdr_tri H
    have nz : ¬ kd (sU (dTi A a t N f) ρ n m') = L 3 := by rw [H1]; exact one_ne' (by norm_num)
    rw [ch_U]
    refine ⟨.inr (.inr (.inl ⟨H1, by rw [H2]; exact dj_Of, by rw [H2]; exact in_U.mpr ⟨cj_nfls (.inr dj_Of), .inr rfl⟩⟩)), fun _ => ?_⟩
    by_cases c : chi m' n = 1
    · obtain ⟨c1, -, -⟩ := chi_one.mp c
      rw [if_pos c] at H3 ⊢
      refine ⟨gd_T.mpr ⟨h, c1⟩, by rw [tO_U, if_pos c, tO_T]; exact lt_vS (vn_tiJ o c1), by rw [tb_T, tb_U], fun k => ?_⟩
      obtain ⟨f1, k | k⟩ := in_T.mp k
      · exact .inl (in_U.mpr ⟨f1, .inl k⟩)
      · exact .inr ⟨nz, by rw [Adf, H1, H2, H3, if_neg n21, if_pos rfl, Of, sub_Or, if_neg one_ne, k]⟩
    · rw [if_neg c] at H3 ⊢
      refine ⟨gd_I.mpr ⟨by simp [tt_ct], by simp⟩, ?_, by rw [tb_I]; exact zero_le, fun k => ?_⟩
      · rw [tO_U, if_neg c, tO_I, f3, f2, fr_Ne, _root_.add_zero, vk_succ, vk_zero]; exact lt_vS vn_one
      · obtain ⟨f1, k | k⟩ := in_I.mp k
        · exact .inr ⟨nz, by rw [Adf, H1, H2, H3, if_neg n21, if_pos rfl, Of, sub_Or, if_pos rfl, k]⟩
        · exact absurd (by rw [k, ng_Ne]; simp [Fls, c]) f1

/-- **The step at a leaf.** -/
theorem step_L {V d : 𝔐.N} (hV : Val V) (h : Der V d) (ρ""")
R("⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ <;>","⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, N, e, rfl⟩ | ⟨G, rfl⟩ <;>")
R("-ev_Cm] at H ⊢\n","-ev_Cm, -tru_Ne, -tru_Eq] at H ⊢\n")
R("\n/-! ### The step at every tree -/","""  · -- transfinite induction: a true literal, or the node for the value v of t
    obtain ⟨-, ht, hN, he, -⟩ := der_ti.mp h
    obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) ht
    by_cases c : Tru (ev ρ (Nt' t (cst N)))
    · rw [if_pos c] at H; obtain ⟨H1, H2, -⟩ := hdr_tri H
      exact ⟨.inl ⟨H1, by rw [H2]; exact c, by rw [H2]; exact in_L.mpr ⟨c.nfls, _, need_ti.mpr (.inl rfl), rfl⟩⟩, fun c => absurd H1 c⟩
    · rw [if_neg c] at H; obtain ⟨H1, H2, -⟩ := hdr_tri H
      obtain ⟨c1, -, c3⟩ := not_not.mp (mt (tru_Nt hv (ev_cst ρ N)).mpr c)
      rw [hv, p1_cst]
      refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_T.mpr ⟨h, c1⟩, by rw [tO_T, tO_L, dO_ti]; exact tiJ_mono (vn_dO e he).1 c1 hN c3, by rw [tb_T, tb_L], fun k => .inl ?_⟩⟩
      obtain ⟨f1, ⟨Y, y, k⟩ | k⟩ := in_T.mp k
      · exact in_L.mpr ⟨f1, Y, need_ti.mpr (.inr (.inr (mem_tt.mp y))), k⟩
      · exact in_L.mpr ⟨f1, _, need_ti.mpr (.inr (.inl rfl)), by rw [k, ev_ins hv]⟩
  · -- an axiom of the list V
    obtain ⟨H1, H2, -⟩ := hdr_tri H
    obtain ⟨Y, y, c⟩ := hV _ (der_vx.mp h) ρ
    obtain ⟨T1, Z, -, T2, T3⟩ := ftr_spec G Y y c
    refine ⟨.inl ⟨H1, H2 ▸ T1, ?_⟩, fun c => absurd H1 c⟩
    rw [H2, T3]; exact in_L.mpr ⟨T3 ▸ T1.nfls, Z, by rw [need_vx]; exact T2, rfl⟩

/-! ### The step at every tree -/""")
R("theorem step {s : Bool} : ∀ T","theorem step {V : 𝔐.N} (hV : Val V) {s : Bool} : ∀ T")
R("?_ ?_ ?_ E ?_ ?_","?_ ?_ ?_ ?_ E ?_ ?_")
R("exact step_L h ρ m X\n","exact step_L hV h ρ m X\n")
R("exact step_J h c c' m X\n","exact step_J h c c' m X\n    · rintro rfl A a t N f ρ n h hn m X; exact step_ti h hn m X\n")
R("intro C U V c h h' i j m X; exact","intro C U U' c h h' i j m X; exact")
R("theorem step_empty {T : 𝔐.N} (h","theorem step_empty {V : 𝔐.N} (hV : Val V) {T : 𝔐.N} (h")
body=body.replace("(step T h 0","(step hV T h 0").replace("step_empty (i 0)","step_empty hV (i 0)").replace("step_empty (p n 0)","step_empty hV (p n 0)")
a=body.index("/-- **If no sequence of these notations descends"); b=body.index("  rintro ⟨d, hd, h0⟩",a)
body=body[:a]+"""/-- **If no sequence of the notations below φ(1,0,0,0) descends, then S + TI has no derivation of the empty sequent, whatever valid sequents are added as axioms**, in every model of RCA₀. -/
theorem s_of_phi (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n)) {V : 𝔐.N} (hV : Val V) : ¬ ∃ d : 𝔐.N, Der V d ∧ need d = 0 := by
"""+body[b:]
R("open Classical in\ntheorem ch_ex","set_option maxHeartbeats 2000000 in\nopen Classical in\ntheorem ch_ex")
pre='''import LogicUnity.CrossRepo.RoadWeakBaseRamTre
import LogicUnity.CrossRepo.RoadWeakBaseGtsRed

/-!
# WEAK BASE, the system S + TI: the reduction, in every model of RCA₀

`RoadWeakBaseGtsRed` for the system S + TI of `RoadWeakBaseRamDrv`, with the same names, in the namespace `Ram`.
* **`step_ti`**: the step at the three nodes for transfinite induction. `sT d ρ n` (Γ, A(n)) is the cut of `sW d ρ n` and of the premise with n for its variable; `sW d ρ n` (Γ, ∀y(y ≺ n → A(y))) has the premises `sU d ρ n m`;
  `sU d ρ n m` (Γ, m ≺ n → A(m)) has the premise `sT d ρ m` if m ≺ n, and otherwise a true literal.
* `step_L`: at a leaf `dTi A a t N e` the next tree is `sT d ρ v` for the value v of t, if v ≺ N. At a leaf `dVx G` there is a true literal, by `Val V`.
* **`s_of_phi`**: if no sequence of the notations of `RoadWeakBaseLopNot` (below φ(1,0,0,0)) descends, then there is no d with `Der V d` and `need d = 0`, for each list V of valid sequents.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Gts (pd_mono le_pd)
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

'''
# these three do not mention the language
def cut(name_start,name_end):
    global body
    a=body.index(name_start); b=body.index(name_end,a); body=body[:a]+body[b:]
cut("theorem pd_mono","section\nvariable {s : Bool} {b b'")
cut("theorem one_ne' ","theorem tru_ng")
open('RoadWeakBaseRamRed.lean','w').write(pre+body+"end LogicUnity.CrossRepo.WeakBase.Ram\n")
