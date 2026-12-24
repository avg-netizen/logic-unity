import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsTre.lean').read()
body=s[s.index("/-! ### The parts of a formula -/"):s.index("end LogicUnity.CrossRepo.WeakBase.Gts")]
def R(a,b,n=1):
    global body
    assert body.count(a)==n,(a,body.count(a)); body=body.replace(a,b)
body=re.sub(r"\bDer (?=[a-z(])","Der V ",body)
body=re.sub(r"\bGd (?=(true|false|e)\b)","Gd V ",body)
body=re.sub(r"\bGUp (?=[(T])","GUp V ",body); body=re.sub(r"\bGLo (?=[(T])","GLo V ",body)
R("GUp V (T : 𝔐.N)","GUp (V T : 𝔐.N)"); R("GLo V (T : 𝔐.N)","GLo (V T : 𝔐.N)")
body=body.replace("sig_der.ap1","sig_der.ap2")
# parts for TI
R("/-! ### The notation and the bound of a derivation -/","""/-! ### The two formulas for transfinite induction -/

/-- **The value of ∀y(y ≺ n → A(y))**, for the value A of a formula. -/
def Bf (A n : 𝔐.N) : 𝔐.N := Al (Or' (Ne' (Ch (bv 0) (cst n)) (cst 1)) A)
/-- Its part number m: m ≺ n → A(m). -/
noncomputable def Of (A n m : 𝔐.N) : 𝔐.N := Or' (Ne' (cst (chi m n)) (cst 1)) (rep false (cst m) 0 A)
theorem fn_Bf : Fn fun v : Fin 2 → 𝔐.N => Bf (v 0) (v 1) := by unfold Bf; gdd
theorem fn_Of : Fn fun v : Fin 3 → 𝔐.N => Of (v 0) (v 1) (v 2) := by unfold Of; gdd [fn_chi.app2, (fn_rep _).app3]
section
variable {A n m ρ s : 𝔐.N}
theorem mk_Cb (i y : 𝔐.N) : mk (L 19) (bv i) y = Ch (bv i) y := by simp [mk, ndN_L]
theorem sub_Bf : Sub (Bf A n) m = Of A n m := by
  have e : rep false (cst m) 0 (Ch (bv 0) (cst n)) = cst (chi m n) := by rw [rep_bin (nd_ne _ _ _) (by simp)]; simp [rep_bv]
  rw [Bf, Of, sub_Al, rep_Or, rep_Ne, e, rep_cst]
theorem ev_Pb (h : ev ρ s = cst n) : ev ρ (Pb A s) = Bf (ev ρ A) n := by
  rw [Pb, Nt', Bf, ev_Al, ev_Or, ev_Ne, ev_C, h, ev_bv, mk_Cb, ev_Sc (ev_cst ρ 0), _root_.zero_add]
theorem sh_Bf : sh (Bf (ev ρ A) n) = up (up (sh A)) := by rw [Bf, sh_Al, sh_Or, sh_Ne, sh_ev, max_eq_right zero_le]
theorem cj_Bf : Cj (Bf A n) := cj_Al
theorem dj_Of : Dj (Of A n m) := dj_Or
end

/-! ### The notation and the bound of a derivation -/""")
R("  if hd x = L 0 then one' else if hd x = L 7 then vom else","  if hd x = L 0 ∨ hd x = L 13 then one' else if hd x = L 12 then tiJ (N (q4 x)) (q5 x) else if hd x = L 7 then vom else")
R("  if hd x = L 0 ∨ hd x = L 7 then 0 else if hd x = L 2 then max","  if hd x = L 0 ∨ hd x = L 7 ∨ hd x = L 13 then 0 else if hd x = L 12 then max (N (q4 x)) (up (up (sh (q1 x)))) else if hd x = L 2 then max")
R("ddd [fn_vs.app2, fn_vS.app1, fn_vw.app1, Fn.tv]","ddd [fn_vs.app2, fn_vS.app1, fn_vw.app1, Fn.tv, fn_tiJ.app2]")
R("by unfold dhT; ddd [Fn.max, fn_sh.app1]","by unfold dhT up; ddd [Fn.max, fn_sh.app1]")
R("@[simp] theorem dh_xs :","""@[simp] theorem dO_ti (N : 𝔐.N) : dO (dTi A a t N d) = tiJ (dO d) N := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_vx (G : 𝔐.N) : dO (dVx G) = one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dh_ti (N : 𝔐.N) : dh (dTi A a t N d) = max (dh d) (up (up (sh A))) := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_xs :""")
R("theorem vn_dO (d : 𝔐.N)","theorem vn_dO {V : 𝔐.N} (d : 𝔐.N)")
R("⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ <;>","⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, N, e, rfl⟩ | ⟨G, rfl⟩ <;>")
R("  · rw [dO_as]; exact S (i4 (der_as.mp h).2.1).1\n","""  · rw [dO_as]; exact S (i4 (der_as.mp h).2.1).1
  · obtain ⟨-, -, hN, he, -⟩ := der_ti.mp h; rw [dO_ti]; exact ⟨vn_tiJ (i4 he).1 hN, pos_vw _⟩
  · rw [dO_vx]; exact ⟨vn_one, zero_vLt⟩
""")
R("/-- The rank of a formula: for upper","""/-- **The three nodes for transfinite induction**, for d = `dTi A a t N e`, where Γ is its end sequent without ¬ t ≺ N and A(t). `sT d ρ n`: Γ, A(n). `sW d ρ n`: Γ, ∀y(y ≺ n → A(y)). `sU d ρ n m`: Γ, m ≺ n → A(m). -/
abbrev sT (d ρ n : 𝔐.N) : 𝔐.N := dn 6 n 0 0 d ρ
abbrev sW (d ρ n : 𝔐.N) : 𝔐.N := dn 7 n 0 0 d ρ
abbrev sU (d ρ n m : 𝔐.N) : 𝔐.N := dn 8 n m 0 d ρ

/-- The rank of a formula: for upper""")
R("else if hd x = L 0 then dh (q4 x) else 0","else if hd x = L 0 ∨ hd x = L 6 ∨ hd x = L 7 ∨ hd x = L 8 then dh (q4 x) else 0")
R("def BU (x : 𝔐.N) : Prop := ","def BU (V x : 𝔐.N) : Prop := ")
R("(x = sJ (q1 x) (q2 x) ∧ Cl 0 0 (q1 x) ∧ sh (q1 x) = 0 ∧ Cj (q1 x))\n","""(x = sJ (q1 x) (q2 x) ∧ Cl 0 0 (q1 x) ∧ sh (q1 x) = 0 ∧ Cj (q1 x)) ∨
  ((x = sT (q4 x) (q5 x) (q1 x) ∨ x = sW (q4 x) (q5 x) (q1 x) ∨ x = sU (q4 x) (q5 x) (q1 x) (q2 x)) ∧ q4 x = dTi (q1 (q4 x)) (q2 (q4 x)) (q3 (q4 x)) (q5 (q4 x)) (q4 (q4 x)) ∧ Der V (q4 x) ∧ Vn (q1 x))
""")
R("theorem sig_BU : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => BU (v 0) := by unfold BU; ddd [","theorem sig_BU {V : 𝔐.N} : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => BU V (v 0) := by unfold BU; ddd [sig_vn.ap1, ")
R("theorem sig_GU : Sig0","theorem sig_GU {V : 𝔐.N} : Sig0")
R("def BL (x : 𝔐.N)","def BL (V x : 𝔐.N)")
R("theorem sig_BL : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => BL (v 0)","theorem sig_BL {V : 𝔐.N} : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => BL V (v 0)")
R("def Gd (e : Bool) (T : 𝔐.N)","def Gd (V : 𝔐.N) (e : Bool) (T : 𝔐.N)")
R("theorem sig_gd (e : Bool)","theorem sig_gd {V : 𝔐.N} (e : Bool)")
R("theorem gu_iff {T : 𝔐.N}","theorem gu_iff {V T : 𝔐.N}"); R("theorem gl_iff {T : 𝔐.N}","theorem gl_iff {V T : 𝔐.N}")
R("GdT false BU (Gd V false)","GdT false (BU V) (Gd V false)"); R("GdT true BL (Gd V true)","GdT true (BL V) (Gd V true)")
body=re.sub(r"\(gd_ex false sig_BU \(by simp \[BU\]\)\)","(gd_ex false (sig_BU (V := V)) (by simp [BU]))",body)
body=re.sub(r"\(gd_ex true sig_BL \(by simp \[BL\]\)\)","(gd_ex true (sig_BL (V := V)) (by simp [BL]))",body)
R("def InT (D","""/-- The formula that such a node has besides Γ. -/
noncomputable def Pf (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 6 then rep false (cst (q1 x)) 0 (ev (q5 x) (q1 (q4 x))) else if hd x = L 7 then Bf (ev (q5 x) (q1 (q4 x))) (q1 x) else Of (ev (q5 x) (q1 (q4 x))) (q1 x) (q2 x)
theorem fn_Pf : Fn fun v : Fin 1 → 𝔐.N => Pf (v 0) := by unfold Pf; ddd [(fn_rep _).app3, fn_ev.app2, fn_Bf.app2, fn_Of.app3]
def InT (D""")
R("(hd x = L 5 ∧ ¬ Fls X ∧ (X = Sub (q1 x) (q2 x) ∨ X = ng (q1 x)))","""(hd x = L 5 ∧ ¬ Fls X ∧ (X = Sub (q1 x) (q2 x) ∨ X = ng (q1 x))) ∨
  ((hd x = L 6 ∨ hd x = L 7 ∨ hd x = L 8) ∧ ¬ Fls X ∧ ((∃ Y, Y < tl (tl (need (q4 x))) ∧ Mem Y (tl (tl (need (q4 x)))) ∧ X = ev (q5 x) Y) ∨ X = Pf x))""")
R("fn_ng.app1, fn_Sub.app2])\n  refine ⟨fun X x","fn_ng.app1, fn_Sub.app2, fn_Pf.app1])\n  refine ⟨fun X x")
R("else if hd x = L 4 then vk (f3 (q1 x)) else vk (f2 (q1 x))","""else if hd x = L 4 then vk (f3 (q1 x))
  else if hd x = L 6 then tiJ (dO (q4 (q4 x))) (q1 x) else if hd x = L 7 then tiW (dO (q4 (q4 x))) (q1 x) else if hd x = L 8 then (if chi (q2 x) (q1 x) = 1 then vS (tiJ (dO (q4 (q4 x))) (q2 x)) else vS one') else vk (f2 (q1 x))""")
R("attribute [local irreducible] vw ve vk vs f2 f3 in","attribute [local irreducible] vw ve vk vs f2 f3 vS tiJ tiW one' chi in")
R("fn_f3.app1, fn_dO.app1])","fn_f3.app1, fn_dO.app1, fn_tiJ.app2, fn_tiW.app2, fn_vS.app1, fn_chi.app2])")
R("variable {e : Bool} {d ρ T U C X m : 𝔐.N}","variable {e : Bool} {V d ρ T U C X m A a t N n : 𝔐.N}")
R("/-- **`sE` takes an upper","""@[simp] theorem gd_T : Gd V false (sT (dTi A a t N d) ρ n) ↔ Der V (dTi A a t N d) ∧ Vn n := by rw [gu_iff]; simp [GdT, BU]
@[simp] theorem gd_W : Gd V false (sW (dTi A a t N d) ρ n) ↔ Der V (dTi A a t N d) ∧ Vn n := by rw [gu_iff]; simp [GdT, BU]
@[simp] theorem gd_U : Gd V false (sU (dTi A a t N d) ρ n m) ↔ Der V (dTi A a t N d) ∧ Vn n := by rw [gu_iff]; simp [GdT, BU]
/-- **`sE` takes an upper""")
R("(∃ U, T = sR U) ∨ ∃ C U V, T = sK C U V := by\n  rcases gu_iff.mp h with (h | h | h) | h | h","""(∃ U, T = sR U) ∨ (∃ C U V, T = sK C U V) ∨
    ∃ A a t N d ρ n, Der V (dTi A a t N d) ∧ Vn n ∧ (T = sT (dTi A a t N d) ρ n ∨ T = sW (dTi A a t N d) ρ n ∨ ∃ m, T = sU (dTi A a t N d) ρ n m) := by
  rcases gu_iff.mp h with (h | h | h | h) | h | h
  case inl.inr.inr.inr =>
    obtain ⟨c, e, a, b⟩ := h
    refine .inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, q5 T, _, e ▸ a, b, ?_⟩))))
    rw [← e]; exact c.imp id fun c => c.imp id fun c => ⟨_, c⟩""")
R(".inr (.inr (.inr (.inl ⟨_, h.1⟩))), .inr (.inr (.inr (.inr ⟨_, _, _, h.1⟩)))]\ntheorem gl_cases",".inr (.inr (.inr (.inl ⟨_, h.1⟩))), .inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩))))]\ntheorem gl_cases")
R("@[simp] theorem tO_L :","""theorem mem_tt {X : 𝔐.N} : Mem X (tl (tl (need (dTi A a t N d)))) ↔ Mem X (need d) ∧ X ≠ ng (Pb A (fv a)) ∧ X ≠ ins false (fv a) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := X ≠ ins false (fv a) 0 A), -ne_eq]
/-- **The end sequents of the three nodes.** -/
theorem in_T : In (sT (dTi A a t N d) ρ n) X ↔ ¬ Fls X ∧ ((∃ Y, Mem Y (tl (tl (need (dTi A a t N d)))) ∧ X = ev ρ Y) ∨ X = rep false (cst n) 0 (ev ρ A)) := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, Pf, hd_dn, L_inj, q1_dn, q2_dn, q4_dn, q5_dn]; norm_num
  exact fun _ => or_congr ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩ Iff.rfl
theorem in_W : In (sW (dTi A a t N d) ρ n) X ↔ ¬ Fls X ∧ ((∃ Y, Mem Y (tl (tl (need (dTi A a t N d)))) ∧ X = ev ρ Y) ∨ X = Bf (ev ρ A) n) := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, Pf, hd_dn, L_inj, q1_dn, q2_dn, q4_dn, q5_dn]; norm_num
  exact fun _ => or_congr ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩ Iff.rfl
theorem in_U : In (sU (dTi A a t N d) ρ n m) X ↔ ¬ Fls X ∧ ((∃ Y, Mem Y (tl (tl (need (dTi A a t N d)))) ∧ X = ev ρ Y) ∨ X = Of (ev ρ A) n m) := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, Pf, hd_dn, L_inj, q1_dn, q2_dn, q4_dn, q5_dn]; norm_num
  exact fun _ => or_congr ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩ Iff.rfl
@[simp] theorem tO_T : tO (sT (dTi A a t N d) ρ n) = tiJ (dO d) n := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_W : tO (sW (dTi A a t N d) ρ n) = tiW (dO d) n := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
open Classical in
theorem tO_U : tO (sU (dTi A a t N d) ρ n m) = if chi m n = 1 then vS (tiJ (dO d) m) else vS one' := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tb_T : tb e (sT d ρ n) = dh d := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tb_W : tb e (sW d ρ n) = dh d := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tb_U : tb e (sU d ρ n m) = dh d := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tO_L :""")
W3="(w : e = false → ∀ A a t N d ρ n, Der V (dTi A a t N d) → Vn n → ∀ x y, R (sT (dTi A a t N d) ρ n) x y ∧ R (sW (dTi A a t N d) ρ n) x y ∧ ∀ m, R (sU (dTi A a t N d) ρ n m) x y)"
W1="(w : e = false → ∀ A a t N d ρ n, Der V (dTi A a t N d) → Vn n → R (sT (dTi A a t N d) ρ n) ∧ R (sW (dTi A a t N d) ρ n) ∧ ∀ m, R (sU (dTi A a t N d) ρ n m))"
R("Cj C → ∀ x y, R (sJ C m) x y) (E","Cj C → ∀ x y, R (sJ C m) x y)\n    "+W3+"\n    (E")
R("Cj C → R (sJ C m))\n","Cj C → R (sJ C m))\n    "+W1+"\n")
R("    · exact r' e'\n    · exact k' e'\n  · rcases gl","""    · exact r' e'
    · exact k' e'
    · obtain ⟨q1, q2, q3⟩ := w rfl A a t N d ρ n c c' x y
      rcases e' with rfl | rfl | ⟨m, rfl⟩; exacts [q1, q2, q3 m]
  · rcases gl""")
R("| ⟨U, e'⟩ | ⟨C, U, V, e'⟩\n    · exact l rfl","| ⟨U, e'⟩ | ⟨C, U, V, e'⟩ | ⟨A, a, t, N, d, ρ, n, c, c', e'⟩\n    · exact l rfl")
R("(fun a b c d f g _ _ => j a b c d f g) ","(fun a b c d f g _ _ => j a b c d f g) (fun a b c d f g h i k l _ _ => w a b c d f g h i k l) ")
R("(pos_vw _⟩","(pos_vw _⟩",0)
R("exact vk_pos ((fr_pos (.inl c) s).trans_le le_self_add)\n","""exact vk_pos ((fr_pos (.inl c) s).trans_le le_self_add)
    · intro _ A a t N d ρ n h hn
      have o := (vn_dO d (der_ti.mp h).2.2.2.1).1
      rw [tO_T, tO_W]; refine ⟨⟨vn_tiJ o hn, pos_vw _⟩, ⟨vn_tiW o hn, pos_vw _⟩, fun m => ?_⟩
      rw [tO_U]; split_ifs with c
      · exact ⟨vn_vS (vn_tiJ o (chi_one.mp c).1), pos_vS (vn_tiJ o (chi_one.mp c).1)⟩
      · exact ⟨vn_vS vn_one, pos_vS vn_one⟩
""")
R("    · intro _ C m _ _ _ k; exact (in_J.mp k).1\n","    · intro _ C m _ _ _ k; exact (in_J.mp k).1\n    · intro _ A a t N d ρ n _ _; exact ⟨fun k => (in_T.mp k).1, fun k => (in_W.mp k).1, fun m k => (in_U.mp k).1⟩\n")
R("?_ ?_ ?_ E ?_ ?_","?_ ?_ ?_ ?_ E ?_ ?_",2)
# clash of the bound name V for a tree with the list V
body=body.replace("∃ C U V, T = sK C U V","∃ C U U', T = sK C U U'").replace("⟨C, U, V, e'⟩","⟨C, U, U', e'⟩").replace("∀ C U V, (sh C = 0 ∨ e = false) → Gd V e U → Gd V e V → (∀ x y, R U x y) → (∀ x y, R V x y) → ∀ x y, R (sK C U V) x y","∀ C U U', (sh C = 0 ∨ e = false) → Gd V e U → Gd V e U' → (∀ x y, R U x y) → (∀ x y, R U' x y) → ∀ x y, R (sK C U U') x y")
body=body.replace("∀ C U V, (sh C = 0 ∨ e = false) → Gd V e U → Gd V e V → R U → R V → R (sK C U V)","∀ C U U', (sh C = 0 ∨ e = false) → Gd V e U → Gd V e U' → R U → R U' → R (sK C U U')")
body=body.replace("have k' {C U V : 𝔐.N} (e' : T = sK C U V)","have k' {C U U' : 𝔐.N} (e' : T = sK C U U')").replace("exact k C U V c a b (fun x y => ih U (lt_K C U V).1 x y a) (fun x y => ih V (lt_K C U V).2 x y b)","exact k C U U' c a b (fun x y => ih U (lt_K C U U').1 x y a) (fun x y => ih U' (lt_K C U U').2 x y b)")
body=body.replace("intro C U V _ _ _ i k;","intro C U U' _ _ _ i k;").replace("intro C U V _ _ _ i i' k;","intro C U U' _ _ _ i i' k;")
pre='''import LogicUnity.CrossRepo.RoadWeakBaseRamDrv
import LogicUnity.CrossRepo.RoadWeakBaseGtsTre

/-!
# WEAK BASE, the system S + TI: closed trees, their end sequents and notations, in every model of RCA₀

`RoadWeakBaseGtsTre` for the system S + TI, with the same names, in the namespace `Ram`; V is the list of further axioms.
* New trees, all of them upper trees, for d = `dTi A a t N e` with the end sequent Γ, ¬ t ≺ N, A(t): **`sT d ρ n`: Γ, A(n). `sW d ρ n`: Γ, ∀y(y ≺ n → A(y)). `sU d ρ n m`: Γ, m ≺ n → A(m)** (`in_T`, `in_W`, `in_U`).
* Their notations are `tiJ δ n`, `tiW δ n` and `tiJ δ m` + 1, with δ that of e (`tO_T`, `tO_W`, `tO_U`). The derivation d has `tiJ δ N`. `vn_tO`: they are normal forms and not 0.
* `Bf A n`, `Of A n m`: the values of the two formulas.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

'''
open('RoadWeakBaseRamTre.lean','w').write(pre+body+"end LogicUnity.CrossRepo.WeakBase.Ram\n")
