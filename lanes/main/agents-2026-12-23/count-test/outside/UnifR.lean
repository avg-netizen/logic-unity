import UnifS

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Runs and certificates are uniformly definable**: "V with the enumeration E is a run over N" and "V, E, P witness that V₀ is illegal over N", when N, V, E, P are given by sets. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### 1. From uniform to arithmetical -/

theorem Un₁.dn {R : ∀ P : Pt, Num P.M → Prop} (h : Un₁ R) (P : Pt) : Dn₁ (R P) := by
  obtain ⟨p, hp⟩ := h; exact ⟨P.Z, p, fun d => (Iff.of_eq (by congr 1)).trans (hp ⟨P, d.2⟩)⟩
theorem Un₂.dn {R : ∀ P : Pt, Num P.M → Num P.M → Prop} (h : Un₂ R) (P : Pt) : Dn₂ (R P) := by
  obtain ⟨p, hp⟩ := h; exact ⟨P.Z, p, fun d => (Iff.of_eq (by congr 1)).trans (hp ⟨⟨P, d.1.2⟩, d.2⟩)⟩
theorem Un₃.dn {R : ∀ P : Pt, Num P.M → Num P.M → Num P.M → Prop} (h : Un₃ R) (P : Pt) : Dn₃ (R P) := by
  obtain ⟨p, hp⟩ := h; exact ⟨P.Z, p, fun d => (Iff.of_eq (by congr 1)).trans (hp ⟨⟨⟨P, d.1.1.2⟩, d.1.2⟩, d.2⟩)⟩
theorem Dn₂.at {M : Str} [Tru M] [Th0 M] {R : Num M → Num M → Prop} (h : Dn₂ R) (q : Num M) : Dn₁ (R q) := Dn.rel₂ (C := (Cx.nil M).more) h (.const _ q) (.last _)
theorem Dn₃.at {M : Str} [Tru M] [Th0 M] {R : Num M → Num M → Num M → Prop} (h : Dn₃ R) (q : Num M) : Dn₂ (R q) :=
  Dn.rel₃ (C := (Cx.nil M).more.more) h (.const _ q) (.wk (.last _)) (.last _)

/-! ### 2. Two indices in one -/

instance : Arf₁ fun n => n.unpair.2 := arf₁ (Primrec.snd.comp Primrec.unpair).to_comp
noncomputable def pa {M : Str} (n : Num M) : Num M := sf₁ M (fun n => n.unpair.1) n
noncomputable def pb {M : Str} (n : Num M) : Num M := sf₁ M (fun n => n.unpair.2) n
theorem pa_pr {M : Str} [Tru M] [Th0 M] (a b : Num M) : pa (Ops.pr a b) = a :=
  (show ∀ a b : Num M, sf₁ M (fun n => n.unpair.1) (sf₂ M Nat.pair a b) = a by transfer fun a b : ℕ => by rw [Nat.unpair_pair]) a b
theorem pb_pr {M : Str} [Tru M] [Th0 M] (a b : Num M) : pb (Ops.pr a b) = b :=
  (show ∀ a b : Num M, sf₁ M (fun n => n.unpair.2) (sf₂ M Nat.pair a b) = b by transfer fun a b : ℕ => by rw [Nat.unpair_pair]) a b
theorem ut_pa : Ut₁ fun P => pa (M := P.M) := ut_sf₁ _
theorem ut_pb : Ut₁ fun P => pb (M := P.M) := ut_sf₁ _

/-- A relation of the index pr q n. -/
theorem Un₁.two {R : ∀ P : Pt, Num P.M → Num P.M → Prop} (h : Un₁ fun P z => R P (pa z) (pb z)) : Un₂ R := by
  have a := ut_pr
  exact Un.congr (show Un₂ fun P q n => R P (pa (Ops.pr q n)) (pb (Ops.pr q n)) from Un.rel₁ h (.fn₂ a (Ut.last _).wk (Ut.last _))) fun d => by dsimp only; rw [pa_pr, pb_pr]
theorem Un₂.two {R : ∀ P : Pt, Num P.M → Num P.M → Num P.M → Prop} (h : Un₂ fun P z x => R P (pa z) (pb z) x) : Un₃ R := by
  have a := ut_pr
  exact Un.congr (show Un₃ fun P q n x => R P (pa (Ops.pr q n)) (pb (Ops.pr q n)) x from Un.rel₂ h (.fn₂ a (Ut.last _).wk.wk (Ut.last _).wk) (Ut.last _)) fun d => by dsimp only; rw [pa_pr, pb_pr]

variable {S N K A B : ∀ P : Pt, Num P.M → Sr (Num P.M)} {V E a : ∀ P : Pt, Num P.M → Num P.M → Num P.M} {W v f : ∀ P : Pt, Num P.M → Num P.M} {R : ∀ P : Pt, Num P.M → Num P.M → Prop}

/-! ### 3. The laws -/

theorem u3_lin (h : U3 S) : Un₁ fun P q => LinS (S P q) := by
  have h1 := h.E; have h2 := h.lt
  exact Un.congr (show Un₁ fun P q => (∀ x y, (S P q).lt x y → (S P q).E x ∧ (S P q).E y) ∧ (∀ x, ¬ (S P q).lt x x) ∧ (∀ x y z, (S P q).lt x y → (S P q).lt y z → (S P q).lt x z) ∧
    ∀ x y, (S P q).E x → (S P q).E y → x = y ∨ (S P q).lt x y ∨ (S P q).lt y x by un) fun d => ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
theorem u3_laws (h : U3 S) : Un₁ fun P q => Lw (S P q) := by
  have pt := u3_PT h; have LL := u3_LL h.lt; have LE := u3_LE h.lt
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact Un.congr (show Un₁ fun P q => (∀ x l, (S P q).R1 x l → (S P q).E x ∧ PT (S P q) l ∧ Pat.LL (S P q).lt (Ops.sg x) l) ∧ (∀ x y, (S P q).R2 x y → (S P q).E x ∧ (S P q).E y ∧ (S P q).lt x y) ∧
    (∀ x l t, (S P q).R1 x t → PT (S P q) l → Pat.LL (S P q).lt (Ops.sg x) l → Pat.LE (S P q).lt l t → (S P q).R1 x l) ∧ (∀ x y, (S P q).R2 x y → (S P q).R1 x (Ops.sg y)) ∧
    (∀ x y l, (S P q).R1 x (Ops.sg y) → (S P q).R1 y l → (S P q).R1 x l) ∧ (∀ x y z, (S P q).R2 x y → (S P q).R2 y z → (S P q).R2 x z) ∧
    ∀ x y z, (S P q).R2 x z → (S P q).R1 y (Ops.sg z) → (S P q).lt x y → (S P q).R2 x y by un)
    fun d => ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
theorem u3_gd (h : U3 S) : Un₁ fun P q => GdM (S P q) := by
  have a := u3_laws h; have b := u3_lin h; have pt := u3_PT h; have LL := u3_LL h.lt
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact Un.congr (show Un₁ fun P q => Lw (S P q) ∧ LinS (S P q) ∧ (∀ c, (S P q).G c → (S P q).E c) ∧ (∀ c l, (S P q).G c → PT (S P q) l → Pat.LL (S P q).lt (Ops.sg c) l → (S P q).R1 c l) ∧
    ∀ c g, (S P q).G g → (S P q).R1 c (Ops.sg g) → (S P q).G c by un) fun d => ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
theorem u3_g3 (h : U3 S) : Un₁ fun P q => G3 (S P q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold G3; un
theorem u3_fre (h : U3 S) : Un₁ fun P q => Fre (S P q) := by
  have h1 := h.E; have b := un_below
  unfold Fre; un
theorem u3_sub (h : U3 A) (h' : U3 B) : Un₁ fun P q => SubM (A P q) (B P q) := by
  have pt := u3_PT h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  exact Un.congr (show Un₁ fun P q => (∀ x, (A P q).E x → (B P q).E x) ∧ (∀ x y, (A P q).E y → ((B P q).lt x y ↔ (A P q).lt x y)) ∧ (∀ x l, (A P q).E x → PT (A P q) l → ((B P q).R1 x l ↔ (A P q).R1 x l)) ∧
    (∀ x y, (A P q).E y → ((B P q).R2 x y ↔ (A P q).R2 x y)) ∧ (∀ x, (A P q).E x → ((B P q).G x ↔ (A P q).G x)) ∧ ∀ x l, (A P q).E x → ¬ (A P q).G x → (B P q).R1 x l → PT (A P q) l by un)
    fun d => ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
theorem U3.rs (h : U3 S) (hv : Ut₁ v) : U3 fun P q => rs (S P q) (v P q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold QiOutside.rs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> un

/-! ### 4. Runs -/

section run
variable (hN : U3 N) (hV : Ut₂ V) (hE : Ut₂ E)
include hN hV

/-- Stage n of V, with the index pr q n. -/
theorem U3.stage : U3 fun P z => stS (N P (pa z)) (V P (pa z) (pb z)) := by
  have a := ut_pa; have b := ut_pb
  exact (hN.comp a).st (by un)
theorem U3.stage' {f : ∀ P : Pt, Num P.M → Num P.M} (hf : Ut₁ f) {g : ∀ P : Pt, Num P.M → Num P.M} (hg : Ut₁ g) : U3 fun P z => stS (N P (f P z)) (V P (f P z) (g P z)) :=
  (hN.comp hf).st (by un)

theorem U3.fr : U3 fun P q => frS (N P q) (V P q) := by
  have a := ut_pr
  have s := hN.stage hV
  obtain ⟨h1, h2, h3, h4, -⟩ := s
  have h5 := hN.G
  have k1 : Un₂ fun P q x => ∃ n, (stS (N P (pa (Ops.pr q n))) (V P (pa (Ops.pr q n)) (pb (Ops.pr q n)))).E x := .ex (.rel₂ h1 (.fn₂ a (Ut.last _).wk.wk (Ut.last _)) (Ut.last _).wk)
  have k2 : Un₃ fun P q x y => ∃ n, (stS (N P (pa (Ops.pr q n))) (V P (pa (Ops.pr q n)) (pb (Ops.pr q n)))).lt x y := .ex (.rel₃ h2 (.fn₂ a (Ut.last _).wk.wk.wk (Ut.last _)) (Ut.last _).wk.wk (Ut.last _).wk)
  have k3 : Un₃ fun P q x y => ∃ n, (stS (N P (pa (Ops.pr q n))) (V P (pa (Ops.pr q n)) (pb (Ops.pr q n)))).R1 x y := .ex (.rel₃ h3 (.fn₂ a (Ut.last _).wk.wk.wk (Ut.last _)) (Ut.last _).wk.wk (Ut.last _).wk)
  have k4 : Un₃ fun P q x y => ∃ n, (stS (N P (pa (Ops.pr q n))) (V P (pa (Ops.pr q n)) (pb (Ops.pr q n)))).R2 x y := .ex (.rel₃ h4 (.fn₂ a (Ut.last _).wk.wk.wk (Ut.last _)) (Ut.last _).wk.wk (Ut.last _).wk)
  simp only [pa_pr, pb_pr] at k1 k2 k3 k4
  exact ⟨k1, k2, k3, k4, h5⟩

theorem u3_okn : Un₂ fun P q n => Okn (N P q) (V P q) n := by
  have a := ut_pa; have b := ut_pb; have c := ut_pr; have l := un_le
  have s := u3_sta (hN.comp a) (show Ut₁ fun P z => V P (pa z) (pb z) by un)
  -- index pr (pr q n) j
  have k := Un₁.two (R := fun P w j => HisM (stS (N P (pa w)) (V P (pa w) (pb w))) (stS (N P (pa w)) (V P (pa w) j)).E)
    (u3_his (hN.stage' hV (f := fun P z => pa (pa z)) (by un) (g := fun P z => pb (pa z)) (by un)) (hN.stage' hV (f := fun P z => pa (pa z)) (by un) (g := fun P z => pb z) b))
  refine Un₁.two ?_
  unfold Okn
  exact .and s (.all (.imp (.rel₂ l (Ut.last _) (.fn₁ b (Ut.last _).wk)) k))

theorem u3_mv : Un₃ fun P q n t => Mv (N P q) (fun j => stS (N P q) (V P q j)) n t := by
  have a := ut_pa; have b := ut_pb; have l := un_le
  have s := hN.stage hV; have n := hN.comp a
  have k := Un₂.two (R := fun P w j t => Mu' (N P (pa w)) (stS (N P (pa w)) (V P (pa w) j)) (stS (N P (pa w)) (V P (pa w) (pb w))) t)
    (u3_Mu (n.comp a) (hN.stage' hV (f := fun P z => pa (pa z)) (by un) (g := fun P z => pb z) b) (hN.stage' hV (f := fun P z => pa (pa z)) (by un) (g := fun P z => pb (pa z)) (by un)))
  refine Un₂.two ?_
  unfold Mv
  exact .and (u3_Cm n s) (.or (u3_Md1 s) (.or (u3_Md2 s) (.or (.ex (.and (.rel₂ l (Ut.last _) (.fn₁ b (Ut.last _).wk.wk)) (.rel₃ k (Ut.last _).wk.wk (Ut.last _) (Ut.last _).wk))) (u3_Mv' n s))))

/-- One step, without functions; the order of the stage is linear. -/
def StU {M : Str} [Tru M] [Th0 M] (N : Sr (Num M)) (V : Num M → Num M) (t n : Num M) : Prop :=
  LinS (stS N (V n)) ∧ ((Mv N (fun j => stS N (V j)) n t ∧ ∃ τ Q, Cmp t τ ∧ Fr (stS N (V n)) (Ops.cp 0 (V n)) τ ∧ TR (stS N (V n)) τ Q ∧ StaM N (V (succ n)) ∧
    stS N (V (succ n)) = Ins (stS N (V n)) Q) ∨ (¬ Mv N (fun j => stS N (V j)) n t ∧ V (succ n) = V n))
omit hN hV in
theorem stu_iff {M : Str} [Tru M] [Th0 M] {N : Sr (Num M)} {V : Num M → Num M} {t n : Num M} : StU N V t n ↔ LinS (stS N (V n)) ∧ Stp N V t n := by
  refine and_congr_right fun hL => or_congr (and_congr_right fun hm => exists_congr fun τ => exists_congr fun Q => and_congr_right fun c => and_congr_right fun _ => and_congr ?_ Iff.rfl) Iff.rfl
  refine TR_iff fun i j hij hj e => ?_
  rw [c.2.1] at hj e
  exact hL.irr _ (e ▸ hm.1.2.2.1 i j hij hj)

theorem u3_stu : Un₃ fun P q n t => StU (N P q) (V P q) t n := by
  have a := ut_pa; have b := ut_pb; have c := ut_pr; have s' := ut_succ
  have s := hN.stage hV; have n := hN.comp a
  have m := u3_mv hN hV
  have cm := un_cmp; have fr := u3_Fr s; have tr := u3_TR s; have li := u3_lin s
  have st := u3_sta n (show Ut₁ fun P z => V P (pa z) (succ (pb z)) by un)
  have eq := Un₁.two (R := fun P w Q => stS (N P (pa w)) (V P (pa w) (succ (pb w))) = Ins (stS (N P (pa w)) (V P (pa w) (pb w))) Q)
    (u3_eq (hN.stage' hV (f := fun P z => pa (pa z)) (by un) (g := fun P z => succ (pb (pa z))) (by un))
      ((hN.stage' hV (f := fun P z => pa (pa z)) (by un) (g := fun P z => pb (pa z)) (by un)).ins (V := fun P z => pb z) b))
  have m' : Un₂ fun P z t => Mv (N P (pa z)) (fun j => stS (N P (pa z)) (V P (pa z) j)) (pb z) t := .rel₃ m (.fn₁ a (Ut.last _).wk) (.fn₁ b (Ut.last _).wk) (Ut.last _)
  refine Un₂.two ?_
  unfold StU
  have u : Un₂ fun P z t => V P (pa z) (succ (pb z)) = V P (pa z) (pb z) := by un
  have c0 := ut_cp 0
  have fr' : Un₂ fun P z τ => Fr (stS (N P (pa z)) (V P (pa z) (pb z))) (Ops.cp 0 (V P (pa z) (pb z))) τ := .rel₃ fr (Ut.last _).wk (by un) (Ut.last _)
  exact .and li.wk (.or (.and m' (.ex (.ex (.and (.rel₂ cm (Ut.last _).wk.wk (Ut.last _).wk) (.and (.rel₂ fr' (Ut.last _).wk.wk.wk (Ut.last _).wk)
    (.and (.rel₃ tr (Ut.last _).wk.wk.wk (Ut.last _).wk (Ut.last _)) (.and st.wk.wk.wk (.rel₂ eq (Ut.last _).wk.wk.wk (Ut.last _))))))))) (.and m'.not u))

include hE in
/-- **"V with the enumeration E is a run over N" is uniformly definable.** -/
theorem u3_run (hW : Ut₁ W) (hd : ∀ P q, DnS (N P q)) : Un₁ fun P q => Run (N P q) (W P q) (V P q) ∧ EnE (N P q) (V P q) (E P q) := by
  have g := u3_gd hN; have o := u3_okn hN hV; have st := u3_stu hN hV; have cm := un_cmp; have b := un_below
  refine Un.congr (show Un₁ fun P q => GdM (N P q) ∧ V P q (zero P.M) = W P q ∧ (∀ n, Okn (N P q) (V P q) n) ∧ (∀ t m, ∃ n, below m n ∧ Cmp t (E P q n)) ∧ ∀ n, StU (N P q) (V P q) (E P q n) n by un) fun d => ?_
  have dV : Dt₁ (V d.1 d.2) := Dn₃.at (hV.dn d.1) d.2
  have dE : Dt₁ (E d.1 d.2) := Dn₃.at (hE.dn d.1) d.2
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨hd _ _, h1, dV, h2, h3, _, dE, h4, fun n => (stu_iff.1 (h5 n)).2⟩, dE, h4, fun n => (stu_iff.1 (h5 n)).2⟩,
    fun ⟨r, _, h4, h5⟩ => ⟨r.gd, r.z, r.ok, h4, fun n => stu_iff.2 ⟨(r.inv n).lin, h5 n⟩⟩⟩
end run

#print axioms U3.fr
#print axioms u3_run
end QiOutside
