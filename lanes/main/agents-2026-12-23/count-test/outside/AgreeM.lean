import CodeM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The questions about models of the class are Σ¹₂.** "There is a model N' of the class (B, X) above N, with three more sets, such that G", G uniformly definable, is `Sg` for one matrix (`kl_sg`);
so coded models that agree in the sense of `Same 2` give the same answers (`kl_same`). With G = "N' = N": to be in the class is absolute; with G = "N' realizes (W, D) above N" and
G = "V₀ is illegal over N'" these are the questions of `ChM.t1` and `ChM.t2`. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds.RealSubmodel (Family model)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ### 1. Models, up to well-foundedness -/

structure MdA {M : Str} [Tru M] [Th0 M] (S : Sr (Num M)) (a b : Num M → Num M) (e : Num M → Prop) : Prop where
  c : GdM S ∧ CtW S a b e
  g3 : G3 S
  fre : Fre S
  r1 : ∀ a b, S.R1 a b → Ref1 S a b
  r2 : ∀ a b, S.R2 a b → Ref2 S a b ∧ Up S a b
theorem MdA.mod {M : Str} [Tru M] [Th0 M] {S : Sr (Num M)} {a b : Num M → Num M} {e : Num M → Prop} (h : MdA S a b e) (hD : DnS S) (w : WfM S) : ModM S :=
  ⟨hD, h.c.1, h.g3, w, h.fre, ⟨a, b, e, h.c.2⟩, h.r1, h.r2⟩
theorem ModM.mda {M : Str} [Tru M] [Th0 M] {S : Sr (Num M)} (h : ModM S) : ∃ a b e, MdA S a b e := by
  obtain ⟨a, b, e, C⟩ := h.cert
  exact ⟨a, b, e, ⟨h.gd, C⟩, h.g3, h.fre, h.r1, h.r2⟩

variable {S N B : ∀ P : Pt, Num P.M → Sr (Num P.M)} {a b : ∀ P : Pt, Num P.M → Num P.M → Num P.M} {e Q : ∀ P : Pt, Num P.M → Num P.M → Prop}
theorem u3_mda (h : U3 S) (ha : Ut₂ a) (hb : Ut₂ b) (he : Un₂ e) : Un₁ fun P q => MdA (S P q) (a P q) (b P q) (e P q) := by
  have c := u3_ctw h ha hb he; have g := u3_g3 h; have f := u3_fre h; have r1 := u3_ref1 h; have r2 := u3_ref2 h; have u := u3_up h
  have h3 := h.R1; have h4 := h.R2
  have k1 : Un₁ fun P q => ∀ a b, (S P q).R1 a b → Ref1 (S P q) a b := by un
  have k2 : Un₁ fun P q => ∀ a b, (S P q).R2 a b → Ref2 (S P q) a b ∧ Up (S P q) a b := by un
  exact Un.congr (.and c (.and g (.and f (.and k1 k2)))) fun d => ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- The least number principle for one set. -/
def Wf1 {M : Str} (S : Sr (Num M)) (p : Num M → Prop) : Prop := (∃ x, S.E x ∧ p x) → ∃ x, S.E x ∧ p x ∧ ∀ y, S.E y → p y → ¬ S.lt y x
theorem u3_wf1 (h : U3 S) (hQ : Un₂ Q) : Un₁ fun P q => Wf1 (S P q) (Q P q) := by
  have h1 := h.E; have h2 := h.lt
  unfold Wf1; un

/-! ### 2. The columns of the set variable -/

theorem ut_pair : Ut₂ fun P => pair (M := P.M) := ⟨.eq (.var 0) (tpair (.var 2) (.var 1)), fun d => Iff.rfl⟩
def pj {M : Str} (b : Bool) (Q : Num M → Prop) (x : Num M) : Prop := Q (pair (tg M b) x)
theorem un_pj (h : Un₂ Q) (b : Bool) : Un₂ fun P q => pj b (Q P q) := by
  have p := ut_pair; have s := ut_succ
  unfold pj
  refine .rel₂ h (Ut.last _).wk (.fn₂ p ?_ (Ut.last _))
  cases b
  · exact .zero _
  · exact .fn₁ s (.zero _)
theorem un_Z : Un₂ fun P _ x => member x P.Z := .mem (Ut.last _)
/-- Two sets as one. -/
theorem jn_ex {M : Str} [Th0 M] (X Y : Real M) : ∃ Z : Real M, pj false (member · Z) = (member · X) ∧ pj true (member · Z) = (member · Y) := by
  obtain ⟨Z, a, b⟩ := join_ex X Y; exact ⟨Z, funext fun x => propext (a x), funext fun x => propext (b x)⟩

/-! ### 3. The questions -/

/-- A property of N, N', two functions, a set, and a number, in each model. -/
abbrev Qs := ∀ P : Pt, Sr (Num P.M) → Sr (Num P.M) → (Num P.M → Num P.M) → (Num P.M → Num P.M) → (Num P.M → Prop) → Num P.M → Prop
/-- It is uniformly definable. -/
def Qs.U (G : Qs) : Prop := ∀ {N S : ∀ P : Pt, Num P.M → Sr (Num P.M)} {a b : ∀ P : Pt, Num P.M → Num P.M → Num P.M} {e : ∀ P : Pt, Num P.M → Num P.M → Prop},
  U3 N → U3 S → Ut₂ a → Ut₂ b → Un₂ e → Un₁ fun P q => G P (N P q) (S P q) (a P q) (b P q) (e P q) q

/-- **The question**: there is a model N' of the class (B, pa q) above N with G. -/
def Ask (M : Str) [T : Tru M] [H : Th0 M] (G : Qs) (B N : Sr (Num M)) (q : Num M) : Prop :=
  ∃ N', KlM B (pa q) N' ∧ SubM N N' ∧ ∃ V E p, Dt₁ V ∧ Dt₁ E ∧ Dn₁ p ∧ ∀ Z : Real M, G ⟨M, T, H, Z⟩ N N' V E p q

/-- The matrix, for the parameter column X (N and B), the witness Y and the test set t. -/
def Mb (G : Qs) (P : Pt) (X Y t : Num P.M → Prop) (q : Num P.M) : Prop :=
  (MdA (dS Y) (dF 5 Y) (dF 6 Y) (dP 9 Y) ∧ Wf1 (dS Y) t) ∧ SubM (dS (pj true X)) (dS Y) ∧ (∀ h, Ops.mem h (pa q) → ∀ g, (dS Y).G g → (dS Y).lt h g → (dS Y).R2 h g) ∧ SubM (dS (pj false X)) (dS Y) ∧
    G P (dS (pj false X)) (dS Y) (dF 7 Y) (dF 8 Y) (dP 10 Y) q
def Mx (G : Qs) (P : Pt) (q : Num P.M) : Prop := Mb G P (pj false (pj false (member · P.Z))) (pj true (pj false (member · P.Z))) (pj true (member · P.Z)) q
theorem un_mx {G : Qs} (hG : G.U) : Un₁ (Mx G) := by
  have z := un_Z
  have z0 := un_pj z false; have x0 := un_pj z0 false
  have n := u3_dS (un_pj x0 false); have b := u3_dS (un_pj x0 true); have y := un_pj z0 true; have p := un_pj z true
  have s := u3_dS y
  have g := hG n s (u3_dF y 7) (u3_dF y 8) (u3_dP y 10)
  have m := u3_mda s (u3_dF y 5) (u3_dF y 6) (u3_dP y 9); have w := u3_wf1 s p
  have pa' := ut_pa; have me := un_me; have s2 := s.lt; have s4 := s.R2; have s5 := s.G
  have rel : Un₁ fun P q => ∀ h, Ops.mem h (pa q) → ∀ g, (dS (pj true (pj false (member · P.Z)))).G g → (dS (pj true (pj false (member · P.Z)))).lt h g → (dS (pj true (pj false (member · P.Z)))).R2 h g := by un
  exact .and (.and m w) (.and (u3_sub b s) (.and rel (.and (u3_sub n s) g)))

theorem c0_pj {M : Str} {W X : Real M} : C0 W X ↔ pj false (member · W) = (member · X) := ⟨fun h => funext fun x => propext (h x), fun h x => Iff.of_eq (congrFun h x)⟩
theorem pj_dn {M : Str} [Tru M] [Th0 M] {Q : Num M → Prop} (h : Dn₁ Q) (b : Bool) : Dn₁ (pj b Q) := by
  obtain ⟨Z, hZ⟩ := h.set
  obtain rfl : (member · Z) = Q := funext fun x => propext (hZ x)
  exact ((un_pj un_Z b).dn ⟨M, ‹_›, ‹_›, Z⟩).at (zero M)

section
variable {M : Str} [T : Tru M] [H : Th0 M] {G : Qs}
theorem mem_dn (Z : Real M) : Dn₁ (member · Z) := (un_Z.dn ⟨M, T, H, Z⟩).at (zero M)
theorem dS_dn {Q : Num M → Prop} (h : Dn₁ Q) : DnS (dS Q) := by
  obtain ⟨Z, hZ⟩ := h.set
  obtain rfl : (member · Z) = Q := funext fun x => propext (hZ x)
  exact (u3_dS un_Z).dn ⟨M, T, H, Z⟩ (zero M)
theorem dF_dn {Q : Num M → Prop} (h : Dn₁ Q) (k : ℕ) : Dt₁ (dF k Q) := by
  obtain ⟨Z, hZ⟩ := h.set
  obtain rfl : (member · Z) = Q := funext fun x => propext (hZ x)
  exact Dn₃.at ((u3_dF un_Z k).dn ⟨M, T, H, Z⟩) (zero M)
theorem dP_dn {Q : Num M → Prop} (h : Dn₁ Q) (k : ℕ) : Dn₁ (dP k Q) := by
  obtain ⟨Z, hZ⟩ := h.set
  obtain rfl : (member · Z) = Q := funext fun x => propext (hZ x)
  exact ((u3_dP un_Z k).dn ⟨M, T, H, Z⟩).at (zero M)

/-- **The question is Σ¹₂.** G does not depend on the set of the point. -/
theorem kl_sg (hc : ∀ (P : Pt) (Z' : Real P.M), G P = G ⟨P.M, P.T, P.H, Z'⟩) (X : Real M) (q : Num M) :
    Sg M (Mx G) X q ↔ Ask M G (dS (pj true (member · X))) (dS (pj false (member · X))) q := by
  constructor
  · rintro ⟨W, h1, h2⟩
    rw [c0_pj] at h1
    have dY := pj_dn (mem_dn W) true
    have all : ∀ p : Num M → Prop, Dn₁ p → Mb G ⟨M, T, H, W⟩ (member · X) (pj true (member · W)) p q := fun p dp => by
      obtain ⟨Xp, hp⟩ := dp.set
      obtain ⟨Z, z1, z2⟩ := jn_ex W Xp
      have k := h2 Z (c0_pj.2 z1)
      unfold Mx at k
      rw [z1, z2, h1, show (member · Xp) = p from funext fun x => propext (hp x)] at k
      unfold Mb at k ⊢
      rw [hc _ W] at k
      exact k
    have k := all _ (mem_dn W)
    refine ⟨_, ⟨k.1.1.mod (dS_dn dY) fun p dp e => (all p dp).1.2 e, k.2.1, k.2.2.1⟩, k.2.2.2.1, _, _, _, dF_dn dY 7, dF_dn dY 8, dP_dn dY 10, fun Z => ?_⟩
    have g := k.2.2.2.2
    rw [hc _ Z] at g; exact g
  · rintro ⟨N', h, hs, V, E, p, dV, dE, dp, g⟩
    obtain ⟨a, b, e, md⟩ := h.mod.mda
    have C := md.c.2
    obtain ⟨Y, y1, y2, y3⟩ := code_ex h.mod.dN (f := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then V else E) (p := fun i => if i = 0 then e else p)
      (fun i => by split_ifs <;> [exact C.da; exact C.db; exact dV; exact dE]) fun i => by split_ifs <;> [exact C.de; exact dp]
    have f5 := y2 0 (by decide); have f6 := y2 1 (by decide); have f7 := y2 2 (by decide); have f8 := y2 3 (by decide); have p9 := y3 0 (by decide); have p10 := y3 1 (by decide)
    simp only [Nat.add_zero, Nat.reduceAdd, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff] at f5 f6 f7 f8 p9 p10
    obtain ⟨W, w1, w2⟩ := jn_ex X Y
    refine ⟨W, c0_pj.2 w1, fun Z hZ => ?_⟩
    rw [c0_pj] at hZ
    unfold Mx Mb; dsimp only
    rw [hZ, w1, w2, y1, f5, f6, f7, f8, p9, p10]
    exact ⟨⟨md, h.mod.wf _ (pj_dn (mem_dn Z) true)⟩, h.sub, h.rel, hs, g Z⟩
end

/-- **Models that agree on Σ¹₂ formulas give the same answer**, when N and B are sets of the smaller one. -/
theorem kl_same {M : Str} {A U : Family M} [Tru (model A)] [Th0 (model A)] [Tru (model U)] [Th0 (model U)] (s : Chains.Same 2 A U) {G : Qs} (hG : G.U)
    (hc : ∀ (P : Pt) (Z' : Real P.M), G P = G ⟨P.M, P.T, P.H, Z'⟩) (X : Real (model A)) (X' : Real (model U)) (h : X.1 = X'.1) (q : Num M) :
    Ask (model A) G (dS (pj true (member · X))) (dS (pj false (member · X))) q ↔ Ask (model U) G (dS (pj true (member · X'))) (dS (pj false (member · X'))) q :=
  (kl_sg hc X q).symm.trans ((sig₂ s (un_mx hG) X X' h q).trans (kl_sg hc X' q))

#print axioms kl_sg
#print axioms kl_same
end QiOutside
