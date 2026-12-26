import SatM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The questions of the chain** as questions `Ask`: `Q0` (N itself is in the class), `Q1` (some N' realizes (W, D) above N), `QL` (V₀ is illegal over some N'), `Q3` (V₀ is illegal over N);
and the relations between two coded models that are needed, as `Qs` too. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds.RealSubmodel (Family model)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- G is uniformly definable and does not depend on the set of the point. -/
structure Qs.Ok (G : Qs) : Prop where
  u : G.U
  c : ∀ (P : Pt) (Z' : Real P.M), G P = G ⟨P.M, P.T, P.H, Z'⟩

def Q0 : Qs := fun P N S V E p q => S = N
def QB : Qs := fun P N S V E p q => SubM N S
def QR : Qs := fun P N S V E p q => (Tw (pa (pb q)) ∧ ∀ x, Pm (pa (pb q)) x → N.E x) ∧ ∃ τ, Rl S (pa (pb q)) (fv τ) ∧ ∀ x, nw (pa (pb q)) x → (∀ y, N.E y → S.lt y (fv τ x)) ∧ (Ops.mem x (pb (pb q)) → S.G (fv τ x))
def QL : Qs := fun P N S V E p q => (∀ x, Pm (pb q) x → N.E x) ∧ (¬ S.E (Ops.cp 0 (pb q)) ∧ ∀ x, nw (pb q) x → ¬ S.E x) ∧ GdM S ∧ IlW S (pb q) V E p
def QI : Qs := fun P N S V E p q => IlW N (pb q) V E p
def Q3 : Qs := fun P N S V E p q => S = N ∧ IlW N (pb q) V E p
/-- The data coded with S are certificates of S. -/
def QM : Qs := fun P N S V E p q => MdA S V E p

theorem q0 : Q0.Ok := ⟨fun hN hS _ _ _ => u3_eq hS hN, fun _ _ => rfl⟩
theorem qS : QB.Ok := ⟨fun hN hS _ _ _ => u3_sub hN hS, fun _ _ => rfl⟩
theorem qR : QR.Ok := ⟨fun {N S _ _ _} hN hS _ _ _ => by
  have a := ut_pa; have b := ut_pb; have r := u3_rl hS; have m := un_me; have nw' := un_nw; have f := ut_fv; have n1 := hN.E; have s2 := hS.lt; have s5 := hS.G
  have k : ∀ {R : ∀ P : Pt, Num P.M → Num P.M → Num P.M → Prop}, Un₃ R → Un₁ fun P q => ∃ τ, R P q (pa (pb q)) τ ∧ ∀ x, nw (pa (pb q)) x → (∀ y, (N P q).E y → (S P q).lt y (fv τ x)) ∧ (Ops.mem x (pb (pb q)) → (S P q).G (fv τ x)) := by
    intro R h; un
  have pm := un_pm; have tw := un_tw
  exact .and (show Un₁ fun P q => Tw (pa (pb q)) ∧ ∀ x, Pm (pa (pb q)) x → (N P q).E x by un) (k r), fun _ _ => rfl⟩
theorem qI : QI.Ok := ⟨fun hN _ hV hE hp => u3_ilw hN ut_pb hV hE hp hN.dn, fun _ _ => rfl⟩
theorem q3 : Q3.Ok := ⟨fun hN hS hV hE hp => .and (u3_eq hS hN) (u3_ilw hN ut_pb hV hE hp hN.dn), fun _ _ => rfl⟩
theorem q2 : QL.Ok := ⟨fun {N S _ _ _} hN hS hV hE hp => by
  have b := ut_pb; have c := ut_cp 0; have n := un_nw; have s1 := hS.E
  have n1 := hN.E; have pm := un_pm
  exact .and (show Un₁ fun P q => ∀ x, Pm (pb q) x → (N P q).E x by un) <| .and (show Un₁ fun P q => ¬ (S P q).E (Ops.cp 0 (pb q)) ∧ ∀ x, nw (pb q) x → ¬ (S P q).E x by un) (.and (u3_gd hS) (u3_ilw hS b hV hE hp hS.dn)), fun _ _ => rfl⟩
theorem qM : QM.Ok := ⟨fun _ hS hV hE hp => u3_mda hS hV hE hp, fun _ _ => rfl⟩

section
variable {M : Str} [T : Tru M] [H : Th0 M] {B N : Sr (Num M)} {X W D V₀ : Num M}

theorem no3 : ∃ (V E : Num M → Num M) (p : Num M → Prop), Dt₁ V ∧ Dt₁ E ∧ Dn₁ p := by
  have i : Dt₁ fun x : Num M => x := Dt.last (Cx.nil M)
  exact ⟨_, _, fun x => x = x, i, i, by dn⟩
theorem pt_ex' (M : Str) [T : Tru M] [H : Th0 M] : Nonempty (Real M) := M.nonempty Z2BM4.DiagramFormula.S

theorem ask0 : Ask M Q0 B N (Ops.pr X W) ↔ KlM B X N := by
  obtain ⟨Z⟩ := pt_ex' M
  constructor
  · rintro ⟨N', k, -, _, _, _, -, -, -, e⟩
    have e : N' = N := e Z
    rw [pa_pr] at k; exact e ▸ k
  · intro k
    obtain ⟨V, E, p, a, b, c⟩ := no3 (M := M)
    exact ⟨N, by rwa [pa_pr], SubM.self k.mod.gd.laws, V, E, p, a, b, c, fun _ => rfl⟩

theorem rz_iff (hT : Tw W) {N' : Sr (Num M)} : (∃ f, Rz N N' W D f) ↔ ∃ τ, Rl N' W (fv τ) ∧ ∀ x, nw W x → (∀ y, N.E y → N'.lt y (fv τ x)) ∧ (Ops.mem x D → N'.G (fv τ x)) := by
  constructor
  · rintro ⟨f, df, rf, h⟩
    obtain ⟨τ, e1, e2⟩ := num_ex df (Ops.cp 1 W)
    exact ⟨τ, (rf.congr hT df (dt_fv₁ _) e1 e2).1, fun x hx => by rw [e1 x hx]; exact h x hx⟩
  · rintro ⟨τ, a, b⟩; exact ⟨_, dt_fv₁ τ, a, b⟩
theorem qR_iff {N' : Sr (Num M)} {Z : Real M} {V E p} : QR ⟨M, T, H, Z⟩ N N' V E p (Ops.pr X (Ops.pr W D)) ↔ (Tw W ∧ ∀ x, Pm W x → N.E x) ∧ ∃ f, Rz N N' W D f := by
  unfold QR; simp only [pa_pr, pb_pr]
  exact and_congr_right fun h => (rz_iff h.1).symm
theorem ask1 : Ask M QR B N (Ops.pr X (Ops.pr W D)) ↔ ∃ N', KlM B X N' ∧ SubM N N' ∧ (Tw W ∧ ∀ x, Pm W x → N.E x) ∧ ∃ f, Rz N N' W D f := by
  obtain ⟨Z⟩ := pt_ex' M
  constructor
  · rintro ⟨N', k, s, _, _, _, -, -, -, e⟩
    rw [pa_pr] at k; exact ⟨N', k, s, qR_iff.1 (e Z)⟩
  · rintro ⟨N', k, s, e⟩
    obtain ⟨V, E, p, a, b, c⟩ := no3 (M := M)
    exact ⟨N', by rwa [pa_pr], s, V, E, p, a, b, c, fun _ => qR_iff.2 e⟩
theorem ask2 : Ask M QL B N (Ops.pr X V₀) ↔ ∃ N', KlM B X N' ∧ SubM N N' ∧ (∀ x, Pm V₀ x → N.E x) ∧ ¬ N'.E (Ops.cp 0 V₀) ∧ (∀ x, nw V₀ x → ¬ N'.E x) ∧ ¬ LegM N' V₀ := by
  obtain ⟨Z⟩ := pt_ex' M
  constructor
  · rintro ⟨N', k, s, _, _, _, -, -, dp, e⟩
    have e := e Z
    unfold QL at e; simp only [pb_pr] at e
    rw [pa_pr] at k; exact ⟨N', k, s, e.1, e.2.1.1, e.2.1.2, e.2.2.2.not dp⟩
  · rintro ⟨N', k, s, e0, e1, e2, e3⟩
    obtain ⟨V, E, p, a, b, c, i⟩ := IlW.of e3
    exact ⟨N', by rwa [pa_pr], s, V, E, p, a, b, c, fun _ => by unfold QL; simp only [pb_pr]; exact ⟨e0, ⟨e1, e2⟩, k.mod.gd, i⟩⟩
theorem ask3 (h : KlM B X N) : Ask M Q3 B N (Ops.pr X V₀) ↔ ¬ LegM N V₀ := by
  obtain ⟨Z⟩ := pt_ex' M
  constructor
  · rintro ⟨N', k, s, _, _, _, -, -, dp, e⟩
    have e := (e Z).2
    rw [pb_pr] at e; exact e.not dp
  · intro e
    obtain ⟨V, E, p, a, b, c, i⟩ := IlW.of e
    exact ⟨N, by rwa [pa_pr], SubM.self h.mod.gd.laws, V, E, p, a, b, c, fun _ => ⟨rfl, by rw [pb_pr]; exact i⟩⟩
end

/-! ### Absoluteness -/

section
variable {M : Str} {A U : Family M} [TA : Tru (model A)] [HA : Th0 (model A)] [TU : Tru (model U)] [HU : Th0 (model U)]

omit TA HA TU HU in
theorem mem_same (X : Real (model A)) (X' : Real (model U)) (h : X.1 = X'.1) : (fun x : Num (model A) => member x X) = fun x : Num (model A) => member (M := model U) x X' :=
  funext fun x => congrArg (member (M := M) x) h
/-- A uniformly definable relation of two coded structures is absolute. -/
theorem qs_abs (sub : ∀ X, A.belongs X → U.belongs X) {G : Qs} (h : G.Ok) (X Y : Real (model A)) (X' Y' : Real (model U)) (hX : X.1 = X'.1) (hY : Y.1 = Y'.1) (q : Num M) :
    G ⟨model A, TA, HA, Y⟩ (dS (member · X)) (dS (member · Y)) (dF 7 (member · Y)) (dF 8 (member · Y)) (dP 10 (member · Y)) q ↔
      G ⟨model U, TU, HU, Y'⟩ (dS (member · X')) (dS (member · Y')) (dF 7 (member · Y')) (dF 8 (member · Y')) (dP 10 (member · Y')) q := by
  obtain ⟨Z, h1, h2⟩ := jn_ex X Y
  have z0 := un_pj un_Z false; have z1 := un_pj un_Z true
  have k := un_abs (A := A) (U := U) (h.u (u3_dS z0) (u3_dS z1) (u3_dF z1 7) (u3_dF z1 8) (u3_dP z1 10)) Z ⟨Z.1, sub _ Z.2⟩ rfl q
  dsimp only at k
  have h1' : pj (M := model U) false (fun x => member x (⟨Z.1, sub _ Z.2⟩ : Real (model U))) = (member · X') := h1.trans (mem_same X X' hX)
  have h2' : pj (M := model U) true (fun x => member x (⟨Z.1, sub _ Z.2⟩ : Real (model U))) = (member · Y') := h2.trans (mem_same Y Y' hY)
  rw [h1, h2, h1', h2', h.c _ Y, h.c ⟨model U, TU, HU, _⟩ Y'] at k
  exact k
/-- The same for the questions. -/
theorem ask_same (sub : ∀ X, A.belongs X → U.belongs X) (s : Chains.Same 2 A U) {G : Qs} (h : G.Ok) (X Y : Real (model A)) (X' Y' : Real (model U)) (hX : X.1 = X'.1) (hY : Y.1 = Y'.1) (q : Num M) :
    Ask (model A) G (dS (member · Y)) (dS (member · X)) q ↔ Ask (model U) G (dS (member · Y')) (dS (member · X')) q := by
  obtain ⟨Z, h1, h2⟩ := jn_ex X Y
  have k := kl_same s h.u h.c Z ⟨Z.1, sub _ Z.2⟩ rfl q
  have h1' : pj (M := model U) false (fun x => member x (⟨Z.1, sub _ Z.2⟩ : Real (model U))) = (member · X') := h1.trans (mem_same X X' hX)
  have h2' : pj (M := model U) true (fun x => member x (⟨Z.1, sub _ Z.2⟩ : Real (model U))) = (member · Y') := h2.trans (mem_same Y Y' hY)
  rw [h1, h2, h1', h2'] at k
  exact k
end

/-! ### The arithmetic of coded models is that of M -/
section
variable {M : Str} (A : Family M)
theorem pr_ab (x y : Num M) : Ops.pr (α := Num (model A)) x y = Ops.pr (α := Num M) x y := sf₂_model A _ _ _
theorem mem_ab (x y : Num M) : Ops.mem (α := Num (model A)) x y ↔ Ops.mem (α := Num M) x y := sr_model A _ _
theorem en_ab (x : Num M) : en (M := model A) x = sf₁ M (fun n => n.unpair.1) x := sf₁_model A _ _
theorem pa_ab (x : Num M) : pa (M := model A) x = pa (M := M) x := sf₁_model A _ _
theorem pb_ab (x : Num M) : pb (M := model A) x = pb (M := M) x := sf₁_model A _ _
theorem key_ab (k : ℕ) (x : Num M) : key (M := model A) k x = key (M := M) k x := sf₁_model A _ _
theorem kp_ab (i : ℕ) (x y : Num M) : key (M := model A) i (Ops.pr (α := Num (model A)) x y) = key (M := M) i (Ops.pr (α := Num M) x y) :=
  (key_ab A i _).trans (congrArg (key (M := M) i) (pr_ab A x y))
theorem sr_ext' {α : Type} {S S' : Sr α} (h1 : S.E = S'.E) (h2 : S.lt = S'.lt) (h3 : S.R1 = S'.R1) (h4 : S.R2 = S'.R2) (h5 : S.G = S'.G) : S = S' := by
  cases S; cases S'; cases h1; cases h2; cases h3; cases h4; cases h5; rfl
theorem dS_ab (Q : Num M → Prop) : dS (M := model A) Q = dS (M := M) Q :=
  sr_ext' (α := Num M) (funext fun x => congrArg Q (key_ab A _ _)) (funext fun x => funext fun y => congrArg Q (kp_ab A _ x y)) (funext fun x => funext fun y => congrArg Q (kp_ab A _ x y))
    (funext fun x => funext fun y => congrArg Q (kp_ab A _ x y)) (funext fun x => congrArg Q (key_ab A _ _))
theorem dF_ab (i : ℕ) (Q : Num M → Prop) : dF (M := model A) i Q = dF (M := M) i Q :=
  congrArg (lv (M := M)) (funext fun x => funext fun y => congrArg Q (kp_ab A i x y))
theorem dP_ab (i : ℕ) (Q : Num M → Prop) : dP (M := model A) i Q = dP (M := M) i Q := funext fun x => congrArg Q (key_ab A _ _)
end
#print axioms ask1
#print axioms ask2
#print axioms ask3
#print axioms qs_abs
#print axioms ask_same
#print axioms dF_ab
end QiOutside
