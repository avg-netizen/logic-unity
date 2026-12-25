import LogicUnity.CrossRepo.RoadCompensOneValue

/-!
# Coverings and the order of the values

The rest of the induction on the length `m` of chains.

* `wf_step`: a covering `φ` from one world to another gives `V x ≤ V' (φ x)`.
* `den`: if `V q ≤ V' z`, then `V'` takes the value `V q` at a point `≤ z`.
* `cov_step`: from these, `hat V (w c) ≤ hat V' (w c')` gives a covering of the reach of `c` by the reach of `c'`.
* `all`: all statements, for every `m`.
-/

namespace LogicUnity.CrossRepo.RoadCompensOne

open Ordinal Classical OriginalProblems.Patterns
open Wilken2021 (theta theta_principal Omega_le_theta theta_lt_theta theta_lt_of_lt theta_zero lt_theta T Hull)
open ConeWilkenCompare (Frame Param)
open RnWilken2007SkolemHull (lh1)

local notation "Prn" => DotBuchholzWilken.Principal

variable {F : Frame} {N m j i k : ℕ} {R : Rows} {Λ : O} {a b c c' s x x₀ y z p q r d v : O} {g g' h h' f φ : O → O} {U : Finset O}

/-- The covering statement: `φ` is a covering of the part of `U` from `a` to the end of its reach. -/
def Pwf (F : Frame) (N : ℕ) (R : Rows) (Λ : O) (m : ℕ) : Prop :=
  ∀ j c g c' g', Wd F N R Λ m j c g → Wd F N R Λ m j c' g' → Prn c → Prn c' → ∀ U, Mn R U → c ∈ U → ∀ a ∈ U, Prn a →
    c ≤ a → a ≤ lh1 R c → ∀ φ : O → O, Gd (fun p => p ∈ U ∧ p ≤ lh1 R a) φ →
    (∀ p ∈ U, Prn p → p ≤ lh1 R a → φ p ≤ lh1 R c') → φ c = c' →
    (∀ p ∈ U, Prn p → p < a → V F N R m j c g p ≤ V F N R m j c' g' (φ p)) →
    (∀ r ∈ U, Prn r → a ≤ r → r ≤ lh1 R a → hat φ (w R r) ≤ w R (φ r)) →
    ∀ x ∈ U, Prn x → x ≤ lh1 R a → V F N R m j c g x ≤ V F N R m j c' g' (φ x)

structure All (F : Frame) (N : ℕ) (R : Rows) (Λ : O) (m : ℕ) : Prop where
  fine : Pfine F N R Λ m
  gd : Pgd F N R Λ m
  gg : Pgg F N R Λ m
  mem : Pmem F N R Λ m
  wf : Pwf F N R Λ m
  cov : Pcov F N R Λ m

/-! ### The values of a world -/

/-- The values are letters in the right order, and what is known for `x > c`. -/
structure St (F : Frame) (N : ℕ) (R : Rows) (Λ : O) (m j : ℕ) (c : O) (g : O → O) : Prop where
  fn : ∀ x, Prn x → Dm R Λ c x → Fn F N j (V F N R m j c g x)
  mo : ∀ p x, Prn p → Prn x → Dm R Λ c x → p < x → V F N R m j c g p < V F N R m j c g x
  inf : ∀ k, m = k + 1 → ∀ x, Prn x → Dm R Λ c x → c < x → ∀ U, Mn R U → (c = 0 ∨ c ∈ U) → x ∈ U → Inf F N R k j c g x U

theorem st (B : Bs R Λ) (IH : ∀ k, m = k + 1 → All F N R Λ k) (W : Wd F N R Λ m j c g) : St F N R Λ m j c g := by
  cases m with
  | succ m =>
    have A := IH m rfl
    have S := step B A.fine A.gd A.gg A.cov W
    refine ⟨fun x px dx => (S x px dx).1, fun p x pp px dx l => (S x px dx).2.1 p l pp, fun k e x px dx cx => ?_⟩
    obtain rfl : m = k := by omega
    exact (S x px dx).2.2 cx
  | zero =>
    have hj : j < N := by have := W.lev; omega
    have nc : ∀ x, Prn x → Dm R Λ c x → x ≤ c ∧ 1 ≤ j := fun x px dx => by
      have xc : x ≤ c := not_lt.1 fun l => by obtain ⟨k, e, -⟩ := W.cap' px l dx; omega
      refine ⟨xc, ?_⟩
      rcases W.cc with h | h
      · rw [h] at xc; exact absurd px.1 xc.not_gt
      · exact h.2.2
    refine ⟨fun x px dx => ?_, fun p x pp px dx l => ?_, fun k e => by omega⟩
    · obtain ⟨xc, j1⟩ := nc x px dx
      rcases xc.lt_or_eq with xc | rfl
      · rw [V_low xc]; exact fn_theta hj (theta_small hj j1 (W.lt x px xc).le)
      · rw [V_mid]; exact fn_theta hj (theta_small hj j1 le_rfl)
    · obtain ⟨xc, j1⟩ := nc x px dx
      rcases xc.lt_or_eq with xc | rfl
      · rw [V_low xc, V_low (l.trans xc)]
        exact theta_low hj j1 (W.lt p pp (l.trans xc)) (W.lt x px xc).le (W.gd.lt p x pp px (l.trans xc) xc l)
      · rw [V_mid, V_low l]; exact theta_low hj j1 (W.lt p pp l) le_rfl (W.lt p pp l)

lemma St.gd (S : St F N R Λ m j c g) : Gd (Dm R Λ c) (V F N R m j c g) :=
  ⟨fun p pp dp => (S.fn p pp dp).pr, fun p q pp pq _ dq l => S.mo p q pp pq dq l⟩

lemma St.child (S : St F N R Λ (m + 1) j c g) (W : Wd F N R Λ (m + 1) j c g) (px : Prn x) (cx : c < x) (dx : Dm R Λ c x) :
    Wd F N R Λ m (j + 1) x (V F N R (m + 1) j c g) :=
  W.child px cx dx (fun p l pp => S.fn p pp (Wd.dm_down dx l.le)) (S.gd.mono fun p _ l => Wd.dm_down dx (le_of_lt l))

/-- The class of `x` as a value: its letters come from points of `U`. -/
lemma ls_dm (B : Bs R Λ) (hU : Mn R U) (xU : x ∈ U) (px : Prn x) (xl : x < Λ) : Ls (fun p => p ∈ U ∧ Dm R Λ x p) (w R x) :=
  (ls_w B hU xU px xl).mono fun _ _ _ h => ⟨h.1, h.2.trans_lt (B.bd x px xl).2, .inr h.2⟩

lemma dm_w (B : Bs R Λ) (px : Prn x) (xl : x < Λ) : Ls (Dm R Λ x) (w R x) := ls_of_le fun _ _ hp =>
  ⟨(hp.trans (B.w_le px xl)).trans_lt (B.bd x px xl).2, .inr (hp.trans (B.w_le px xl))⟩

/-! ### Parameters -/

lemma G_ag {Z : O → Prop} (cl : Cl F N j b) (hs : s < F.Ω (j + 1)) (ij : i < j) (h1 : ∃ q, Z q ∧ G F N i q b)
    (h2 : ∃ q, Z q ∧ G F N i q (max s (P F N j b))) : ∃ q, Z q ∧ G F N i q (nn F N j b s) := by
  obtain ⟨q, zq, gq⟩ := h1
  obtain ⟨r, zr, gr⟩ := h2
  have hj : j < N := by have := cl.lev; omega
  refine ⟨max q r, by rcases max_choice q r with e | e <;> rw [e] <;> assumption,
    G_theta ij hj (cl.ag_lt hs) (cl.nn_lt hs) ⟨max_lt gq.1 gr.1, ?_, fun v hv h1 hw => ?_⟩⟩
  · rcases max_choice q r with e | e <;> rw [e]
    · exact gq.2.1
    · exact gr.2.1
  · rw [cl.param_ag ij.le hs h1, gq.2.2 v hv h1 hw, gr.2.2 v hv h1 hw, max_lt_iff]

theorem gg_step (B : Bs R Λ) (IH : ∀ k, m = k + 1 → All F N R Λ k) : Pgg F N R Λ m := by
  intro j c g W U hU cU i ij Z z0 low x
  have S := st B IH W
  have hj : j < N := by have := W.lev; omega
  have up : F.Ω j < F.Ω (j + 2) := (F.ladder.lt_succ j).trans (F.ladder.lt_succ _)
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro xU px dx
    have fx := S.fn x px dx
    rcases lt_trichotomy x c with xc | rfl | cx
    · obtain ⟨q, zq, gq⟩ := low x xU px xc
      rw [V_low xc] at fx ⊢
      exact ⟨q, zq, G_theta ij hj ((W.lt x px xc).trans up) fx.hi gq⟩
    · rw [V_mid] at fx ⊢
      exact ⟨0, z0, G_theta ij hj up fx.hi (G_free fun _ _ => param_Ω ij hj)⟩
    · obtain ⟨k, rfl, -⟩ := W.cap' px cx dx
      have I := S.inf k rfl x px dx cx U hU cU xU
      have A := IH k rfl
      have Wx := S.child W px cx dx
      have lo : ∀ p ∈ U, Prn p → p < x → ∃ q, Z q ∧ G F N i q (V F N R (k + 1) j c g p) := fun p hp pp l =>
        ih p l hp pp (Wd.dm_down dx l.le)
      have free : ∃ q, Z q ∧ G F N i q 0 := ⟨0, z0, G_free fun _ _ => param_zero⟩
      rw [V_nn cx]
      refine G_ag I.cl I.hs ij ?_ ?_
      · have ld := ls_dm B hU xU px dx.1
        exact G_hat (A.gd _ _ _ Wx) (dm_w B px dx.1) z0 fun p hp =>
          A.gg _ _ _ Wx U hU (.inr xU) i (by omega) Z z0 lo p (ld p hp).1 (pt_heads _ p hp) (ld p hp).2
      · rcases max_choice (ss F N R k j c g x) (P F N j (bb F N R k j c g x)) with e | e <;> rw [e]
        · rcases I.att with h | ⟨u, uU, pu, _, ux, _, h⟩ <;> rw [h]
          · exact free
          · exact lo u uU pu ux
        · rcases I.par with h | ⟨u, uU, pu, ux, h⟩ <;> rw [h]
          · exact free
          · exact lo u uU pu ux

lemma T_theta (hk : k < N) (ha : a < F.Ω (k + 2)) (h : T F.Ω N 0 a) : T F.Ω N 0 (theta F.Ω N k a) := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact .self ha h
  · exact .high h0 hk ha h

lemma T_zero (F : Frame) (N : ℕ) : T F.Ω N 0 0 := .lowΩ (F.ladder.pos 0)

lemma T_Ω (hk : k < N) : T F.Ω N 0 (F.Ω k) := by
  rw [← theta_zero hk F.ladder]; exact T_theta hk (F.ladder.pos _) (T_zero F N)

theorem mem_step (B : Bs R Λ) (IH : ∀ k, m = k + 1 → All F N R Λ k) : Pmem F N R Λ m := by
  intro j c g W low x
  have S := st B IH W
  have hj : j < N := by have := W.lev; omega
  have up : F.Ω j < F.Ω (j + 2) := (F.ladder.lt_succ j).trans (F.ladder.lt_succ _)
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro px dx
    rcases lt_trichotomy x c with xc | rfl | cx
    · rw [V_low xc]; exact T_theta hj ((W.lt x px xc).trans up) (low x xc px)
    · rw [V_mid]; exact T_theta hj up (T_Ω hj)
    · obtain ⟨k, rfl, -⟩ := W.cap' px cx dx
      obtain ⟨U, hU, cU, xU⟩ : ∃ U, Mn R U ∧ (c = 0 ∨ c ∈ U) ∧ x ∈ U := by
        obtain ⟨U₁, u1, u2⟩ := B.core x dx.1
        rcases W.cc with h | h
        · exact ⟨U₁, u1, .inl h, u2⟩
        · obtain ⟨U₂, v1, v2⟩ := B.core c h.2.1
          exact ⟨U₁ ∪ U₂, u1.union v1, .inr (Finset.mem_union_right _ v2), Finset.mem_union_left _ u2⟩
      have I := S.inf k rfl x px dx cx U hU cU xU
      have A := IH k rfl
      have Wx := S.child W px cx dx
      have lo : ∀ p < x, Prn p → T F.Ω N 0 (V F N R (k + 1) j c g p) := fun p l pp => ih p l pp (Wd.dm_down dx l.le)
      have dw := dm_w B px dx.1
      have hb : T F.Ω N 0 (bb F N R k j c g x) := hat_pred (T_zero F N) (fun _ _ => .add) fun p hp =>
        A.mem _ _ _ Wx lo p (pt_heads _ p hp) (dw p hp)
      have h1 : T F.Ω N 0 1 := by have := T_Ω (F := F) (N := N) (k := 0) (by omega); rwa [F.zero] at this
      rw [V_nn cx]
      refine T_theta hj (I.cl.ag_lt I.hs) (.add (.add (T_Ω (by have := I.cl.lev; omega)) hb) (.add ?_ h1))
      rcases max_choice (ss F N R k j c g x) (P F N j (bb F N R k j c g x)) with e | e <;> rw [e]
      · rcases I.att with h | ⟨u, uU, pu, _, ux, _, h⟩ <;> rw [h]
        · exact T_zero F N
        · exact lo u ux pu
      · rcases I.par with h | ⟨u, uU, pu, ux, h⟩ <;> rw [h]
        · exact T_zero F N
        · exact lo u ux pu

/-! ### Coverings -/

lemma Wd.cl (W : Wd F N R Λ m j c g) (pc : Prn c) : c < Λ ∧ 1 ≤ j := by
  rcases W.cc with h | h
  · exact absurd pc.1 (by rw [h]; exact lt_irrefl _)
  · exact h.2

lemma Bs.dm (B : Bs R Λ) (pc : Prn c) (cl : c < Λ) (h : x ≤ lh1 R c) : Dm R Λ c x := ⟨h.trans_lt (B.bd c pc cl).2, .inr h⟩

/-- The end of the reach is kept. -/
lemma phi_end (B : Bs R Λ) (hU : Mn R U) (xU : x ∈ U) (px : Prn x) (xl : x < Λ) (gd : Gd (fun p => p ∈ U ∧ p ≤ lh1 R x) φ)
    (fl : φ x < Λ) (hr : hat φ (w R x) ≤ w R (φ x)) (pU : p ∈ U) (pp : Prn p) (l : p ≤ lh1 R x) : φ p ≤ lh1 R (φ x) := by
  have xx := B.le_end px xl
  have px' := gd.pr x px ⟨xU, xx⟩
  rcases lt_trichotomy p x with h | rfl | h
  · exact (gd.lt p x pp px ⟨pU, l⟩ ⟨xU, xx⟩ h).le.trans (B.le_end px' fl)
  · exact B.le_end px' fl
  · have h1 := B.le_w px xl pp h l
    have h2 := hat_mono gd ((ls_prin pp).2 ⟨pU, l⟩) (ls_w B hU xU px xl) h1
    rw [hat_prin pp] at h2
    exact (h2.trans hr).trans (B.w_le px' fl)

theorem wf_step (B : Bs R Λ) (IH : ∀ k, m = k + 1 → All F N R Λ k) : Pwf F N R Λ m := by
  intro j c g c' g' W W' pc pc' U hU cU a aU pa ca ae φ gd dφ φc vals reach x
  have S := st B IH W
  have S' := st B IH W'
  obtain ⟨cl, j1⟩ := W.cl pc
  obtain ⟨cl', -⟩ := W'.cl pc'
  have al : a < Λ := ae.trans_lt (B.bd c pc cl).2
  have aa := B.le_end pa al
  have hj : j < N := by have := W.lev; omega
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro xU px xe
    rcases lt_or_ge x a with xa | ax
    · exact vals x xU px xa
    rcases (ca.trans ax).eq_or_lt with rfl | cx
    · rw [φc, V_mid, V_mid]
    have dx : Dm R Λ c x := B.dm pc cl (xe.trans (B.end_le pc cl pa ca ae))
    have dx' : Dm R Λ c' (φ x) := B.dm pc' cl' (dφ x xU px xe)
    have px' := gd.pr x px ⟨xU, xe⟩
    have cx' : c' < φ x := by rw [← φc]; exact gd.lt c x pc px ⟨cU, ca.trans aa⟩ ⟨xU, xe⟩ cx
    have ee := B.end_le pa al px ax xe
    have xx := B.le_end px dx.1
    obtain ⟨k, rfl, -⟩ := W.cap' px cx dx
    have A := IH k rfl
    have Wx := S.child W px cx dx
    have Wx' := S'.child W' px' cx' dx'
    have gx : Gd (fun p => p ∈ U ∧ p ≤ lh1 R x) φ := gd.mono fun p _ h => ⟨h.1, h.2.trans ee⟩
    have rx := reach x xU px ax xe
    have lo : ∀ p ∈ U, Prn p → p < x → V F N R (k + 1) j c g p ≤ V F N R (k + 1) j c' g' (φ p) ∧
        V F N R (k + 1) j c' g' (φ p) < V F N R (k + 1) j c' g' (φ x) := fun p hp pp l =>
      ⟨ih p l hp pp (l.le.trans xe), S'.mo _ _ (gd.pr p pp ⟨hp, l.le.trans xe⟩) px' dx' (gd.lt p x pp px ⟨hp, l.le.trans xe⟩ ⟨xU, xe⟩ l)⟩
    -- one level higher
    have key := A.wf (j + 1) x _ (φ x) _ Wx Wx' px px' U hU xU x xU px le_rfl xx φ gx
      (fun p hp pp l => phi_end B hU xU px dx.1 gx dx'.1 rx hp pp l) rfl
      (fun p hp pp l => by
        have l' := gd.lt p x pp px ⟨hp, l.le.trans xe⟩ ⟨xU, xe⟩ l
        rw [V_low l, V_low l']
        have h1 := Wx.lt p pp l
        have h2 := Wx'.lt (φ p) (gd.pr p pp ⟨hp, l.le.trans xe⟩) l'
        have hj' : j + 1 < N := by have := Wx.lev; omega
        rcases (lo p hp pp l).1.eq_or_lt with e | l
        · rw [e]
        · exact (theta_low hj' (by omega) h1 h2.le l).le)
      (fun r rU pr h1 h2 => reach r rU pr (ax.trans h1) (h2.trans ee))
    have lw := ls_w B hU xU px dx.1
    have le : bb F N R k j c g x ≤ bb F N R k j c' g' (φ x) := by
      have h1 : bb F N R k j c g x ≤ hat (V F N R k (j + 1) (φ x) (V F N R (k + 1) j c' g') ∘ φ) (w R x) :=
        hat_le_hat fun p hp => key p (lw p hp).1 (pt_heads _ p hp) (lw p hp).2
      rw [← hat_hat gx lw] at h1
      exact h1.trans (hat_mono (A.gd _ _ _ Wx') (ls_of_le fun p _ l =>
        ⟨((l.trans rx).trans (B.w_le px' dx'.1)).trans_lt (B.bd _ px' dx'.1).2, .inr ((l.trans rx).trans (B.w_le px' dx'.1))⟩)
        (dm_w B px' dx'.1) rx)
    have I := S.inf k rfl x px dx cx U hU (.inr cU) xU
    obtain ⟨U', hU', cU', xU'⟩ : ∃ U', Mn R U' ∧ (c' = 0 ∨ c' ∈ U') ∧ φ x ∈ U' := by
      obtain ⟨U₁, u1, u2⟩ := B.core _ dx'.1
      obtain ⟨U₂, v1, v2⟩ := B.core c' cl'
      exact ⟨U₁ ∪ U₂, u1.union v1, .inr (Finset.mem_union_right _ v2), Finset.mem_union_left _ u2⟩
    have I' := S'.inf k rfl (φ x) px' dx' cx' U' hU' cU' xU'
    have pos : 0 < V F N R (k + 1) j c' g' (φ x) := (S'.fn _ px' dx').pr.1
    have a1 : ss F N R k j c g x < V F N R (k + 1) j c' g' (φ x) := by
      rcases I.att with h | ⟨u, uU, pu, _, ux, _, h⟩ <;> rw [h]
      · exact pos
      · exact (lo u uU pu ux).1.trans_lt (lo u uU pu ux).2
    have a2 : P F N j (bb F N R k j c g x) < V F N R (k + 1) j c' g' (φ x) := by
      rcases I.par with h | ⟨u, uU, pu, ux, h⟩ <;> rw [h]
      · exact pos
      · exact (lo u uU pu ux).1.trans_lt (lo u uU pu ux).2
    rw [V_nn cx'] at a1 a2 ⊢
    rw [V_nn cx]
    rcases le.lt_or_eq with l | e
    · exact (nn_lt_of_lt I.cl I'.cl I.hs I'.hs l a1 a2).le
    · have ch := I.ch
      rw [e] at ch ⊢
      exact nn_mono I'.cl I.hs I'.hs (chain_le I'.cl _ _ ch I'.ch I'.hs a1)

/-- **Values are taken.** -/
theorem den (B : Bs R Λ) (IH : ∀ k, m = k + 1 → All F N R Λ k) (W : Wd F N R Λ m j c g) (W' : Wd F N R Λ m j c' g')
    (pc : Prn c) (pc' : Prn c') (hU : Mn R U) (cU : c ∈ U)
    (low : ∀ p ∈ U, Prn p → p < c → ∃ p', Prn p' ∧ p' < c' ∧ g p = g' p') :
    ∀ q ∈ U, Prn q → q ≤ lh1 R c → ∀ z, Prn z → z ≤ lh1 R c' → V F N R m j c g q ≤ V F N R m j c' g' z →
      ∃ z₀ ≤ z, Prn z₀ ∧ V F N R m j c' g' z₀ = V F N R m j c g q := by
  have S := st B IH W
  have S' := st B IH W'
  have WF := wf_step (F := F) (N := N) B IH
  obtain ⟨cl, j1⟩ := W.cl pc
  obtain ⟨cl', -⟩ := W'.cl pc'
  have dm' : ∀ {z}, z ≤ lh1 R c' → Dm R Λ c' z := fun h => B.dm pc' cl' h
  have cc' := B.le_end pc' cl'
  have back : ∀ y z, Prn y → Prn z → y ≤ lh1 R c' → V F N R m j c' g' y ≤ V F N R m j c' g' z → y ≤ z := fun y z py pz dy l =>
    not_lt.1 fun h => (S'.mo z y pz py (dm' dy) h).not_ge l
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro qU pq qe z₁ pz₁ ze₁ hz₁
    rcases lt_trichotomy q c with qc | rfl | cq
    · obtain ⟨p', h1, h2, h3⟩ := low q qU pq qc
      have e : V F N R m j c' g' p' = V F N R m j c g q := by rw [V_low h2, V_low qc, h3]
      exact ⟨p', back _ _ h1 pz₁ (h2.le.trans cc') (e.trans_le hz₁), h1, e⟩
    · have e : V F N R m j c' g' c' = V F N R m j q g q := by rw [V_mid, V_mid]
      exact ⟨c', back _ _ pc' pz₁ cc' (e.trans_le hz₁), pc', e⟩
    -- the least point with a value at least as great
    obtain ⟨z, ⟨pz, zz, hz⟩, hmin⟩ := wellFounded_lt.has_min {z | Prn z ∧ z ≤ z₁ ∧ V F N R m j c g q ≤ V F N R m j c' g' z}
      ⟨z₁, pz₁, le_rfl, hz₁⟩
    have ze := zz.trans ze₁
    refine ⟨z, zz, pz, hz.antisymm' ?_⟩
    by_contra lt
    rw [not_le] at lt
    have least : ∀ y, Prn y → y < z → V F N R m j c' g' y < V F N R m j c g q := fun y py l =>
      not_le.1 fun h => hmin y ⟨py, l.le.trans zz, h⟩ l
    have dq : Dm R Λ c q := B.dm pc cl qe
    have dz := dm' ze
    obtain ⟨k, rfl, -⟩ := W.cap' pq cq dq
    have A := IH k rfl
    -- places for the points of `U` below `q`
    have ex : ∀ r, ∃ y, r ∈ U → Prn r → r < q → Prn y ∧ y < z ∧ V F N R (k + 1) j c' g' y = V F N R (k + 1) j c g r := fun r => by
      by_cases h : r ∈ U ∧ Prn r ∧ r < q
      · obtain ⟨rU, pr, rq⟩ := h
        have l1 := S.mo r q pr pq dq rq
        obtain ⟨y, h1, h2, h3⟩ := ih r rq rU pr (rq.le.trans qe) z pz ze (l1.le.trans hz)
        refine ⟨y, fun _ _ _ => ⟨h2, h1.lt_of_ne fun e => ?_, h3⟩⟩
        rw [e] at h3
        exact (l1.trans lt).ne' h3
      · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
    choose f hf using ex
    have fc : f c = c' := by
      obtain ⟨h1, h2, h3⟩ := hf c cU pc cq
      have e : V F N R (k + 1) j c' g' (f c) = V F N R (k + 1) j c' g' c' := by rw [h3, V_mid, V_mid]
      exact le_antisymm (back _ _ h1 pc' (h2.le.trans ze) e.le) (back _ _ pc' h1 cc' e.ge)
    have cz : c' < z := fc ▸ (hf c cU pc cq).2.1
    have I := S.inf k rfl q pq dq cq U hU (.inr cU) qU
    obtain ⟨U', hU', cU', zU'⟩ : ∃ U', Mn R U' ∧ (c' = 0 ∨ c' ∈ U') ∧ z ∈ U' := by
      obtain ⟨U₁, u1, u2⟩ := B.core _ dz.1
      obtain ⟨U₂, v1, v2⟩ := B.core c' cl'
      exact ⟨U₁ ∪ U₂, u1.union v1, .inr (Finset.mem_union_right _ v2), Finset.mem_union_left _ u2⟩
    have I' := S'.inf k rfl z pz dz cz U' hU' cU' zU'
    rcases le_or_gt (bb F N R k j c' g' z) (bb F N R k j c g q) with le | gt
    · have pos : 0 < V F N R (k + 1) j c g q := (S.fn _ pq dq).pr.1
      have a1 : ss F N R k j c' g' z < V F N R (k + 1) j c g q := by
        rcases I'.att with h | ⟨u, _, pu, _, ux, _, h⟩ <;> rw [h]
        · exact pos
        · exact least u pu ux
      have a2 : P F N j (bb F N R k j c' g' z) < V F N R (k + 1) j c g q := by
        rcases I'.par with h | ⟨u, _, pu, ux, h⟩ <;> rw [h]
        · exact pos
        · exact least u pu ux
      refine lt.not_ge ?_
      rw [V_nn cq] at a1 a2 ⊢
      rw [V_nn cz]
      rcases le.lt_or_eq with l | e
      · exact (nn_lt_of_lt I'.cl I.cl I'.hs I.hs l a1 a2).le
      · have ch := I'.ch
        rw [e] at ch ⊢
        exact nn_mono I.cl I'.hs I.hs (chain_le I.cl _ _ ch I.ch I.hs a1)
    · -- the reach of `z` goes on after the copy of the reach of `q`: reflect it
      have Wq := S.child W pq cq dq
      have Wz := S'.child W' pz cz dz
      obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := A.cov (j + 1) q _ z _ Wq Wz pq pz U hU qU f
        (fun p hp pp l => ⟨(hf p hp pp l).1, (hf p hp pp l).2.1, (hf p hp pp l).2.2.symm⟩) (le_of_lt gt)
      have ql := dq.1
      have zl := dz.1
      have qq := B.le_end pq ql
      have lw := ls_w B hU qU pq ql
      have qend : lh1 R q ∈ U := hU.reach B.hR qU pq (B.bd q pq ql).1
      have r0 : hat φ (w R q) ≤ w R z := by have := h6 q qU pq le_rfl qq; rwa [h3] at this
      have ls0 : Ls (Dm R Λ z) (hat φ (w R q)) := ls_of_le fun p _ l =>
        ⟨((l.trans r0).trans (B.w_le pz zl)).trans_lt (B.bd z pz zl).2, .inr ((l.trans r0).trans (B.w_le pz zl))⟩
      have r1 : hat φ (w R q) < w R z := by
        refine (hat_lt_iff (A.gd _ _ _ Wz) ls0 (dm_w B pz zl)).1 ?_
        rw [hat_hat h1 lw, hat_congr (f := _ ∘ φ) (g := V F N R k (j + 1) q (V F N R (k + 1) j c g)) fun p hp =>
          h5 p (lw p hp).1 (pt_heads _ p hp) (lw p hp).2]
        exact gt
      have ends : ∀ r ∈ U, r ≤ lh1 R q → hat φ r ≤ z + hat φ (w R q) := fun r rU l => by
        have ls : ∀ y ∈ U, y ≤ lh1 R q → Ls (fun p => p ∈ U ∧ p ≤ lh1 R q) y := fun y yU l p hp => ⟨hU.tc y yU p hp, (pt_le hp).trans l⟩
        have := hat_mono h1 (ls r rU l) (ls _ qend le_rfl) l
        rwa [← B.add_w pq ql, hat_add h1 ((ls_prin pq).2 ⟨qU, qq⟩) lw, hat_prin pq, h3] at this
      have row : R 1 z (z + hat φ (w R q) + 1) := by
        rw [add_assoc]; exact (B.row_add pz zl).2 (Order.add_one_le_of_lt r1)
      have lt1 : ∀ {y}, y ≤ z + hat φ (w R q) → y < z + hat φ (w R q) + 1 := fun h => Order.lt_add_one_iff.2 h
      let D : Finset O := U.filter fun p => Prn p ∧ p ≤ lh1 R q
      have mD : ∀ p ∈ U, Prn p → p ≤ lh1 R q → φ p ∈ D.image φ := fun p a b c =>
        Finset.mem_image_of_mem φ (Finset.mem_filter.2 ⟨a, b, c⟩)
      obtain ⟨κ, k1, k2, k3, k4⟩ := copy B.hR row pz.1 (D.image φ) (U.image fun r => hat φ (w R r)) (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨a, b, c⟩ := Finset.mem_filter.1 hp
        refine ⟨h1.pr p b ⟨a, c⟩, lt1 ?_⟩
        have := ends p a c; rwa [hat_prin b] at this) pz.1
      have lowφ : ∀ p ∈ U, Prn p → p < q → κ (φ p) = f p := fun p hp pp l => by
        have e := h2 p hp pp l
        rw [k2 _ (mD p hp pp (l.le.trans qq)) (by rw [e]; exact (hf p hp pp l).2.1), e]
      have zD : z ∈ D.image φ := by have := mD q qU pq qq; rwa [h3] at this
      have under : ∀ p ∈ U, Prn p → p ≤ lh1 R q → κ (φ p) < z := fun p hp pp l => by
        rcases lt_or_ge p q with h | h
        · rw [lowφ p hp pp h]; exact (hf p hp pp h).2.1
        · refine (k3 _ (mD p hp pp l) ?_).2
          rw [← h3]; exact h1.le pq pp ⟨qU, qq⟩ ⟨hp, l⟩ h
      have gdκ : Gd (fun p => p ∈ U ∧ p ≤ lh1 R q) (κ ∘ φ) :=
        ⟨fun p pp hp => k1.pr _ (h1.pr p pp hp) (mD p hp.1 pp hp.2), fun p p' pp pp' hp hp' l =>
          k1.lt _ _ (h1.pr p pp hp) (h1.pr p' pp' hp') (mD p hp.1 pp hp.2) (mD p' hp'.1 pp' hp'.2) (h1.lt p p' pp pp' hp hp' l)⟩
      have := WF j c g c' g' W W' pc pc' U hU cU q qU pq cq.le qe (κ ∘ φ) gdκ
        (fun p hp pp l => (under p hp pp l).le.trans ze) ((lowφ c cU pc cq).trans fc)
        (fun p hp pp l => by rw [Function.comp, lowφ p hp pp l, (hf p hp pp l).2.2])
        (fun r rU pr h7 h8 => by
          have rl := h8.trans_lt (B.bd q pq ql).2
          have ee := B.end_le pq ql pr h7 h8
          have rr := B.le_end pr rl
          have lr : Ls (fun p => p ∈ U ∧ p ≤ lh1 R q) (w R r) := (ls_w B hU rU pr rl).mono fun p _ _ h => ⟨h.1, h.2.trans ee⟩
          have pr' := h1.pr r pr ⟨rU, h8⟩
          have end' : φ r + hat φ (w R r) < z + hat φ (w R q) + 1 := lt1 (by
            have := ends _ (hU.reach B.hR rU pr (B.bd r pr rl).1) ee
            rwa [← B.add_w pr rl, hat_add h1 ((ls_prin pr).2 ⟨rU, h8⟩) lr, hat_prin pr] at this)
          have fl : φ r < Λ := (h4 r rU pr h8).trans_lt (B.bd z pz zl).2
          have := k4 (φ r) (mD r rU pr h8) (hat φ (w R r)) (Finset.mem_image_of_mem _ rU)
            (ls_hat h1 lr fun p hp => mD p (lr p hp).1 (pt_heads _ p hp) (lr p hp).2) end'
            ((B.row_add pr' fl).2 (h6 r rU pr h7 h8))
          rw [hat_hat h1 lr] at this
          exact (B.row_add (gdκ.pr r pr ⟨rU, h8⟩) ((under r rU pr h8).trans zl)).1 this)
        q qU pq qq
      exact this.not_gt (least _ (gdκ.pr q pq ⟨qU, qq⟩) (under q qU pq qq))

theorem cov_step (B : Bs R Λ) (IH : ∀ k, m = k + 1 → All F N R Λ k) : Pcov F N R Λ m := by
  intro j c g c' g' W W' pc pc' U hU cU l low le
  have S := st B IH W
  have S' := st B IH W'
  have WF := wf_step (F := F) (N := N) B IH
  obtain ⟨cl, j1⟩ := W.cl pc
  obtain ⟨cl', -⟩ := W'.cl pc'
  have cc := B.le_end pc cl
  have cc' := B.le_end pc' cl'
  have dm' : ∀ {z}, z ≤ lh1 R c' → Dm R Λ c' z := fun h => B.dm pc' cl' h
  have back : ∀ y z, Prn y → Prn z → y ≤ lh1 R c' → V F N R m j c' g' y ≤ V F N R m j c' g' z → y ≤ z := fun y z py pz dy l =>
    not_lt.1 fun h => (S'.mo z y pz py (dm' dy) h).not_ge l
  have inj : ∀ y z, Prn y → Prn z → y ≤ lh1 R c' → z ≤ lh1 R c' → V F N R m j c' g' y = V F N R m j c' g' z → y = z :=
    fun y z py pz dy dz e => le_antisymm (back _ _ py pz dy e.le) (back _ _ pz py dz e.ge)
  have D := den B IH W W' pc pc' hU cU fun p hp pp l' => ⟨l p, low p hp pp l'⟩
  have ex : ∀ r, ∃ y, r ∈ U → Prn r → r ≤ lh1 R c → Prn y ∧ y ≤ lh1 R c' ∧ V F N R m j c' g' y = V F N R m j c g r := fun r => by
    by_cases h : r ∈ U ∧ Prn r ∧ r ≤ lh1 R c
    · obtain ⟨rU, pr, re⟩ := h
      rcases le_or_gt r c with rc | cr
      · obtain ⟨y, h1, h2, h3⟩ := D r rU pr re c' pc' cc' (by
          rcases rc.lt_or_eq with rc | rfl
          · have := S.mo r c pr pc (B.dm pc cl cc) rc
            rw [V_mid] at this ⊢; exact this.le
          · rw [V_mid, V_mid])
        exact ⟨y, fun _ _ _ => ⟨h2, h1.trans cc', h3⟩⟩
      · have rw' := B.le_w pc cl pr cr re
        have h1 := hat_mono S.gd ((ls_prin pr).2 (B.dm pc cl re)) (dm_w B pc cl) rw'
        rw [hat_prin pr] at h1
        have fr := S.fn r pr (B.dm pc cl re)
        obtain ⟨z, hz, h2⟩ : ∃ z ∈ pt (w R c'), V F N R m j c g r ≤ V F N R m j c' g' z := by
          by_contra no
          push Not at no
          exact (hat_lt_of fr.pr no).not_ge (h1.trans le)
        have ze := (pt_le hz).trans (B.w_le pc' cl')
        obtain ⟨y, h3, h4, h5⟩ := D r rU pr re z (pt_heads _ z hz) ze h2
        exact ⟨y, fun _ _ _ => ⟨h4, h3.trans ze, h5⟩⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose φ hφ using ex
  have gd : Gd (fun p => p ∈ U ∧ p ≤ lh1 R c) φ := by
    refine ⟨fun p pp hp => (hφ p hp.1 pp hp.2).1, fun p q pp pq hp hq h => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hφ p hp.1 pp hp.2
    obtain ⟨h4, h5, h6⟩ := hφ q hq.1 pq hq.2
    by_contra no
    rw [not_lt] at no
    have a := S.mo p q pp pq (B.dm pc cl hq.2) h
    rw [← h3, ← h6] at a
    rcases no.lt_or_eq with no | no
    · exact (S'.mo _ _ h4 h1 (dm' h2) no).not_gt a
    · rw [no] at a; exact a.false
  have φc : φ c = c' := by
    obtain ⟨h1, h2, h3⟩ := hφ c cU pc cc
    exact inj _ _ h1 pc' h2 cc' (by rw [h3, V_mid, V_mid])
  refine ⟨φ, gd, fun p hp pp h => ?_, φc, fun p hp pp h => (hφ p hp pp h).2.1, fun p hp pp h => (hφ p hp pp h).2.2, fun r rU pr cr re => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hφ p hp pp (h.le.trans cc)
    obtain ⟨h4, h5, h6⟩ := low p hp pp h
    exact inj _ _ h1 h4 h2 (h5.le.trans cc') (by rw [h3, V_low h, V_low h5, h6])
  rcases cr.eq_or_lt with rfl | cr
  · rw [φc]
    have lw := ls_w B hU cU pc cl
    refine (hat_le_iff S'.gd (ls_hat gd lw fun p hp => dm' (hφ p (lw p hp).1 (pt_heads _ p hp) (lw p hp).2).2.1) (dm_w B pc' cl')).1 ?_
    rw [hat_hat gd lw, hat_congr (f := _ ∘ φ) (g := V F N R m j c g) fun p hp => (hφ p (lw p hp).1 (pt_heads _ p hp) (lw p hp).2).2.2]
    exact le
  obtain ⟨pr', re', er⟩ := hφ r rU pr re
  have dr := B.dm pc cl re
  have dr' := dm' re'
  have cr' : c' < φ r := by rw [← φc]; exact gd.lt c r pc pr ⟨cU, cc⟩ ⟨rU, re⟩ cr
  obtain ⟨k, rfl, -⟩ := W.cap' pr cr dr
  have A := IH k rfl
  have I := S.inf k rfl r pr dr cr U hU (.inr cU) rU
  obtain ⟨U', hU', cU', xU'⟩ : ∃ U', Mn R U' ∧ (c' = 0 ∨ c' ∈ U') ∧ φ r ∈ U' := by
    obtain ⟨U₁, u1, u2⟩ := B.core _ dr'.1
    obtain ⟨U₂, v1, v2⟩ := B.core c' cl'
    exact ⟨U₁ ∪ U₂, u1.union v1, .inr (Finset.mem_union_right _ v2), Finset.mem_union_left _ u2⟩
  have I' := S'.inf k rfl (φ r) pr' dr' cr' U' hU' cU' xU'
  have eb : bb F N R k j c g r = bb F N R k j c' g' (φ r) := by
    rw [V_nn cr, V_nn cr'] at er; exact nn_inj I.cl I'.cl I.hs I'.hs er.symm
  have rr := B.le_end pr dr.1
  have ee := B.end_le pc cl pr cr.le re
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := A.cov (j + 1) r _ (φ r) _ (S.child W pr cr dr) (S'.child W' pr' cr' dr') pr pr' U hU rU φ
    (fun p hp pp h => ⟨gd.pr p pp ⟨hp, h.le.trans re⟩, gd.lt p r pp pr ⟨hp, h.le.trans re⟩ ⟨rU, re⟩ h,
      (hφ p hp pp (h.le.trans re)).2.2.symm⟩) eb.le
  have ee' := B.end_le pc' cl' pr' cr'.le re'
  have key := WF j c g c' g' W W' pc pc' U hU cU r rU pr cr.le re ψ h1 (fun p hp pp h => (h4 p hp pp h).trans ee')
    ((h2 c cU pc cr).trans φc) (fun p hp pp h => by rw [h2 p hp pp h, (hφ p hp pp (h.le.trans re)).2.2]) h6
  have r1 := h6 r rU pr le_rfl rr
  rw [h3] at r1
  have lw := ls_w B hU rU pr dr.1
  refine (hat_le_hat fun p hp => ?_).trans r1
  have hp' := lw p hp
  have pp := pt_heads _ p hp
  obtain ⟨a1, a2, a3⟩ := hφ p hp'.1 pp (hp'.2.trans ee)
  exact back _ _ a1 (h1.pr p pp hp') a2 (a3.trans_le (key p hp'.1 pp hp'.2))

theorem all (B : Bs R Λ) : ∀ m, All F N R Λ m := by
  intro m
  induction m with
  | zero =>
    have IH : ∀ k, 0 = k + 1 → All F N R Λ k := fun k e => by omega
    exact ⟨fun j c g W => (st B IH W).fn, fun j c g W => (st B IH W).gd, gg_step B IH, mem_step B IH, wf_step B IH, cov_step B IH⟩
  | succ m ih =>
    have IH : ∀ k, m + 1 = k + 1 → All F N R Λ k := fun k e => by obtain rfl : m = k := by omega
                                                                  exact ih
    exact ⟨fun j c g W => (st B IH W).fn, fun j c g W => (st B IH W).gd, gg_step B IH, mem_step B IH, wf_step B IH, cov_step B IH⟩

#print axioms all

end LogicUnity.CrossRepo.RoadCompensOne
