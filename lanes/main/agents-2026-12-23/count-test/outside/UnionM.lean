import FreeM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The free extension C(Q/N) in a model of ACA₀**: the sequence of its stages (`run_ex`), the relations between stages, the union `frS` and its laws (`fr_inv`; compare
`free_inv`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K : Sr (Num M)} {V : Num M → Num M} {V₀ Q x y l τ n m j : Num M}

/-! ### 1. The recursion -/

theorem mv_congr {S S' : Num M → Sr (Num M)} {t : Num M} (h : ∀ j, Le j n → S j = S' j) : Mv N S n t ↔ Mv N S' n t := by
  unfold Mv
  rw [h n (.inl rfl)]
  refine and_congr_right fun _ => or_congr Iff.rfl (or_congr Iff.rfl (or_congr (exists_congr fun j => and_congr_right fun hj => by rw [h j hj]) Iff.rfl))

theorem Le.succ (h : Le j n) : Le j (succ n) := .inr (below_succ.2 (h.elim .inr .inl))
theorem le_succ : Le j (succ n) ↔ Le j n ∨ j = succ n :=
  ⟨fun h => h.elim .inr fun h => .inl ((below_succ.1 h).elim .inr .inl), fun h => h.elim Le.succ .inl⟩
theorem le_zero (h : Le j (zero M)) : j = zero M := h.elim id fun h => absurd h (not_below_zero _)
theorem zero_le (n : Num M) : Le (zero M) n := (num_tri (zero M) n).elim .inr fun h => h.elim .inl fun h => absurd h (not_below_zero _)
theorem Le.trans {k : Num M} (h : Le j n) (h' : Le n k) : Le j k := by
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    exacts [.inr h, .inr (lt_tr _ _ _ h h')]
theorem le_tot (j n : Num M) : Le j n ∨ Le n j := (num_tri j n).elim (fun h => .inl (.inr h)) fun h => h.elim (fun h => .inl (.inl h)) fun h => .inr (.inr h)

theorem dn_sreq {A B : Num M → Sr (Num M)} (h : Dn3 A) (h' : Dn3 B) : Dn₂ fun z v => A z = B v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  have k : ∀ {e e' g g' : Num M → Num M → Prop} {l l' r r' s s' : Num M → Num M → Num M → Prop}, Dn₂ e → Dn₂ e' → Dn₂ g → Dn₂ g' → Dn₃ l → Dn₃ l' → Dn₃ r → Dn₃ r' → Dn₃ s → Dn₃ s' →
      Dn₂ fun z v => (∀ x, e z x ↔ e' v x) ∧ (∀ x y, l z x y ↔ l' v x y) ∧ (∀ x y, r z x y ↔ r' v x y) ∧ (∀ x y, s z x y ↔ s' v x y) ∧ ∀ x, g z x ↔ g' v x := by
    intros; dn
  refine Dn.congr (k h1 h1' h5 h5' h2 h2' h3 h3' h4 h4') fun d => ⟨fun ⟨a, b, c, d, e⟩ => sr_ext a b c d e, fun e => ?_⟩
  have e : A d.1.2 = B d.2 := e
  dsimp only; rw [e]; exact ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩
theorem dn_his {A B : Num M → Sr (Num M)} (h : Dn3 A) (h' : Dn3 B) : Dn₂ fun z v => HisM (A z) (B v).E := by
  have a6 := dt_sg (M := M)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have k : ∀ {e e' : Num M → Num M → Prop} {l r s : Num M → Num M → Num M → Prop}, Dn₂ e → Dn₂ e' → Dn₃ l → Dn₃ r → Dn₃ s →
      Dn₂ fun z v => (∀ x, e' v x → e z x) ∧ ∀ c q x, e' v c → e z q → l z q c → (∀ w, e' v w → l z w c → l z w q) → e' v x → (r z x (Ops.sg q) → r z x (Ops.sg c)) ∧ (s z x q → s z x c) := by
    intros; dn
  exact k h1 h'.E h2 h3 h4

/-- Room for new names outside N and outside a reserve Rs. -/
def Room (N : Sr (Num M)) (Rs : Num M → Prop) : Prop := ∀ b, ∃ x, below b x ∧ ¬ N.E x ∧ ¬ Rs x

theorem fre_st {Rs : Num M → Prop} (hD : DnS N) (hN : GdM N) (fr : Room N Rs) {W : Num M} (hW : StaM N W) : Room (stS N W) Rs := by
  intro b
  obtain ⟨b', hb'⟩ := bd_m (Ops.cp 1 W)
  obtain ⟨c, c1, c2⟩ := mx_ex b b'
  obtain ⟨x, h1, h2, h3⟩ := fr c
  refine ⟨x, lt_tr _ _ _ c1 h1, fun h => ?_, h3⟩
  rcases ((st_inv hD hN hW).2 x).1 h with h | h
  · exact h2 h
  · exact num_irr _ (lt_tr _ _ _ h1 (lt_tr _ _ _ (hb' _ h) c2))

/-- The stages up to n are as they should be. -/
def Okn (N : Sr (Num M)) (V : Num M → Num M) (n : Num M) : Prop := StaM N (V n) ∧ ∀ j, Le j n → HisM (stS N (V n)) (stS N (V j)).E

/-- If the data are allowed, there is a next stage; its new names are not in the reserve. -/
theorem nxt_ex {Rs : Num M → Prop} (dRs : Dn₁ Rs) (hD : DnS N) (hN : GdM N) (fr : Room N Rs) (h : Okn N V n) {t : Num M} (hm : Mv N (fun j => stS N (V j)) n t) :
    ∃ τ Q W, Cmp t τ ∧ Fr (stS N (V n)) (Ops.cp 0 (V n)) τ ∧ TT (stS N (V n)) τ Q ∧ StaM N W ∧ stS N W = Ins (stS N (V n)) Q ∧
      ∀ x, nw W x → Rs x → nw (V n) x := by
  obtain ⟨hS, hH⟩ := h
  obtain ⟨hI, -⟩ := st_inv hD hN hS
  have dK := hD.st (V n)
  have fK := fre_st hD hN fr hS
  -- names that are not in K and not e
  let K' : Sr (Num M) := { stS N (V n) with E := fun x => (stS N (V n)).E x ∨ x = Ops.cp 0 (V n) ∨ Rs x }
  have dE : Dn₁ K'.E := .or (Dn.rel₁ dK.E (.last _)) (.or (.eq (.last _) (.const _ _)) (Dn.rel₁ dRs (.last _)))
  obtain ⟨w, w1, w2, w3⟩ := new_ex (K := K') dE (fun b => by
    obtain ⟨c, c1, c2⟩ := mx_ex b (Ops.cp 0 (V n))
    obtain ⟨x, x1, x2, x3⟩ := fK c
    exact ⟨x, lt_tr _ _ _ c1 x1, fun g => g.elim x2 fun g => g.elim (fun e => num_irr _ (lt_tr _ _ _ (e ▸ x1) c2)) x3⟩) (Ops.ln (Ops.cp 1 t))
  obtain ⟨τ, t0, t1, t2, t3, t4, t5⟩ := mk6 (Ops.cp 0 t) (Ops.cp 1 t) (Ops.cp 2 t) (Ops.cp 3 t) (Ops.cp 4 t) w
  have F : Fr (stS N (V n)) (Ops.cp 0 (V n)) τ := ⟨by rw [t5, t1]; exact w1, by rw [t5]; exact fun x hx => ⟨fun g => w2 x hx (.inl g), fun g => w2 x hx (.inr (.inl g))⟩, by rw [t5]; exact w3⟩
  have C : Cmp t τ := ⟨t0, t1, t2, t3, t4⟩
  have dat := mv_dat hN (S := fun j => stS N (V j)) hI hH hm C F.1 (fun x hx => (F.2.1 x hx).1) F.2.2
  obtain ⟨Q, hQ⟩ := task_ex (w := Ops.cp 5 τ) (m := fun g => Ops.mem g (Ops.cp 4 τ)) dK (Dn.rel₂ dn_mem (.last _) (.const _ _)) (dat.gi hI.lin) (Ops.cp 0 τ) (Ops.cp 2 τ) (Ops.cp 3 τ)
  have hO := task_ok hI.laws hI.lin dat hQ
  obtain ⟨W, g1, -⟩ := gen_ins dK (gen_self hD hN hS) hO (by rw [hQ.c0, t0]; exact hm.1.2.1) (by unfold nw; rw [hQ.c1]; exact fun g => (F.2.1 _ g).2 rfl)
  obtain ⟨g2, g3⟩ := gen_st hD hN g1
  refine ⟨τ, Q, W, C, F, hQ, g2, g3, fun x hx rx => ?_⟩
  have xE : (Ins (stS N (V n)) Q).E x := by rw [← g3]; exact ((st_inv hD hN g2).2 x).2 (.inr hx)
  rcases xE with k | k
  · exact (((st_inv hD hN hS).2 x).1 k).resolve_left fun k => g2.ok.new x hx (.inl k)
  · unfold nw at k; rw [hQ.c1, t5] at k; exact absurd (.inr (.inr rx)) (w2 x k)

/-- **The sequence of the stages.** -/
theorem run_ex {Rs : Num M → Prop} (dRs : Dn₁ Rs) (hD : DnS N) (hN : GdM N) (fr : Room N Rs) (h0 : StaM N V₀) :
    ∃ V : Num M → Num M, Dt₁ V ∧ V (zero M) = V₀ ∧ (∀ n, Okn N V n ∧ Stp N V (en n) n) ∧ ∀ n x, nw (V n) x → Rs x → nw V₀ x := by
  have s3 := dn3_st hD
  have c0 := dt_cp (M := M) 0; have c1 := dt_cp (M := M) 1; have c5 := dt_cp (M := M) 5
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below; have a4 := dn_mem (M := M)
  have e := dt_en (M := M); have cm := dn_cmp (M := M)
  let R : Num M → Num M → Num M → Prop := fun n c W => (Mv N (fun j => stS N (Ops.gt c j)) n (en n) ∧ ∃ z τ, Ops.cp 0 z = Ops.gt c n ∧ Cmp (en n) τ ∧
    Fr (stS N (Ops.gt c n)) (Ops.cp 0 (Ops.gt c n)) τ ∧ TR (stS N (Ops.gt c n)) τ (Ops.cp 1 z) ∧ (StaM N W ∧ ∀ x, nw W x → Rs x → nw (Ops.gt c n) x) ∧ Ins (stS N (Ops.cp 0 z)) (Ops.cp 1 z) = stS N W) ∨
    (¬ Mv N (fun j => stS N (Ops.gt c j)) n (en n) ∧ W = Ops.gt c n)
  have dR : Dn₃ R := by
    have k : ∀ {A B : Num M → Num M → Num M → Prop} {C D : Num M → Num M → Prop} {E : Num M → Prop} {F : Num M → Num M → Prop}, Dn₃ A → Dn₃ B → Dn₂ C → Dn₂ D → Dn₁ E → Dn₂ F →
        Dn₃ fun n c W => (A n c (en n) ∧ ∃ z τ, Ops.cp 0 z = Ops.gt c n ∧ Cmp (en n) τ ∧ C (Ops.gt c n) τ ∧ B (Ops.gt c n) τ (Ops.cp 1 z) ∧ (E W ∧ ∀ x, F W x → Rs x → F (Ops.gt c n) x) ∧ D z W) ∨ (¬ A n c (en n) ∧ W = Ops.gt c n) := by
      intro A B C D E F hA hB hC hD hE hF; dn
    have dnw : Dn₂ (nw (α := Num M)) := by show Dn₂ fun V x : Num M => nw V x; unfold nw; dn
    have fr' : Dn₂ fun V τ => Fr (stS N V) (Ops.cp 0 V) τ := by
      have g := s3.E
      generalize he : (fun V x => (stS N V).E x) = u at g
      have : Dn₂ fun V τ => Ops.ln (Ops.cp 5 τ) = Ops.ln (Ops.cp 1 τ) ∧ (∀ x, Ops.mem x (Ops.cp 5 τ) → ¬ u V x ∧ ¬ x = Ops.cp 0 V) ∧
        ∀ i j, Ops.lt i j → Ops.lt j (Ops.ln (Ops.cp 5 τ)) → ¬ Ops.gt (Ops.cp 5 τ) i = Ops.gt (Ops.cp 5 τ) j := by dn
      subst he; exact this
    exact k (dn_mv hD s3) (dn_TR s3) fr' (dn_sreq ((s3.comp c0).ins' c1) s3) (dn_sta hD) dnw
  obtain ⟨f, df, hf⟩ := skol dR
  obtain ⟨c₀, hc₀⟩ := Ln_nil (M := M)
  have dF : Dt₂ fun n c => Sn c (f n c) := by dn
  obtain ⟨s, ds, s0, s1⟩ := rec_ex dF (Sn c₀ V₀)
  have dV : Dt₁ fun n => Ops.gt (s n) n := Dt.fn₂ a2 (.fn₁ ds (.last _)) (.last _)
  have hl : ∀ n, Ln (s n) = succ n := Dn₁.ind (R := fun n => Ln (s n) = succ n) (by dn) (by rw [s0, Ln_Sn, hc₀]) fun n ih => by rw [s1, Ln_Sn, ih]
  obtain ⟨V, hV⟩ : ∃ V : Num M → Num M, V = fun n => Ops.gt (s n) n := ⟨_, rfl⟩
  rw [← hV] at dV
  have hV : ∀ n, V n = Gt (s n) n := fun n => by rw [hV]; rfl
  have V0 : V (zero M) = V₀ := by
    have := Gt_Sn_last c₀ V₀
    rw [hc₀] at this
    rw [hV, s0]; exact this
  have V1 : ∀ n, V (succ n) = f n (s n) := fun n => by
    have := Gt_Sn_last (s n) (f n (s n))
    rw [hl] at this
    rw [hV, s1]; exact this
  have old : ∀ n j, Le j n → Ops.gt (s n) j = V j := by
    have dl : Dn₂ (Le (M := M)) := by show Dn₂ fun j n : Num M => Le j n; unfold Le; dn
    refine Dn₁.ind (R := fun n => ∀ j, Le j n → Ops.gt (s n) j = V j) (by dn) (fun j hj => ?_) fun n ih j hj => ?_
    · rw [le_zero hj]; exact (hV _).symm
    · rcases le_succ.1 hj with hj | rfl
      · rw [← ih j hj, s1]
        exact Gt_Sn _ _ _ (by rw [hl]; exact below_succ.2 (hj.elim .inr .inl))
      · exact (hV _).symm
  have cong : ∀ n t, Mv N (fun j => stS N (Ops.gt (s n) j)) n t ↔ Mv N (fun j => stS N (V j)) n t := fun n t => mv_congr fun j hj => by
    show stS N (Ops.gt (s n) j) = stS N (V j); rw [old n j hj]
  have self : ∀ n, Ops.gt (s n) n = V n := fun n => old n n (.inl rfl)
  -- one step
  have step : ∀ n, Okn N V n → (Stp N V (en n) n ∧ ∀ x, nw (V (succ n)) x → Rs x → nw (V n) x) ∧ Okn N V (succ n) := by
    intro n h
    have ex : ∃ W, R n (s n) W := by
      by_cases hm : Mv N (fun j => stS N (V j)) n (en n)
      · obtain ⟨τ, Q, W, h1, h2, h3, h4, h5, h6⟩ := nxt_ex dRs hD hN fr h hm
        obtain ⟨z, z0, z1, -⟩ := mk6 (V n) Q Q Q Q Q
        have gi : Inj (Ops.cp 1 τ) := by
          rw [h1.2.1]; exact fun i j hij hj e => (st_inv hD hN h.1).1.lin.irr _ (e ▸ hm.1.2.2.1 i j hij hj)
        refine ⟨W, .inl ⟨(cong _ _).2 hm, z, τ, ?_⟩⟩
        rw [self, z0, z1]
        exact ⟨rfl, h1, h2, (TR_iff gi).2 h3, ⟨h4, h6⟩, h5.symm⟩
      · exact ⟨_, .inr ⟨fun g => hm ((cong _ _).1 g), rfl⟩⟩
    have hR := hf n (s n) ex
    rw [← V1] at hR
    have st : Stp N V (en n) n ∧ ∀ x, nw (V (succ n)) x → Rs x → nw (V n) x := by
      rcases hR with ⟨hm, z, τ, h0, h1, h2, h3, ⟨h4, h6⟩, h5⟩ | ⟨hm, h1⟩
      · have hm := (cong _ _).1 hm
        rw [self] at h0 h2 h3 h6
        rw [h0] at h5
        have gi : Inj (Ops.cp 1 τ) := by
          rw [h1.2.1]; exact fun i j hij hj e => (st_inv hD hN h.1).1.lin.irr _ (e ▸ hm.1.2.2.1 i j hij hj)
        exact ⟨.inl ⟨hm, τ, _, h1, h2, (TR_iff gi).1 h3, h4, h5.symm⟩, h6⟩
      · rw [self] at h1
        exact ⟨.inr ⟨fun g => hm ((cong _ _).2 g), h1⟩, fun x hx _ => h1 ▸ hx⟩
    refine ⟨st, ?_⟩
    obtain ⟨hS, hH⟩ := h
    rcases st.1 with ⟨hm, τ, Q, h1, h2, h3, h4, h5⟩ | ⟨-, h1⟩
    · obtain ⟨hI, -⟩ := st_inv hD hN hS
      have dat := mv_dat hN (S := fun j => stS N (V j)) hI hH hm h1 h2.1 (fun x hx => (h2.2.1 x hx).1) h2.2.2
      have hO := task_ok hI.laws hI.lin dat h3
      refine ⟨h4, fun j hj => ?_⟩
      rcases le_succ.1 hj with hj | rfl
      · rw [h5]; exact (hH j hj).ins hI.laws hI.lin hO
      · exact HisM.self (st_inv hD hN h4).1.lin
    · refine ⟨by rw [h1]; exact hS, fun j hj => ?_⟩
      rcases le_succ.1 hj with hj | rfl
      · rw [h1]; exact hH j hj
      · rw [h1]; exact HisM.self (st_inv hD hN hS).1.lin
  have dO : Dn₁ (Okn N V) := by
    have dl : Dn₂ (Le (M := M)) := by show Dn₂ fun j n : Num M => Le j n; unfold Le; dn
    have k : ∀ {A : Num M → Prop} {B : Num M → Num M → Prop}, Dn₁ A → Dn₂ B → Dn₁ fun n => A (V n) ∧ ∀ j, Le j n → B n j := by intro A B hA hB; dn
    exact k (dn_sta hD) (dn_his (s3.comp dV) (s3.comp dV))
  have ok : ∀ n, Okn N V n := Dn₁.ind dO ⟨by rw [V0]; exact h0, fun j hj => by rw [le_zero hj]; exact HisM.self (st_inv hD hN (by rw [V0]; exact h0)).1.lin⟩ fun n h => (step n h).2
  refine ⟨V, dV, V0, fun n => ⟨ok n, (step n (ok n)).1.1⟩, ?_⟩
  have dnw : Dn₂ (nw (α := Num M)) := by show Dn₂ fun V x : Num M => nw V x; unfold nw; dn
  exact Dn₁.ind (R := fun n => ∀ x, nw (V n) x → Rs x → nw V₀ x) (by dn) (fun x hx _ => V0 ▸ hx) fun n ih x hx rx => ih x ((step n (ok n)).1.2 x hx rx) rx

/-! ### 2. Earlier and later stages -/

/-- P is a part of K with the same relations. -/
def Ext (P K : Sr (Num M)) : Prop :=
  (∀ x, P.E x → K.E x) ∧ (∀ x y, P.E x → P.E y → (K.lt x y ↔ P.lt x y)) ∧ (∀ x l, P.E x → PT P l → (K.R1 x l ↔ P.R1 x l)) ∧ ∀ x y, P.E y → (K.R2 x y ↔ P.R2 x y)
theorem Ext.pt {P : Sr (Num M)} (h : Ext P K) (hl : PT P l) : PT K l :=
  ⟨fun i hi => h.1 _ (hl.1 i hi), fun i j hj hij => (hl.2 i j hj hij).imp_right (h.2.1 _ _ (hl.1 j hj) (hl.1 i (lt_tr _ _ _ hij hj))).2⟩
theorem Ext.ins {P : Sr (Num M)} (h : Ext P K) (hW : Lw K) (hL : LinS K) (hO : Ok K Q) : Ext P (Ins K Q) :=
  ⟨fun x hx => .inl (h.1 x hx), fun x y hx hy => (old_lt hL hO (h.1 _ hx) (h.1 _ hy)).trans (h.2.1 _ _ hx hy),
    fun x l hx hl => (old_R1 hW hL hO (h.1 _ hx) (h.pt hl)).trans (h.2.2.1 _ _ hx hl), fun x y hy => (old_R2 hW hL hO (h.1 _ hy)).trans (h.2.2.2 _ _ hy)⟩
theorem Ext.rfl (P : Sr (Num M)) : Ext P P := ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
theorem dn_ext {A B : Num M → Sr (Num M)} (h : Dn3 A) (h' : Dn3 B) : Dn₂ fun z v => Ext (A z) (B v) := by
  have p := dn3_PT h.E h.lt
  have k : ∀ {e e' q : Num M → Num M → Prop} {l l' r r' s s' : Num M → Num M → Num M → Prop}, Dn₂ e → Dn₂ e' → Dn₂ q → Dn₃ l → Dn₃ l' → Dn₃ r → Dn₃ r' → Dn₃ s → Dn₃ s' →
      Dn₂ fun z v => (∀ x, e z x → e' v x) ∧ (∀ x y, e z x → e z y → (l' v x y ↔ l z x y)) ∧ (∀ x t, e z x → q z t → (r' v x t ↔ r z x t)) ∧ ∀ x y, e z y → (s' v x y ↔ s z x y) := by
    intros; dn
  exact k h.E h'.E p h.lt h'.lt h.R1 h'.R1 h.R2 h'.R2

/-- V is the sequence of the stages of C(V₀/N), for some enumeration of the data in which all data occur again and again. (That the enumeration is free makes the notion
invariant under a change of names, `RenM`.) -/
structure Run (N : Sr (Num M)) (V₀ : Num M) (V : Num M → Num M) : Prop where
  dN : DnS N
  gd : GdM N
  dt : Dt₁ V
  z : V (zero M) = V₀
  ok : ∀ n, Okn N V n
  ex : ∃ e, Dt₁ e ∧ (∀ t m, ∃ n, below m n ∧ Cmp t (e n)) ∧ ∀ n, Stp N V (e n) n
/-- The enumeration. -/
noncomputable def Run.e (h : Run N V₀ V) : Num M → Num M := h.ex.choose
theorem Run.dt_e (h : Run N V₀ V) : Dt₁ h.e := h.ex.choose_spec.1
theorem Run.fair (h : Run N V₀ V) : ∀ t m, ∃ n, below m n ∧ Cmp t (h.e n) := h.ex.choose_spec.2.1
theorem Run.st (h : Run N V₀ V) (n : Num M) : Stp N V (h.e n) n := h.ex.choose_spec.2.2 n
/-- Stage n. -/
noncomputable abbrev sg' (N : Sr (Num M)) (V : Num M → Num M) (n : Num M) : Sr (Num M) := stS N (V n)

/-- The union of the stages. -/
def frS (N : Sr (Num M)) (V : Num M → Num M) : Sr (Num M) where
  E x := ∃ n, (stS N (V n)).E x
  lt x y := ∃ n, (stS N (V n)).lt x y
  R1 x l := ∃ n, (stS N (V n)).R1 x l
  R2 x y := ∃ n, (stS N (V n)).R2 x y
  G := N.G

/-- The invariant without `bas`. -/
structure InvF (N K : Sr (Num M)) : Prop where
  laws : Lw K
  lin : LinS K
  gE : ∀ x, N.G x → N.E x
  E : ∀ x, N.E x → K.E x
  lt : ∀ x y, N.E y → (K.lt x y ↔ N.lt x y)
  up : ∀ x y, N.E x → K.E y → ¬ N.E y → K.lt x y
  a1 : ∀ x l, N.E x → PT N l → (K.R1 x l ↔ N.R1 x l)
  a2 : ∀ x y, N.E y → (K.R2 x y ↔ N.R2 x y)
  gd : ∀ x l, N.G x → PT K l → LL K.lt (Ops.sg x) l → K.R1 x l
  ng : ∀ x y, N.E x → K.E y → ¬ N.E y → K.R1 x (Ops.sg y) → N.G x

namespace Run
variable (h : Run N V₀ V)
include h

theorem inv (n : Num M) : InvM N (stS N (V n)) := (st_inv h.dN h.gd (h.ok n).1).1
theorem dn3 : Dn3 fun n => stS N (V n) := (dn3_st h.dN).comp h.dt
/-- What a successful step is. -/
theorem suc (hm : Mv N (fun j => stS N (V j)) n (h.e n)) : ∃ τ Q, Cmp (h.e n) τ ∧ Dat (stS N (V n)) (Ops.cp 0 τ) (Ops.cp 1 τ) (Ops.cp 5 τ) (Ops.cp 2 τ) (fun g => Ops.mem g (Ops.cp 4 τ)) ∧
    TT (stS N (V n)) τ Q ∧ Ok (stS N (V n)) Q ∧ stS N (V (succ n)) = Ins (stS N (V n)) Q := by
  rcases h.st n with ⟨-, τ, Q, h1, h2, h3, h4, h5⟩ | ⟨g, -⟩
  · have hI := h.inv n
    have dat := mv_dat h.gd (S := fun j => stS N (V j)) hI (h.ok n).2 hm h1 h2.1 (fun x hx => (h2.2.1 x hx).1) h2.2.2
    exact ⟨τ, Q, h1, dat, h3, task_ok hI.laws hI.lin dat h3, h5⟩
  · exact absurd hm g
theorem ext (hj : Le j n) : Ext (stS N (V j)) (stS N (V n)) := by
  have a3 : Dn₂ (M := M) Ops.lt := dn_below
  have dl : Dn₂ (Le (M := M)) := by show Dn₂ fun j n : Num M => Le j n; unfold Le; dn
  have k := dn_ext h.dn3 h.dn3
  revert hj
  refine Dn₁.ind (R := fun n => Le j n → Ext (stS N (V j)) (stS N (V n))) (.imp (Dn.rel₂ dl (.const _ _) (.last _)) (Dn.rel₂ k (.const _ _) (.last _))) (fun hj => ?_) (fun n ih hj => ?_) n
  · rw [le_zero hj]; exact .rfl _
  · rcases le_succ.1 hj with hj | rfl
    · by_cases hm : Mv N (fun j => stS N (V j)) n (h.e n)
      · obtain ⟨τ, Q, -, -, -, hO, e⟩ := h.suc hm
        rw [e]; exact (ih hj).ins (h.inv n).laws (h.inv n).lin hO
      · rcases h.st n with ⟨g, -⟩ | ⟨-, e⟩
        · exact absurd g hm
        · rw [e]; exact ih hj
    · exact .rfl _
theorem mE (hj : Le j n) (g : (stS N (V j)).E x) : (stS N (V n)).E x := (h.ext hj).1 x g
theorem mL (hj : Le j n) (g : (stS N (V j)).lt x y) : (stS N (V n)).lt x y := ((h.ext hj).2.1 _ _ ((h.inv j).lin.s _ _ g).1 ((h.inv j).lin.s _ _ g).2).2 g
theorem m1 (hj : Le j n) (g : (stS N (V j)).R1 x l) : (stS N (V n)).R1 x l := ((h.ext hj).2.2.1 _ _ ((h.inv j).laws.s1 _ _ g).1 ((h.inv j).laws.s1 _ _ g).2.1).2 g
theorem m2 (hj : Le j n) (g : (stS N (V j)).R2 x y) : (stS N (V n)).R2 x y := ((h.ext hj).2.2.2 _ _ ((h.inv j).laws.s2 _ _ g).2.1).2 g

theorem fL (hx : (stS N (V n)).E x) (hy : (stS N (V n)).E y) : (frS N V).lt x y ↔ (stS N (V n)).lt x y := by
  refine ⟨fun ⟨m, g⟩ => ?_, fun g => ⟨n, g⟩⟩
  rcases le_tot n m with k | k
  · exact ((h.ext k).2.1 _ _ hx hy).1 g
  · exact h.mL k g
theorem f1 (hx : (stS N (V n)).E x) (hl : PT (stS N (V n)) l) : (frS N V).R1 x l ↔ (stS N (V n)).R1 x l := by
  refine ⟨fun ⟨m, g⟩ => ?_, fun g => ⟨n, g⟩⟩
  rcases le_tot n m with k | k
  · exact ((h.ext k).2.2.1 _ _ hx hl).1 g
  · exact h.m1 k g
theorem f2 (hy : (stS N (V n)).E y) : (frS N V).R2 x y ↔ (stS N (V n)).R2 x y := by
  refine ⟨fun ⟨m, g⟩ => ?_, fun g => ⟨n, g⟩⟩
  rcases le_tot n m with k | k
  · exact ((h.ext k).2.2.2 _ _ hy).1 g
  · exact h.m2 k g
/-- Finitely many points lie in one stage. -/
theorem fin (l : Num M) (g : ∀ i, below i (Ops.ln l) → (frS N V).E (Ops.gt l i)) : ∃ n, ∀ m, Le n m → ∀ i, below i (Ops.ln l) → (stS N (V m)).E (Ops.gt l i) := by
  have k := h.dn3.E
  have a2 := dt_gt (M := M)
  obtain ⟨c, c1, c2⟩ := choose_ex (R := fun i n => (stS N (V n)).E (Ops.gt l i)) (Dn.rel₂ k (.last _) (.fn₂ a2 (.const _ _) (Dt.last _).wk)) (Ops.ln l) g
  have c1 : Ops.ln c = Ops.ln l := c1
  have c2 : ∀ i, below i (Ops.ln l) → (stS N (V (Ops.gt c i))).E (Ops.gt l i) := c2
  obtain ⟨b, hb⟩ := bd_l c
  exact ⟨b, fun m hm i hi => h.mE (Le.trans (.inr (lt_tr _ _ _ (lt_sg _) (hb i (by rw [c1]; exact hi)))) hm) (c2 i hi)⟩
theorem fin' (l : Num M) (g : ∀ x, Ops.mem x l → (frS N V).E x) : ∃ n, ∀ m, Le n m → ∀ x, Ops.mem x l → (stS N (V m)).E x := by
  obtain ⟨n, hn⟩ := h.fin l fun i hi => g _ ((mem_pl _ _).2 ⟨i, hi, rfl⟩)
  exact ⟨n, fun m hm x hx => by obtain ⟨i, i1, rfl⟩ := (mem_pl _ _).1 hx; exact hn m hm i i1⟩
theorem pt_n (hE : ∀ i, below i (Ops.ln l) → (stS N (V n)).E (Ops.gt l i)) (hl : PT (frS N V) l) : PT (stS N (V n)) l :=
  ⟨hE, fun i j hj hij => (hl.2 i j hj hij).imp_right (h.fL (hE j hj) (hE i (lt_tr _ _ _ hij hj))).1⟩
omit h in
theorem pt_f (hl : PT (stS N (V n)) l) : PT (frS N V) l := ⟨fun i hi => ⟨n, hl.1 i hi⟩, fun i j hj hij => (hl.2 i j hj hij).imp_right fun g => ⟨n, g⟩⟩
theorem ll_n {l'} (hE : ∀ i, below i (Ops.ln l) → (stS N (V n)).E (Ops.gt l i)) (hE' : ∀ i, below i (Ops.ln l') → (stS N (V n)).E (Ops.gt l' i)) :
    LL (frS N V).lt l l' ↔ LL (stS N (V n)).lt l l' :=
  ⟨LL_mono fun i hi hi' => (h.fL (hE i hi) (hE' i hi')).1, LL_mono fun _ _ _ g => ⟨n, g⟩⟩

theorem dnF : DnS (frS N V) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.dn3
  have k : ∀ {e : Num M → Num M → Prop} {l r s : Num M → Num M → Num M → Prop}, Dn₂ e → Dn₃ l → Dn₃ r → Dn₃ s →
      (Dn₁ fun x => ∃ n, e n x) ∧ (Dn₂ fun x y => ∃ n, l n x y) ∧ (Dn₂ fun x y => ∃ n, r n x y) ∧ Dn₂ fun x y => ∃ n, s n x y := by
    intros; refine ⟨?_, ?_, ?_, ?_⟩ <;> dn
  obtain ⟨a, b, c, d⟩ := k h1 h2 h3 h4
  exact ⟨a, b, c, d, h.dN.G⟩

/-- **The union satisfies the laws and the invariant.** -/
theorem invF : InvF N (frS N V) := by
  have mx : ∀ n m : Num M, ∃ k, Le n k ∧ Le m k := fun n m => (le_tot n m).elim (fun h => ⟨m, h, .inl rfl⟩) fun h => ⟨n, .inl rfl, h⟩
  have I := h.inv
  have sE : ∀ {x n}, (stS N (V n)).E x → ∀ i, below i (Ops.ln (Ops.sg x)) → (stS N (V n)).E (Ops.gt (Ops.sg x) i) := fun g i hi => by rwa [gt_sg _ _ hi]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, h.gd.gE, fun x hx => ⟨zero M, (I _).E _ hx⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l ⟨n, g⟩
    obtain ⟨a, b, c⟩ := (I n).laws.s1 _ _ g
    exact ⟨⟨n, a⟩, pt_f b, (h.ll_n (sE a) b.1).2 c⟩
  · rintro x y ⟨n, g⟩
    obtain ⟨a, b, c⟩ := (I n).laws.s2 _ _ g
    exact ⟨⟨n, a⟩, ⟨n, b⟩, ⟨n, c⟩⟩
  · rintro x l t ⟨n, g⟩ hl hx hlt
    obtain ⟨m, hm⟩ := h.fin l hl.1
    obtain ⟨k, k1, k2⟩ := mx n m
    have g := h.m1 k1 g
    obtain ⟨a, b, -⟩ := (I k).laws.s1 _ _ g
    have lE := hm k k2
    exact ⟨k, (I k).laws.btw _ _ _ g (h.pt_n lE hl) ((h.ll_n (sE a) lE).1 hx) (hlt.imp_right (h.ll_n lE b.1).1)⟩
  · rintro x y ⟨n, g⟩; exact ⟨n, (I n).laws.sub _ _ g⟩
  · rintro x y l ⟨n, g⟩ ⟨m, g'⟩
    obtain ⟨k, k1, k2⟩ := mx n m
    exact ⟨k, (I k).laws.tr1 _ _ _ (h.m1 k1 g) (h.m1 k2 g')⟩
  · rintro x y l ⟨n, g⟩ ⟨m, g'⟩
    obtain ⟨k, k1, k2⟩ := mx n m
    exact ⟨k, (I k).laws.tr2 _ _ _ (h.m2 k1 g) (h.m2 k2 g')⟩
  · rintro x y z ⟨n, g⟩ ⟨m, g'⟩ hxy
    obtain ⟨k, k1, k2⟩ := mx n m
    have g := h.m2 k1 g
    have g' := h.m1 k2 g'
    exact ⟨k, (I k).laws.mix _ _ _ g g' ((h.fL ((I k).laws.s2 _ _ g).1 ((I k).laws.s1 _ _ g').1).1 hxy)⟩
  · rintro x y ⟨n, g⟩; exact ⟨⟨n, ((I n).lin.s _ _ g).1⟩, ⟨n, ((I n).lin.s _ _ g).2⟩⟩
  · rintro x ⟨n, g⟩; exact (I n).lin.irr _ g
  · rintro x y z ⟨n, g⟩ ⟨m, g'⟩
    obtain ⟨k, k1, k2⟩ := mx n m
    exact ⟨k, (I k).lin.tr _ _ _ (h.mL k1 g) (h.mL k2 g')⟩
  · rintro x y ⟨n, g⟩ ⟨m, g'⟩
    obtain ⟨k, k1, k2⟩ := mx n m
    exact ((I k).lin.tot _ _ (h.mE k1 g) (h.mE k2 g')).imp_right (Or.imp (fun g => ⟨k, g⟩) fun g => ⟨k, g⟩)
  · intro x y hy
    refine ⟨fun ⟨n, g⟩ => ((I n).lt _ _ hy).1 g, fun g => ⟨zero M, ((I _).lt _ _ hy).2 g⟩⟩
  · rintro x y hx ⟨n, hy⟩ hy'; exact ⟨n, (I n).up _ _ hx hy hy'⟩
  · exact fun x l hx hl => ⟨fun ⟨n, g⟩ => ((I n).a1 _ _ hx hl).1 g, fun g => ⟨zero M, ((I _).a1 _ _ hx hl).2 g⟩⟩
  · exact fun x y hy => ⟨fun ⟨n, g⟩ => ((I n).a2 _ _ hy).1 g, fun g => ⟨zero M, ((I _).a2 _ _ hy).2 g⟩⟩
  · intro x l hx hl g
    obtain ⟨n, hn⟩ := h.fin l hl.1
    have lE := hn n (.inl rfl)
    exact ⟨n, (I n).gd _ _ hx (h.pt_n lE hl) ((h.ll_n (sE ((I n).E _ (h.gd.gE _ hx))) lE).1 g)⟩
  · rintro x y hx ⟨n, hy⟩ hy' ⟨m, g⟩
    obtain ⟨k, k1, k2⟩ := mx n m
    exact (I k).ng _ _ hx (h.mE k1 hy) hy' (h.m1 k2 g)
end Run

#print axioms run_ex
#print axioms Run.invF
end QiOutside
