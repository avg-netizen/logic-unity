import LegalM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Lemma 3 in a model of ACA₀** (compare `pt_induction`, `rs`, `Cert`, `good_reflect`): if the good points of S have certificates and all other relations reflect, then relation 1
reflects at the good points, too. "Relation 1 reflects" is arithmetical, since realizations are finite maps (`ref1_iff`), and arithmetical induction along the lists over a
well-order is available (`list_ind`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S : Sr (Num M)} {V f g k : Num M → Num M} {V₀ W Q F G U B d v x y l t w τ n m j a b c H H₀ : Num M} {D P : Num M → Prop}

/-! ### 1. Induction along the lists -/

theorem wf_ind (hD : DnS S) (hW : WfM S) (hL : LinS S) (dP : Dn₁ P) (h : ∀ x, S.E x → (∀ y, S.lt y x → P y) → P x) : ∀ x, S.E x → P x := by
  intro x hx
  by_contra hn
  obtain ⟨y, y1, y2, y3⟩ := hW (fun x => ¬ P x) (by dn) ⟨x, hx, hn⟩
  exact y2 (h y y1 fun z hz => by by_contra k; exact y3 z (hL.s _ _ hz).1 k hz)

/-- **Induction along the non-increasing lists over a well-order**, for arithmetical predicates. -/
theorem list_ind (hD : DnS S) (hW : WfM S) (hL : LinS S) (dP : Dn₁ P) (h : ∀ l, PT S l → (∀ l', PT S l' → LL S.lt l' l → P l') → P l) : ∀ l, PT S l → P l := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  have s1 := hD.E; have s2 := hD.lt
  have dT : Dn₁ (PT S) := by show Dn₁ fun l => PT S l; unfold PT; dn
  have dL : Dn₂ (LL S.lt) := by show Dn₂ fun l l' => LL S.lt l l'; unfold LL; dn
  let A : Num M → Prop := fun l => ∀ l', PT S l' → LL S.lt l' l → P l'
  have dA : Dn₁ A := by show Dn₁ fun l => ∀ l', PT S l' → LL S.lt l' l → P l'; dn
  have ds : Dt₁ (M := M) succ := dt_succ
  let J : Num M → Prop := fun x => ∀ l, A l → PT S (Sn l x) → A (Sn l x)
  have dJ : Dn₁ J := by show Dn₁ fun x => ∀ l, A l → PT S (Sn l x) → A (Sn l x); dn
  -- from the beginning q of l' to l'
  have go : ∀ l' q, PT S l' → A q → Le (Ops.ln q) (Ops.ln l') → (∀ i, below i (Ops.ln q) → Ops.gt q i = Ops.gt l' i) → (∀ i, Le (Ops.ln q) i → below i (Ops.ln l') → J (Ops.gt l' i)) → A l' := by
    intro l' q hl hq h1 h2 h3
    have dl : Dn₂ (Le (M := M)) := by show Dn₂ fun j n : Num M => Le j n; unfold Le; dn
    have key : ∀ n, Le (Ops.ln q) n → Le n (Ops.ln l') → ∃ r, Ops.ln r = n ∧ (∀ i, below i n → Ops.gt r i = Ops.gt l' i) ∧ A r := by
      have base : ∃ r, Ops.ln r = Ops.ln q ∧ (∀ i, below i (Ops.ln q) → Ops.gt r i = Ops.gt l' i) ∧ A r := ⟨q, rfl, h2, hq⟩
      refine Dn₁.ind (R := fun n => Le (Ops.ln q) n → Le n (Ops.ln l') → ∃ r, Ops.ln r = n ∧ (∀ i, Ops.lt i n → Ops.gt r i = Ops.gt l' i) ∧ A r) (by dn) (fun g _ => by
        rw [← le_zero g]; exact base) fun n ih g g' => ?_
      rcases le_succ.1 g with g | g
      swap
      · rw [← g]; exact base
      have nl : below n (Ops.ln l') := g'.elim (fun e => e ▸ below_succ.2 (.inr rfl)) fun g' => lt_tr _ _ _ (below_succ.2 (.inr rfl)) g'
      obtain ⟨r, r1, r2, r3⟩ := ih g (.inr nl)
      have e1 : Ops.ln (Sn r (Ops.gt l' n)) = succ n := (Ln_Sn _ _).trans (congrArg succ r1)
      have e2 : ∀ i, below i (succ n) → Ops.gt (Sn r (Ops.gt l' n)) i = Ops.gt l' i := fun i hi => by
        rcases below_succ.1 hi with k | k
        · exact (Gt_Sn _ _ _ (show below i (Ops.ln r) by rw [r1]; exact k)).trans (r2 i k)
        · rw [k]
          have := Gt_Sn_last r (Ops.gt l' n)
          rwa [show Ln r = n from r1] at this
      have le : ∀ i, below i (succ n) → below i (Ops.ln l') := fun i hi => (below_succ.1 hi).elim (fun k => lt_tr _ _ _ k nl) fun k => k ▸ nl
      refine ⟨_, e1, e2, h3 n g nl r r3 ⟨fun i hi => ?_, fun i j hj hij => ?_⟩⟩
      · rw [e1] at hi; rw [e2 i hi]; exact hl.1 i (le i hi)
      · rw [e1] at hj; rw [e2 j hj, e2 i (lt_tr _ _ _ hij hj)]; exact hl.2 i j (le j hj) hij
    obtain ⟨r, r1, r2, r3⟩ := key _ h1 (.inl rfl)
    rwa [l_ext r l' r1 fun i hi => r2 i (r1 ▸ hi)] at r3
  have PA : ∀ l, PT S l → A l → P l := fun l hl k => h l hl k
  -- each point may be appended
  have hJ : ∀ x, S.E x → J x := wf_ind hD hW hL dJ fun x hx ih l hl hx' l' hl' hlt => by
    have e1 : Ops.ln (Sn l x) = succ (Ops.ln l) := Ln_Sn _ _
    have e2 : ∀ i, below i (Ops.ln l) → Ops.gt (Sn l x) i = Ops.gt l i := fun i hi => Gt_Sn _ _ _ hi
    have e3 : Ops.gt (Sn l x) (Ops.ln l) = x := Gt_Sn_last _ _
    obtain ⟨i, k1, k2, k3⟩ := hlt
    rw [e1] at k2
    rcases below_succ.1 k2 with k | k
    · exact hl l' hl' ⟨i, fun j hj => (k1 j hj).trans (e2 j (lt_tr _ _ _ hj k)), k, k3.imp_right fun k3 => ⟨k3.1, by rw [← e2 i k]; exact k3.2⟩⟩
    · rw [k] at k1 k3
      have pre : ∀ j, below j (Ops.ln l) → Ops.gt l j = Ops.gt l' j := fun j hj => ((k1 j hj).trans (e2 j hj)).symm
      rcases k3 with k3 | ⟨k3, k4⟩
      · rw [← l_ext l l' k3 pre]
        exact PA l (l_ext l l' k3 pre ▸ hl') hl
      · rw [e3] at k4
        refine PA l' hl' (go l' l hl' hl (.inr k3) pre fun j hj hj' => ih _ ?_)
        rcases hj with hj | hj
        · rw [← hj]; exact k4
        · exact (hl'.2 _ _ hj' hj).elim (fun e => e ▸ k4) fun q => hL.tr _ _ _ q k4
  intro l hl
  obtain ⟨o, ho⟩ : ∃ o : Num M, Ops.ln o = zero M := Ln_nil
  refine PA l hl (go l o hl (fun l' _ k => ?_) (by rw [ho]; exact zero_le _) (fun i hi => absurd (ho ▸ hi) (not_below_zero _)) fun i _ hi => hJ _ (hl.1 i hi))
  obtain ⟨i, -, k2, -⟩ := k
  exact absurd (ho ▸ k2) (not_below_zero _)

/-! ### 2. Relation 1 reflects: an arithmetical form -/

theorem Rl.congr (h : Rl S W f) (hT : Tw W) (hf : Dt₁ f) (hg : Dt₁ g) (e1 : ∀ x, nw W x → g x = f x) (e2 : ∀ x, ¬ nw W x → g x = x) : Rl S W g ∧ ∀ x t, p1 W x t → mp g t = mp f t := by
  have ep : ∀ x, Pm W x → g x = f x := fun x hx => (e2 x hx.1).trans (h.fx x hx).symm
  have em : ∀ x t, p1 W x t → mp g t = mp f t := fun x t k => mp_cong hg hf fun i hi => by
    by_cases q : nw W (Ops.gt t i)
    · exact e1 _ q
    · exact ep _ ⟨q, .inr ⟨x, t, i, k, hi, rfl⟩⟩
  refine ⟨⟨fun x hx => e1 x hx ▸ h.E x hx, fun x y k => ?_, fun x t k => ?_, fun x y k => ?_, fun x y k => ?_, fun x hx => e2 x hx.1⟩, em⟩
  · rw [e1 x (ql_mem' k).1, e1 y (ql_mem' k).2]; exact h.lt _ _ k
  · rw [e1 x (hT.w1 _ _ k), em x t k]; exact h.r1 _ _ k
  · rw [e1 x (hT.w2 _ _ k).1, e1 y (hT.w2 _ _ k).2]; exact h.r2 _ _ k
  · rw [ep x ⟨(hT.wx _ _ k).1, .inl ⟨y, k⟩⟩, e1 y (hT.wx _ _ k).2]; exact h.rx _ _ k

/-- `Ref1`, with numbers for the maps. -/
def RefN (S : Sr (Num M)) (a b : Num M) : Prop :=
  ∀ W τ, Tw W → (∀ x, Pm W x → S.lt x a) → Rl S W (fv τ) → (∀ x, nw W x → (fv τ x = a ∨ S.lt a (fv τ x)) ∧ LL S.lt (Ops.sg (fv τ x)) b) → (∀ x t, p1 W x t → LL S.lt (mp (fv τ) t) b) →
    ∀ H, (∀ h, Ops.mem h H → S.lt h a) → ∃ τ', Rl S W (fv τ') ∧ ∀ x, nw W x → S.lt (fv τ' x) a ∧ ∀ h, Ops.mem h H → S.lt h (fv τ' x)

theorem ref1_iff : Ref1 S a b ↔ RefN S a b := by
  constructor
  · intro h W τ hT hP r hb ht H hH
    obtain ⟨f, df, rf, hf⟩ := h W _ hT hP (dt_fv₁ τ) r hb ht H hH
    obtain ⟨τ', e1, e2⟩ := num_ex df (Ops.cp 1 W)
    exact ⟨τ', (rf.congr hT df (dt_fv₁ _) e1 e2).1, fun x hx => by rw [e1 x hx]; exact hf x hx⟩
  · intro h W f hT hP df r hb ht H hH
    obtain ⟨τ, e1, e2⟩ := num_ex df (Ops.cp 1 W)
    obtain ⟨r', em⟩ := r.congr hT df (dt_fv₁ _) e1 e2
    obtain ⟨τ', r1, r2⟩ := h W τ hT hP r' (fun x hx => by rw [e1 x hx]; exact hb x hx) (fun x t k => by rw [em x t k]; exact ht x t k) H hH
    exact ⟨_, dt_fv₁ _, r1, r2⟩

/-! The parts of these forms are arithmetical. -/
theorem dn_nw : Dn₂ (nw (α := Num M)) := by
  have a4 := dn_mem (M := M); have c1 := dt_cp (M := M) 1
  show Dn₂ fun V x : Num M => nw V x; unfold nw; dn
theorem dn_p1 : Dn₃ (p1 (α := Num M)) := by
  have a4 := dn_mem (M := M); have a7 := dt_pr (M := M); have c2 := dt_cp (M := M) 2
  show Dn₃ fun V x t : Num M => p1 V x t; unfold p1; dn
theorem dn_LLr (hD : DnS S) : Dn₂ (LL S.lt) := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below; have s2 := hD.lt
  show Dn₂ fun l l' => LL S.lt l l'; unfold LL; dn
theorem dn_tpr : Dn₂ (Pm (M := M)) ∧ Dn₁ (Tw (M := M)) ∧ ∀ {S : Sr (Num M)}, DnS S → Dn₂ fun W τ => Rl S W (fv τ) := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below; have a4 := dn_mem (M := M); have a6 := dt_fv (M := M)
  have a7 := dt_pr (M := M); have c1 := dt_cp (M := M) 1; have c3 := dt_cp (M := M) 3; have c4 := dt_cp (M := M) 4
  have q0 := dn_nw (M := M); have q2 := dn_p1 (M := M)
  have q1 : Dn₃ (ql (α := Num M)) := by show Dn₃ fun V x y : Num M => ql V x y; unfold ql; dn
  have q3 : Dn₃ (p2 (α := Num M)) := by show Dn₃ fun V x t : Num M => p2 V x t; unfold p2; dn
  have q4 : Dn₃ (px (α := Num M)) := by show Dn₃ fun V x t : Num M => px V x t; unfold px; dn
  have pm : Dn₂ (Pm (M := M)) := by show Dn₂ fun V x : Num M => Pm V x; unfold Pm; dn
  refine ⟨pm, ?_, fun {S} hD => ?_⟩
  · refine Dn.congr (show Dn₁ fun W : Num M => (∀ x t, p1 W x t → nw W x) ∧ (∀ x y, p2 W x y → nw W x ∧ nw W y) ∧ ∀ x y, px W x y → ¬ nw W x ∧ nw W y by dn) fun d =>
      ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
  · obtain ⟨s1, s2, s3, s4, -⟩ := hD
    have mv := dt_mv (M := M)
    have k : ∀ {v : Num M → Num M → Num M}, Dt₂ v → Dn₂ fun W τ => (∀ x, nw W x → S.E (fv τ x)) ∧ (∀ x y, ql W x y → S.lt (fv τ x) (fv τ y)) ∧ (∀ x t, p1 W x t → S.R1 (fv τ x) (v τ t)) ∧
        (∀ x y, p2 W x y → S.R2 (fv τ x) (fv τ y)) ∧ (∀ x y, px W x y → S.R2 (fv τ x) (fv τ y)) ∧ ∀ x, Pm W x → fv τ x = x := by
      intro v hv
      refine .and ?_ (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_)))) <;> dn
    exact Dn.congr (k mv) fun d => ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

theorem dn_refN (hD : DnS S) : Dn₂ (RefN S) := by
  have a3 : Dn₂ (M := M) Ops.lt := dn_below; have a4 := dn_mem (M := M); have a5 := dt_sg (M := M); have a6 := dt_fv (M := M); have q0 := dn_nw (M := M); have q2 := dn_p1 (M := M)
  have dL := dn_LLr hD
  obtain ⟨pm, tw, rl⟩ := dn_tpr (M := M)
  have rl := rl hD
  have s2 := hD.lt
  have k : ∀ {v : Num M → Num M → Num M} {R : Num M → Num M → Prop}, Dt₂ v → Dn₂ R → Dn₂ fun a b => ∀ W τ, Tw W → (∀ x, Pm W x → S.lt x a) → R W τ →
      (∀ x, nw W x → (fv τ x = a ∨ S.lt a (fv τ x)) ∧ LL S.lt (Ops.sg (fv τ x)) b) → (∀ x t, p1 W x t → LL S.lt (v τ t) b) →
      ∀ H, (∀ h, Ops.mem h H → S.lt h a) → ∃ τ', R W τ' ∧ ∀ x, nw W x → S.lt (fv τ' x) a ∧ ∀ h, Ops.mem h H → S.lt h (fv τ' x) := by
    intro v R hv hR; dn
  exact k (dt_mv (M := M)) rl

/-! ### 3. Relation 2 reflects, copies upwards: arithmetical forms -/

/-- `Ref2`, with numbers for the maps. -/
def Rf2N (S : Sr (Num M)) (a b : Num M) : Prop :=
  ∀ W τ, Tw W → (∀ x, Pm W x → S.lt x a) → Rl S W (fv τ) → (∀ x, nw W x → (fv τ x = a ∨ S.lt a (fv τ x)) ∧ S.lt (fv τ x) b) →
    ∀ H, (∀ h, Ops.mem h H → S.lt h a) → ∃ τ', Rl S W (fv τ') ∧ (∀ x, nw W x → S.lt (fv τ' x) a ∧ ∀ h, Ops.mem h H → S.lt h (fv τ' x)) ∧
      ∀ x, nw W x → S.R1 (fv τ x) (Ops.sg b) → S.R1 (fv τ' x) (Ops.sg a)

theorem ref2_iff : Ref2 S a b ↔ Rf2N S a b := by
  constructor
  · intro h W τ hT hP r hb H hH
    obtain ⟨f, ⟨df, rf, hf⟩, mk⟩ := h W _ hT hP (dt_fv₁ τ) r hb H hH
    obtain ⟨τ', e1, e2⟩ := num_ex df (Ops.cp 1 W)
    exact ⟨τ', (rf.congr hT df (dt_fv₁ _) e1 e2).1, fun x hx => by rw [e1 x hx]; exact hf x hx, fun x hx q => by rw [e1 x hx]; exact mk x hx q⟩
  · intro h W f hT hP df r hb H hH
    obtain ⟨τ, e1, e2⟩ := num_ex df (Ops.cp 1 W)
    obtain ⟨τ', r1, r2, r3⟩ := h W τ hT hP (r.congr hT df (dt_fv₁ _) e1 e2).1 (fun x hx => by rw [e1 x hx]; exact hb x hx) H hH
    exact ⟨_, ⟨dt_fv₁ _, r1, r2⟩, fun x hx q => r3 x hx (by rw [e1 x hx]; exact q)⟩
theorem dn_rf2N (hD : DnS S) : Dn₂ (Rf2N S) := by
  have a4 := dn_mem (M := M); have a5 := dt_sg (M := M); have a6 := dt_fv (M := M); have q0 := dn_nw (M := M)
  obtain ⟨pm, tw, rl⟩ := dn_tpr (M := M)
  have rl := rl hD
  have s2 := hD.lt; have s3 := hD.R1
  have k : ∀ {R : Num M → Num M → Prop}, Dn₂ R → Dn₂ fun a b => ∀ W τ, Tw W → (∀ x, Pm W x → S.lt x a) → R W τ → (∀ x, nw W x → (fv τ x = a ∨ S.lt a (fv τ x)) ∧ S.lt (fv τ x) b) →
      ∀ H, (∀ h, Ops.mem h H → S.lt h a) → ∃ τ', R W τ' ∧ (∀ x, nw W x → S.lt (fv τ' x) a ∧ ∀ h, Ops.mem h H → S.lt h (fv τ' x)) ∧
        ∀ x, nw W x → S.R1 (fv τ x) (Ops.sg b) → S.R1 (fv τ' x) (Ops.sg a) := by
    intro R hR; dn
  exact k rl

/-- `Cof`, with numbers for the maps. -/
def CofN (S : Sr (Num M)) (V a : Num M) : Prop := ∀ H, (∀ h, Ops.mem h H → S.lt h a) → ∃ τ, Rl S V (fv τ) ∧ ∀ x, nw V x → S.lt (fv τ x) a ∧ ∀ h, Ops.mem h H → S.lt h (fv τ x)
theorem cof_iff {V : Num M} (hT : Tw V) : Cof S V a ↔ CofN S V a := by
  constructor
  · intro h H hH
    obtain ⟨f, df, rf, hf⟩ := h H hH
    obtain ⟨τ', e1, e2⟩ := num_ex df (Ops.cp 1 V)
    exact ⟨τ', (rf.congr hT df (dt_fv₁ _) e1 e2).1, fun x hx => by rw [e1 x hx]; exact hf x hx⟩
  · intro h H hH
    obtain ⟨τ, r1, r2⟩ := h H hH
    exact ⟨_, dt_fv₁ _, r1, r2⟩
theorem dn_cofN (hD : DnS S) : Dn₂ (CofN S) := by
  have a4 := dn_mem (M := M); have a6 := dt_fv (M := M); have q0 := dn_nw (M := M)
  have rl := (dn_tpr (M := M)).2.2 hD
  have s2 := hD.lt
  have k : ∀ {R : Num M → Num M → Prop}, Dn₂ R → Dn₂ fun V a => ∀ H, (∀ h, Ops.mem h H → S.lt h a) → ∃ τ, R V τ ∧ ∀ x, nw V x → S.lt (fv τ x) a ∧ ∀ h, Ops.mem h H → S.lt h (fv τ x) := by
    intro R hR; dn
  exact k rl
/-- `Up`, with numbers for the maps. -/
theorem up_iff : Up S a b ↔ ∀ V, Tw V → (∀ x, Pm V x → S.lt x a) → CofN S V a → CofN S V b :=
  forall_congr' fun V => forall_congr' fun hT => forall_congr' fun _ => imp_congr (cof_iff hT) (cof_iff hT)
theorem dn_up (hD : DnS S) : Dn₂ (Up S) := by
  obtain ⟨pm, tw, -⟩ := dn_tpr (M := M)
  have c := dn_cofN hD; have s2 := hD.lt
  exact Dn.congr (show Dn₂ fun a b => ∀ V, Tw V → (∀ x, Pm V x → S.lt x a) → CofN S V a → CofN S V b by dn) fun d => up_iff.symm

#print axioms ref2_iff
#print axioms dn_rf2N
#print axioms dn_up
#print axioms list_ind
#print axioms ref1_iff
#print axioms dn_refN
end QiOutside
