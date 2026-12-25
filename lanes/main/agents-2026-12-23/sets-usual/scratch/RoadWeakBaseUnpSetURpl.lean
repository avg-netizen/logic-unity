import RoadWeakBaseUnpSetURev

/-!
# WEAK BASE: a set variable in place of a set term, in the usual system on codes, in every model of RCA₀

* **`rpl_all`**: if ∀x(x ∈ Y ↔ A(x)), then F({x : A}) ↔ F(Y), for every formula F of S; both sides without set terms (`un`). Σ⁰₁ induction on F, all open places filled with free variables (`opnA`).
* `mb_out`, `mb_in`: t ∈ {x : A} ↔ A(t), for A without quantifiers over sets.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐] {A B C E F G H P Q s t x y a k K J c l D X q r i j : 𝔐.N} {Γ : List 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- t ∈ {x : A} without set terms, for a closed term t. -/
theorem mb_0 (ht : Tm 0 t) : mb t (Cm A) = Al (Im (Eq' (bv 0) t) (un A)) := by rw [mb_Cm, sft_0 ht]
/-- **From t ∈ {x : A} to A(t), and back.** -/
theorem mb_out (ht : Tm 0 t) (h : HG Γ (mb t (Cm A))) : HG Γ (ins false t 0 (un A)) := by
  rw [mb_0 ht] at h
  have := h.inst ht
  rw [ins_Or, ins_Eq, ins_bv0, ins_t0 ht] at this
  exact HG.mp this ((hv_r ht).up h.fo.1)
theorem mb_in (ht : Tm 0 t) (f : Fm 1 0 A) (s : sh A = 0) (h : HG Γ (ins false t 0 (un A))) : HG Γ (mb t (Cm A)) := by
  rw [mb_0 ht]; exact HG.mp ((leib (hf_un f).1 (sh_un f s).1 ht).up h.fo.1) h

/-- More open variables may be allowed. -/
theorem fm_weak {i i' : 𝔐.N} : ∀ A k j : 𝔐.N, Fm k j A → Fm (k + i) (j + i') A := by
  have c (k i : 𝔐.N) : k + 1 + i = k + i + 1 := by rw [add_assoc, add_comm 1 i, add_assoc]
  have tm_weak {i k t : 𝔐.N} (h : Tm k t) : Tm (k + i) t := Gts.tm_mono h le_self_add
  refine w_ind (e := false) (R := fun A k j => Fm (k + i) (j + i') A) (by gdd [(sig_w _).ap3]) ?_ ?_ ?_ ?_ ?_
  · intro k j s t h h'; simp only [w_Eq, w_Ne]; exact ⟨⟨tm_weak h, tm_weak h'⟩, tm_weak h, tm_weak h'⟩
  · intro k j t X h h' a
    have : St (k + i) (j + i') X := by
      rcases sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, -⟩
      · exact sw_fX.mpr rfl
      · exact sw_bX.mpr (l.trans_le le_self_add)
      · exact sw_Cm.mpr ⟨s, by rw [← c]; exact a A rfl⟩
    simp only [w_El, w_Nl]; exact ⟨⟨tm_weak h, this⟩, tm_weak h, this⟩
  · intro k j A B _ _ a b; simp only [w_An, w_Or]; exact ⟨⟨a, b⟩, a, b⟩
  · intro k j F _ a; rw [c] at a; simp only [w_Al, w_Ex]; exact ⟨a, a⟩
  · intro k j F _ a; rw [c] at a; simp only [w_As, w_Es]; exact ⟨a, a⟩
theorem st_weak (f : Fm 1 0 A) (s : sh A = 0) (k j : 𝔐.N) : St k j (Cm A) :=
  sw_Cm.mpr ⟨s, by have := fm_weak (i := k) (i' := j) A 1 0 f; rwa [_root_.zero_add, add_comm 1 k] at this⟩
/-- A set term or set variable T for the last open place for a set. -/
theorem fm_insT {T : 𝔐.N} (hT : ∀ k j, St k j T) (h : Fm K (j + 1) A) : Fm K j (ins true T j A) := by
  refine fm_soX (hG := fn_insG) (lc_ins true) (fun k j x l => ?_) h
  change St k j (ins true T j (bX x)); rw [ins_bX]; split_ifs with c
  · exact hT _ _
  · exact sw_bX.mpr (((lt_succ _ _).mp l).resolve_right c)
/-- The free variables after a substitution. -/
theorem oc_ins {b c : Bool} (x k : 𝔐.N) (ht : ¬ Oc (vr c i) t) : Oc (vr c i) (ins b t k x) → Oc (vr c i) x := by
  refine sb_ind (R := fun x k => Oc (vr c i) (ins b t k x) → Oc (vr c i) x) (by gdd [sig_oc.ap2, (fn_ins b).app3]) ?_ ?_ ?_ ?_ ?_ x k
  · intro _ h; simpa using h
  · intro x k x0 h
    rw [ins_lf x0 h, insG, fst_pair, snd_pair]; split_ifs with d
    · exact fun o => absurd o ht
    · exact id
  · intro x k x0 h a b' o; rw [ins_so] at a b' o
    have nl : ∀ j : ℕ, hd x = L j → ¬ Lf (L j : 𝔐.N) := fun j e l => h.nlf (e ▸ l)
    rw [so_bin x0 h, oc_iff] at o; simp only [hd_ndN, p1_ndN, p2_ndN] at o
    rcases o.2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, o | o⟩ | ⟨e, -⟩
    · exact absurd (by simp) (nl _ e)
    · exact absurd (by simp) (nl _ e)
    · exact oc_iff.mpr ⟨x0, .inr (.inr (.inl ⟨h, .inl (a o)⟩))⟩
    · exact oc_iff.mpr ⟨x0, .inr (.inr (.inl ⟨h, .inr (b' o)⟩))⟩
    · exact absurd h e.nbin
  · intro x k x0 h a o
    obtain ⟨j, e, h'⟩ := h.lab
    rw [ins_so, so_qu x0 e (e ▸ h), oc_qd (e ▸ h)] at o
    exact oc_iff.mpr ⟨x0, .inr (.inr (.inr ⟨h, a _ o⟩))⟩
  · intro x k h1 h2 h3 o; rw [ins_so, so_junk h1 h2 h3] at o; exact absurd o oc_zero

/-! ### Equivalence under one assumption E -/

/-- **From E: P and Q, without set terms, are equivalent.** -/
def Eqq (E P Q : 𝔐.N) : Prop := HG [un P, E] (un Q) ∧ HG [un Q, E] (un P)
theorem Eqq.sym (h : Eqq E P Q) : Eqq E Q P := ⟨h.2, h.1⟩
theorem eqq_rfl (e : Hf 0 0 E) (f : Fm 0 0 P) : Eqq E P P := by
  have o : OK [un P, E] := (ok_nil.cons e).cons (hf_un f).1
  have : HG [un P, E] (un P) := HG.at o (by simp)
  exact ⟨this, this⟩
/-- In a longer list. -/
theorem HG.use (h : HG [P, E] Q) (o : OK Γ) (e : HG Γ E) (p : HG Γ P) : HG Γ Q := ((Hv.up (A := Im E (Im P Q)) h o).mp e).mp p
theorem eqq_dn (h : Eqq E P Q) (fP : Fm 0 0 P) (fQ : Fm 0 0 Q) : HG [dn' P, E] (dn' Q) := by
  have e := h.1.fo.1.tl.hd
  have o : OK [dn' P, E] := (ok_nil.cons e).cons (hf_un fP).2
  have o' : OK [un Q, dn' P, E] := o.cons (hf_un fQ).1
  have a1 : HG [un Q, dn' P, E] (un Q) := HG.at o' (by simp)
  have a2 : HG [un Q, dn' P, E] (dn' P) := HG.at o' (by simp)
  have a3 : HG [un Q, dn' P, E] E := HG.at o' (by simp)
  have k : HG [un Q, dn' P, E] Fa := clash fP (HG.use h.2 o' a3 a1) a2
  rcases un_dn fQ with c | c
  · rw [c]; exact k
  · rw [c] at k; exact HG.byc k
theorem eqq_ng (h : Eqq E P Q) (fP : Fm 0 0 P) (fQ : Fm 0 0 Q) : Eqq E (ng P) (ng Q) := by
  unfold Eqq; rw [(un_ng fP).1, (un_ng fQ).1]; exact ⟨eqq_dn h fP fQ, eqq_dn h.sym fQ fP⟩
theorem eqq_or (h : Eqq E A B) (h' : Eqq E P Q) (fA : Fm 0 0 A) (fB : Fm 0 0 B) (fP : Fm 0 0 P) (fQ : Fm 0 0 Q) : Eqq E (Or' A P) (Or' B Q) := by
  have key {A B P Q : 𝔐.N} (h : Eqq E A B) (h' : Eqq E P Q) (fA : Fm 0 0 A) (fB : Fm 0 0 B) (fP : Fm 0 0 P) (fQ : Fm 0 0 Q) : HG [un (Or' A P), E] (un (Or' B Q)) := by
    rw [un_Or, un_Or]
    have e := h.1.fo.1.tl.hd
    have o : OK [dn' B, Im (dn' A) (un P), E] := ((ok_nil.cons e).cons (hf_im.mpr ⟨(hf_un fA).2, (hf_un fP).1⟩)).cons (hf_un fB).2
    have a1 : HG [dn' B, Im (dn' A) (un P), E] (dn' B) := HG.at o (by simp)
    have a2 : HG [dn' B, Im (dn' A) (un P), E] (Im (dn' A) (un P)) := HG.at o (by simp)
    have a3 : HG [dn' B, Im (dn' A) (un P), E] E := HG.at o (by simp)
    have r : HG [dn' B, Im (dn' A) (un P), E] (un Q) := HG.use h'.1 o a3 (a2.mp (HG.use (eqq_dn h.sym fB fA) o a3 a1))
    exact r
  exact ⟨key h h' fA fB fP fQ, key h.sym h'.sym fB fA fQ fP⟩
theorem eqq_al (h : Eqq E (ins false (fv a) 0 G) (ins false (fv a) 0 H)) (g : Fm 1 0 G) (g' : Fm 1 0 H) (oE : ¬ Oc (fv a) E) (oG : ¬ Oc (fv a) G) (oH : ¬ Oc (fv a) H) : Eqq E (Al G) (Al H) := by
  have key {G H : 𝔐.N} (h : Eqq E (ins false (fv a) 0 G) (ins false (fv a) 0 H)) (g : Fm 1 0 G) (g' : Fm 1 0 H) (oG : ¬ Oc (fv a) G) (oH : ¬ Oc (fv a) H) : HG [un (Al G), E] (un (Al H)) := by
    rw [un_Al, un_Al]
    have e := h.1.fo.1.tl.hd
    have o : OK [Al (un G), E] := (ok_nil.cons e).cons (hf_al.mpr (by rw [_root_.zero_add]; exact (hf_un g).1))
    refine HG.gen2 (a := a) ?_ (hf_un g').1 (by rw [oc_Al]; exact (oc_un g oG).1) oE (oc_un g' oH).1
    rw [← (un_ins tm_fv g' 0).1]
    refine HG.use h.1 o (HG.at o (by simp)) ?_
    rw [(un_ins tm_fv g 0).1]; exact HG.inst (HG.at o (by simp)) tm_fv
  exact ⟨key h g g' oG oH, key h.sym g' g oH oG⟩
theorem eqq_as (h : Eqq E (ins true (fX a) 0 G) (ins true (fX a) 0 H)) (g : Fm 0 1 G) (g' : Fm 0 1 H) (oE : ¬ Oc (fX a) E) (oG : ¬ Oc (fX a) G) (oH : ¬ Oc (fX a) H) : Eqq E (As G) (As H) := by
  have key {G H : 𝔐.N} (h : Eqq E (ins true (fX a) 0 G) (ins true (fX a) 0 H)) (g : Fm 0 1 G) (g' : Fm 0 1 H) (oG : ¬ Oc (fX a) G) (oH : ¬ Oc (fX a) H) : HG [un (As G), E] (un (As H)) := by
    rw [un_As, un_As]
    have e := h.1.fo.1.tl.hd
    have o : OK [As (un G), E] := (ok_nil.cons e).cons (hf_as.mpr (by rw [_root_.zero_add]; exact (hf_un g).1))
    refine HG.gen2X (a := a) ?_ (hf_un g').1 (by rw [oc_As]; exact (oc_un g oG).1) oE (oc_un g' oH).1
    rw [← (un_insX g' 0).1]
    refine HG.use h.1 o (HG.at o (by simp)) ?_
    rw [(un_insX g 0).1]; exact HG.instX (HG.at o (by simp)) a
  exact ⟨key h g g' oG oH, key h.sym g' g oH oG⟩
/-- t ∈ {x : G} and t ∈ {x : H}. -/
theorem eqq_cm (h : Eqq E (ins false (fv a) 0 G) (ins false (fv a) 0 H)) (ht : Tm 0 t) (g : Fm 1 0 G) (g' : Fm 1 0 H) (oE : ¬ Oc (fv a) E) (oG : ¬ Oc (fv a) G) (oH : ¬ Oc (fv a) H) (ot : ¬ Oc (fv a) t) :
    Eqq E (El t (Cm G)) (El t (Cm H)) := by
  have key {G H : 𝔐.N} (h : Eqq E (ins false (fv a) 0 G) (ins false (fv a) 0 H)) (g : Fm 1 0 G) (g' : Fm 1 0 H) (oG : ¬ Oc (fv a) G) (oH : ¬ Oc (fv a) H) : HG [un (El t (Cm G)), E] (un (El t (Cm H))) := by
    rw [un_El, un_El, mb_0 ht, mb_0 ht]
    have e := h.1.fo.1.tl.hd
    have fG : Hf 1 0 (Im (Eq' (bv 0) t) (un G)) := by rw [hf_im, hf_eq, tm_bv]; exact ⟨⟨lt01, tm1 ht⟩, (hf_un g).1⟩
    have fH : Hf 1 0 (Im (Eq' (bv 0) t) (un H)) := by rw [hf_im, hf_eq, tm_bv]; exact ⟨⟨lt01, tm1 ht⟩, (hf_un g').1⟩
    have o : OK [Al (Im (Eq' (bv 0) t) (un G)), E] := (ok_nil.cons e).cons (hf_al.mpr (by rw [_root_.zero_add]; exact fG))
    have n1 := (oc_un g oG).1
    have n2 := (oc_un g' oH).1
    refine HG.gen2 (a := a) ?_ fH (by simp only [oc_Al, oc_Or, oc_Eq, oc_bv]; tauto) oE (by simp only [oc_Or, oc_Eq, oc_bv]; tauto)
    have i (Z : 𝔐.N) : ins false (fv a) 0 (Im (Eq' (bv 0) t) Z) = Im (Eq' (fv a) t) (ins false (fv a) 0 Z) := by rw [ins_Or, ins_Eq, ins_bv0, ins_t0 ht]
    rw [i, ← (un_ins tm_fv g' 0).1]
    have o' : OK [Eq' (fv a) t, Al (Im (Eq' (bv 0) t) (un G)), E] := o.cons (by simp [ht])
    have a1 : HG [Eq' (fv a) t, Al (Im (Eq' (bv 0) t) (un G)), E] (Al (Im (Eq' (bv 0) t) (un G))) := HG.at o' (by simp)
    have a2 : HG [Eq' (fv a) t, Al (Im (Eq' (bv 0) t) (un G)), E] (Eq' (fv a) t) := HG.at o' (by simp)
    have a3 : HG [Eq' (fv a) t, Al (Im (Eq' (bv 0) t) (un G)), E] E := HG.at o' (by simp)
    have a4 := a1.inst (tm_fv (a := a))
    rw [i, ← (un_ins tm_fv g 0).1] at a4
    have r : HG [Eq' (fv a) t, Al (Im (Eq' (bv 0) t) (un G)), E] (un (ins false (fv a) 0 H)) := HG.use h.1 o' a3 (a4.mp a2)
    exact r
  exact ⟨key h g g' oG oH, key h.sym g' g oH oG⟩

/-! ### The replacement -/

theorem opn_t (h : Tm K t) : opnA q r t = opn false q 0 t := by rw [opnA, show opn true r 0 t = t from so_tm (lc_opn true) h]
theorem opnA_El : opnA q r (El s X) = El (opnA q r s) (opnA q r X) := by simp [opnA, opn]
theorem opnA_Cm : opnA q r (Cm F) = Cm (opn false q (0 + 1) (opn true r 0 F)) := by simp [opnA, opn]
theorem opnA_Or : opnA q r (Or' A B) = Or' (opnA q r A) (opnA q r B) := by simp [opnA, opn]
theorem opnA_fX : opnA q r (fX a) = fX a := by
  have h := (op_vr (b := true) (a := a) (q := r) (k := 0) true 0).1
  have h' := (op_vr (b := false) (a := a) (q := q) (k := 0) true 0).1
  change opn true r 0 (fX a) = fX a at h; change opn false q 0 (fX a) = fX a at h'
  rw [opnA, h, h']
/-- **Σ⁰₁ induction on F**: the statement for all open places filled. -/
theorem rpl_all (fA : Fm 1 0 A) (sA : sh A = 0) (a : 𝔐.N) (hF : Fm 0 1 F) : Eqq (Ea a (un A)) (ins true (Cm A) 0 F) (ins true (fX a) 0 F) := by
  let E := Ea a (un A)
  have hE : Hf 0 0 E := hf_Ea (hf_un fA).1
  let T := Cm A
  let Y : 𝔐.N := fX a
  let Z := E + (T + Y)
  have hT : ∀ k j, St k j T := st_weak fA sA
  have hY : ∀ k j, St k j Y := fun k j => sw_fX.mpr rfl
  let M := Z + F
  let C := M + F
  let pp : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N := fun p j x => opnA (fst (fst p)) (snd (fst p)) (ins true j (snd (snd p)) x)
  let Q : 𝔐.N → 𝔐.N → Prop := fun x p => p = pair (pair (fst (fst p)) (snd (fst p))) (pair (fst (snd p)) (snd (snd p))) ∧ (fst (fst p) + x ≤ C ∧ snd (fst p) + x ≤ C) ∧ fst (snd p) + x ≤ C ∧ snd (snd p) + x ≤ C
  let R : 𝔐.N → 𝔐.N → 𝔐.N → Prop := fun x p e => Fm (fst (snd p)) (snd (snd p) + 1) x → (x ≤ fst (fst p) ∧ x ≤ snd (fst p)) → (Z ≤ fst (fst p) ∧ Z ≤ snd (fst p)) →
    (HDer (fst e) ∧ fml (fst e) = Im E (Im (un (pp p T x)) (un (pp p Y x)))) ∧ HDer (snd e) ∧ fml (snd e) = Im E (Im (un (pp p Y x)) (un (pp p T x)))
  suffices S : ∀ x, (∀ y, y < x → ∀ k, Q y k → ∃ e, R y k e) → ∀ k, Q x k → ∃ e, R x k e by
    obtain ⟨e, r⟩ := ex_indQ (Q := Q) (R := R) (by simp only [Q]; gdd) (by simp only [R, pp]; gdd [(sig_w _).ap3, sig_hder.ap1, fn_fml.app1, fn_opnA.app3, fn_un.app1, (fn_ins _).app3]) (pair (pair C C) (pair C C) + 1)
      (fun x k l => (lt_succ _ _).mpr (lt_or_eq_of_le (by
        rw [l.1]; exact pair_mono (pair_mono (le_self_add.trans l.2.1.1) (le_self_add.trans l.2.1.2)) (pair_mono (le_self_add.trans l.2.2.1) (le_self_add.trans l.2.2.2))))) S F (pair (pair M M) (pair 0 0))
      (by simp only [Q, fst_pair, snd_pair, _root_.zero_add]; exact ⟨trivial, ⟨le_rfl, le_rfl⟩, le_add_self, le_add_self⟩)
    simp only [R, pp, fst_pair, snd_pair, _root_.zero_add] at r
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := r hF ⟨le_add_self, le_add_self⟩ ⟨le_self_add, le_self_add⟩
    rw [opnA_id (fm_insT hT (by rwa [_root_.zero_add])), opnA_id (fm_insT hY (by rwa [_root_.zero_add]))] at h2 h4
    exact ⟨⟨_, h1, h2⟩, _, h3, h4⟩
  intro x ih p lp
  obtain ⟨q, r, K, J, rfl⟩ : ∃ q r K J, p = pair (pair q r) (pair K J) := ⟨_, _, _, _, lp.1⟩
  simp only [Q, fst_pair, snd_pair] at lp
  obtain ⟨-, ⟨lq, lr⟩, lK, lJ⟩ := lp
  by_cases H : Fm K (J + 1) x ∧ (x ≤ q ∧ x ≤ r) ∧ (Z ≤ q ∧ Z ≤ r)
  swap
  · exact ⟨0, fun a b c => H (by simp only [fst_pair, snd_pair] at a b c; exact ⟨a, b, c⟩) |>.elim⟩
  obtain ⟨f, ⟨xq, xr⟩, Zq, Zr⟩ := H
  suffices D : Eqq E (opnA q r (ins true T J x)) (opnA q r (ins true Y J x)) by
    obtain ⟨⟨d, h1, h2⟩, d', h3, h4⟩ := D
    exact ⟨pair d d', fun _ _ _ => by simp only [pp, fst_pair, snd_pair]; exact ⟨⟨h1, h2⟩, h3, h4⟩⟩
  have ih : ∀ y, y < x → ∀ q r K J, q + y ≤ C → r + y ≤ C → K + y ≤ C → J + y ≤ C → Fm K (J + 1) y → y ≤ q → y ≤ r → Z ≤ q → Z ≤ r → Eqq E (opnA q r (ins true T J y)) (opnA q r (ins true Y J y)) := fun y l q r K J a b c d f g g' z z' => by
    obtain ⟨e, h⟩ := ih y l (pair (pair q r) (pair K J)) (by simp only [Q, fst_pair, snd_pair]; exact ⟨trivial, ⟨a, b⟩, c, d⟩)
    simp only [R, pp, fst_pair, snd_pair] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h f ⟨g, g'⟩ ⟨z, z'⟩
    exact ⟨⟨_, h1, h2⟩, _, h3, h4⟩
  have x0 : x ≠ 0 := by rintro rfl; have := w_iff.mp f; simp [WT, eq_comm (a := (0 : 𝔐.N))] at this
  have l1 := p1_lt x0
  have l2 := p2_lt x0
  have m {n y : 𝔐.N} (l : y < x) (a : n + x ≤ C) : n + y ≤ C := (add_le_add_right l.le n).trans a
  have s1 {n y : 𝔐.N} (l : y < x) (a : n + x ≤ C) : n + 1 + y ≤ C := by rw [add_assoc, add_comm 1]; exact (add_le_add_right ((succ_le _ _).mpr l) n).trans a
  have z1 {n : 𝔐.N} (h : Z ≤ n) : Z ≤ n + 1 := h.trans le_self_add
  have i1 {y : 𝔐.N} (l : y < x) (f : Fm K (J + 1) y) := ih y l q r K J (m l lq) (m l lr) (m l lK) (m l lJ) f (l.le.trans xq) (l.le.trans xr) Zq Zr
  have i3 {y : 𝔐.N} (l : y < x) (f : Fm (K + 1) (J + 1) y) := ih y l (q + 1) r (K + 1) J (s1 l lq) (m l lr) (s1 l lK) (m l lJ) f ((l.le.trans xq).trans le_self_add) (l.le.trans xr) (z1 Zq) Zr
  have i4 {y : 𝔐.N} (l : y < x) (f : Fm K (J + 1 + 1) y) := ih y l q (r + 1) K (J + 1) (m l lq) (s1 l lr) (m l lK) (s1 l lJ) f (l.le.trans xq) ((l.le.trans xr).trans le_self_add) Zq (z1 Zr)
  -- formulas
  have fo {U y : 𝔐.N} (hU : ∀ k j, St k j U) (f : Fm K (J + 1) y) : Fm 0 0 (opnA q r (ins true U J y)) := fm_opnA (fm_insT hU f)
  have dual {y : 𝔐.N} (hy : Fm K (J + 1) y) (e : x = ng y) (h : Eqq E (opnA q r (ins true T J y)) (opnA q r (ins true Y J y))) : Eqq E (opnA q r (ins true T J x)) (opnA q r (ins true Y J x)) := by
    rw [e, ins_ng hy, ins_ng hy, opnA_ng (fm_insT hT hy), opnA_ng (fm_insT hY hy)]; exact eqq_ng h (fo hT hy) (fo hY hy)
  -- the new variables
  have big {U : 𝔐.N} (b : Bool) (hU : U ≤ Z) {n y : 𝔐.N} (l : ¬ Oc (vr b (n + 1)) y) (Zn : Z ≤ n) (J' : 𝔐.N) : ¬ Oc (vr b (n + 1)) (ins true U J' y) := fun o =>
    l (oc_ins _ _ (oc_new b ((hU.trans Zn).trans le_self_add)) o)
  have TZ : T ≤ Z := le_self_add.trans le_add_self
  have YZ : Y ≤ Z := le_add_self.trans le_add_self
  have oEn : ¬ Oc (fv (q + 1)) E := oc_new false ((le_self_add.trans Zq).trans le_self_add)
  have oEs : ¬ Oc (fX (r + 1)) E := oc_new true ((le_self_add.trans Zr).trans le_self_add)
  have ns (n : 𝔐.N) : ¬ n + 1 ≤ n := fun o => ((lt_succ_self n).trans_le o).false
  have on {U y : 𝔐.N} (hU : U ≤ Z) (l : ¬ Oc (fv (q + 1)) y) : ¬ Oc (fv (q + 1)) (opn false q (0 + 1) (opn true r 0 (ins true U J y))) := fun o => by
    rcases oc_opn (c := false) (b := false) _ _ o with o | ⟨-, o⟩
    · rcases oc_opn (c := false) (b := true) _ _ o with o | ⟨o, -⟩
      · exact big false hU l Zq J o
      · cases o
    · exact ns q o
  have os {U y : 𝔐.N} (hU : U ≤ Z) (l : ¬ Oc (fX (r + 1)) y) : ¬ Oc (fX (r + 1)) (opn false q 0 (opn true r (0 + 1) (ins true U (J + 1) y))) := fun o => by
    rcases oc_opn (c := true) (b := false) _ _ o with o | ⟨o, -⟩
    · rcases oc_opn (c := true) (b := true) _ _ o with o | ⟨-, o⟩
      · exact big true hU l Zr _ o
      · exact ns r o
    · cases o
  have iAl (U y : 𝔐.N) : ins true U J (Al y) = Al (ins true U J y) := by rw [ins_Al, ic_s1, _root_.add_zero]
  have iAs (U y : 𝔐.N) : ins true U J (As y) = As (ins true U (J + 1) y) := by rw [ins_As, ic_s4]
  have z01 : (0 : 𝔐.N) + 1 = 1 := _root_.zero_add _
  have f10 {y : 𝔐.N} (h : Fm (0 + 1) 0 y) : Fm 1 0 y := by rwa [z01] at h
  have f01 {y : 𝔐.N} (h : Fm 0 (0 + 1) y) : Fm 0 1 y := by rwa [z01] at h
  have ln {y : 𝔐.N} (l : y < x) : ¬ Oc (fv (q + 1)) y := oc_new false ((l.le.trans xq).trans le_self_add)
  have ls {y : 𝔐.N} (l : y < x) : ¬ Oc (fX (r + 1)) y := oc_new true ((l.le.trans xr).trans le_self_add)
  have al {y : 𝔐.N} (l : ¬ Oc (fv (q + 1)) y) (f : Fm (K + 1) (J + 1) y) (h : Eqq E (opnA (q + 1) r (ins true T J y)) (opnA (q + 1) r (ins true Y J y))) : Eqq E (opnA q r (ins true T J (Al y))) (opnA q r (ins true Y J (Al y))) := by
    have F1 := fo hT (w_Al.mpr f); have F2 := fo hY (w_Al.mpr f)
    rw [iAl, opnA_Al.1] at F1 F2 ⊢
    rw [iAl, opnA_Al.1]
    have F1 := w_Al.mp F1; have F2 := w_Al.mp F2
    exact eqq_al (a := q + 1) (by rw [opnA_Al.2, opnA_Al.2]; exact h) (f10 F1) (f10 F2) oEn (on TZ l) (on YZ l)
  have as {y : 𝔐.N} (l : ¬ Oc (fX (r + 1)) y) (f : Fm K (J + 1 + 1) y) (h : Eqq E (opnA q (r + 1) (ins true T (J + 1) y)) (opnA q (r + 1) (ins true Y (J + 1) y))) : Eqq E (opnA q r (ins true T J (As y))) (opnA q r (ins true Y J (As y))) := by
    have F1 := fo hT (w_As.mpr f); have F2 := fo hY (w_As.mpr f)
    rw [iAs, opnA_As.1] at F1 F2 ⊢
    rw [iAs, opnA_As.1]
    have F1 := w_As.mp F1; have F2 := w_As.mp F2
    exact eqq_as (a := r + 1) (by rw [opnA_As.2, opnA_As.2]; exact h) (f01 F1) (f01 F2) oEs (os TZ l) (os YZ l)
  rcases w_iff.mp f with ⟨c, w1, w2⟩ | ⟨c, w1, w2⟩ | ⟨c, w1, w2⟩ | ⟨c, w1⟩ | ⟨c, w1⟩
  · have g : Fm K (J + 1) (Eq' (p1 x) (p2 x)) := w_Eq.mpr ⟨w1, w2⟩
    have D : Eqq E (opnA q r (ins true T J (Eq' (p1 x) (p2 x)))) (opnA q r (ins true Y J (Eq' (p1 x) (p2 x)))) := by
      have e (U : 𝔐.N) : ins true U J (Eq' (p1 x) (p2 x)) = Eq' (p1 x) (p2 x) := by rw [ins_Eq, ins_tm w1, ins_tm w2]
      have := fo hT g; rw [e] at this ⊢; rw [e]; exact eqq_rfl hE this
    rcases c with c | c
    · rwa [← c] at D
    · exact dual g (by rw [ng_Eq]; exact c) D
  · have w1 := tt_tm.mp w1
    have g : Fm K (J + 1) (El (p1 x) (p2 x)) := w_El.mpr ⟨w1, w2⟩
    have ht : Tm 0 (opnA q r (p1 x)) := by rw [opn_t w1]; exact tm_opn _ _ w1
    have ot : ¬ Oc (fv (q + 1)) (opnA q r (p1 x)) := fun o => by
      rw [opn_t w1] at o
      rcases oc_opn (c := false) (b := false) _ _ o with o | ⟨-, o⟩
      · exact oc_new false ((l1.le.trans xq).trans le_self_add) o
      · exact ns q o
    have e (U : 𝔐.N) : opnA q r (ins true U J (El (p1 x) (p2 x))) = El (opnA q r (p1 x)) (opnA q r (ins true U J (p2 x))) := by rw [ins_El, ins_tm w1, opnA_El]
    have D : Eqq E (opnA q r (ins true T J (El (p1 x) (p2 x)))) (opnA q r (ins true Y J (El (p1 x) (p2 x)))) := by
      have F1 := fo hT g; have F2 := fo hY g
      rw [e] at F1 F2 ⊢; rw [e]
      have w2 : St K (J + 1) (p2 x) := w2
      rcases sw_cases w2 with ⟨-, b, c'⟩ | ⟨b, c', l⟩ | ⟨B, c', sB, wB⟩
      · rw [c', ins_fX] at F1 ⊢; rw [ins_fX]; exact eqq_rfl hE F1
      · rw [c', ins_bX] at F1 F2 ⊢; rw [ins_bX]
        by_cases j : b = J
        · rw [if_pos j, if_pos j]
          have c1 : opnA q r T = T := by
            have o := opn_id (q := q) fA; have o' := opn_id (q := r) fA
            rw [show T = Cm A from rfl, opnA_Cm, o'.2, z01, o.1]
          have c2 : opnA q r Y = Y := opnA_fX
          rw [c1, c2]
          have o1 : OK [un (El (opnA q r (p1 x)) T), E] := (ok_nil.cons hE).cons (hf_un (w_El.mpr ⟨ht, hT 0 0⟩)).1
          have o2 : OK [un (El (opnA q r (p1 x)) Y), E] := (ok_nil.cons hE).cons (hf_un (w_El.mpr ⟨ht, hY 0 0⟩)).1
          have n1 : HG [un (El (opnA q r (p1 x)) T), E] (mb (opnA q r (p1 x)) (Cm A)) := by have := HG.at o1 List.mem_cons_self; rwa [un_El] at this ⊢
          have n2 : HG [un (El (opnA q r (p1 x)) Y), E] (El (opnA q r (p1 x)) (fX a)) := by have := HG.at o2 List.mem_cons_self; rwa [un_El, mb_fX] at this ⊢
          have e1 : HG [un (El (opnA q r (p1 x)) T), E] E := HG.at o1 (by simp)
          have e2 : HG [un (El (opnA q r (p1 x)) Y), E] E := HG.at o2 (by simp)
          refine ⟨?_, ?_⟩
          · have := (e1.ea' ht).2.mp (mb_out ht n1)
            rw [show un (El (opnA q r (p1 x)) Y) = El (opnA q r (p1 x)) (fX a) by rw [un_El, mb_fX]]; exact this
          · have := mb_in ht fA sA ((e2.ea' ht).1.mp n2)
            rw [show un (El (opnA q r (p1 x)) T) = mb (opnA q r (p1 x)) (Cm A) from un_El]; exact this
        · rw [if_neg j] at F1 ⊢; rw [if_neg j]; exact eqq_rfl hE F1
      · have lB : B < x := by
          have h1 : B < Cm B := by simpa using p1_lt (nd_ne 12 B 0)
          rw [← c'] at h1; exact h1.trans l2
        have iC (U : 𝔐.N) : ins true U J (Cm B) = Cm (ins true U J B) := by rw [ins_Cm, ic_s3, _root_.add_zero]
        rw [c', iC, opnA_Cm] at F1 F2 ⊢; rw [iC, opnA_Cm]
        have F1 := (sw_Cm.mp (w_El.mp F1).2).2; have F2 := (sw_Cm.mp (w_El.mp F2).2).2
        exact eqq_cm (a := q + 1) (by rw [opnA_Al.2, opnA_Al.2]; exact i3 lB wB) ht (f10 F1) (f10 F2) oEn (on TZ (ln lB)) (on YZ (ln lB)) ot
    rcases c with c | c
    · rwa [← c] at D
    · exact dual g (by rw [ng_El]; exact c) D
  · have or {y y' : 𝔐.N} (w1 : Fm K (J + 1) y) (w2 : Fm K (J + 1) y') (h : Eqq E (opnA q r (ins true T J y)) (opnA q r (ins true Y J y))) (h' : Eqq E (opnA q r (ins true T J y')) (opnA q r (ins true Y J y'))) :
        Eqq E (opnA q r (ins true T J (Or' y y'))) (opnA q r (ins true Y J (Or' y y'))) := by
      rw [ins_Or, ins_Or, opnA_Or, opnA_Or]; exact eqq_or h h' (fo hT w1) (fo hY w1) (fo hT w2) (fo hY w2)
    have neg {y : 𝔐.N} (w1 : Fm K (J + 1) y) (h : Eqq E (opnA q r (ins true T J y)) (opnA q r (ins true Y J y))) : Eqq E (opnA q r (ins true T J (ng y))) (opnA q r (ins true Y J (ng y))) := by
      rw [ins_ng w1, ins_ng w1, opnA_ng (fm_insT hT w1), opnA_ng (fm_insT hY w1)]; exact eqq_ng h (fo hT w1) (fo hY w1)
    rcases c with c | c
    · have v1 := w_ng _ _ _ w1; have v2 := w_ng _ _ _ w2
      exact dual (y := Or' (ng (p1 x)) (ng (p2 x))) (w_Or.mpr ⟨v1.1, v2.1⟩) (by rw [ng_Or, v1.2.1, v2.2.1]; exact c) (or v1.1 v2.1 (neg w1 (i1 l1 w1)) (neg w2 (i1 l2 w2)))
    · have := or w1 w2 (i1 l1 w1) (i1 l2 w2); rwa [← c] at this
  · rcases c with c | c
    · have := al (ln l1) w1 (i3 l1 w1); rwa [← c] at this
    · have v := w_ng _ _ _ w1
      have h := eqq_ng (i3 l1 w1) (fm_opnA (fm_insT hT w1)) (fm_opnA (fm_insT hY w1))
      rw [← opnA_ng (fm_insT hT w1), ← opnA_ng (fm_insT hY w1), ← ins_ng w1, ← ins_ng w1] at h
      exact dual (y := Al (ng (p1 x))) (w_Al.mpr v.1) (by rw [ng_Al, v.2.1]; exact c) (al (by rw [oc_ng _ _ _ w1]; exact ln l1) v.1 h)
  · rcases c with c | c
    · have := as (ls l1) w1 (i4 l1 w1); rwa [← c] at this
    · have v := w_ng _ _ _ w1
      have h := eqq_ng (i4 l1 w1) (fm_opnA (fm_insT hT w1)) (fm_opnA (fm_insT hY w1))
      rw [← opnA_ng (fm_insT hT w1), ← opnA_ng (fm_insT hY w1), ← ins_ng w1, ← ins_ng w1] at h
      exact dual (y := As (ng (p1 x))) (w_As.mpr v.1) (by rw [ng_As, v.2.1]; exact c) (as (by rw [oc_ng _ _ _ w1]; exact ls l1) v.1 h)
end LogicUnity.CrossRepo.WeakBase.Gts.Hil
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.rpl_all
