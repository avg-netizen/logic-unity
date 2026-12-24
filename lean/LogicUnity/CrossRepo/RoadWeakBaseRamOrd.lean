import LogicUnity.CrossRepo.RoadWeakBaseRamSum

/-!
# WEAK BASE: when a ternary Veblen term is a notation, in every model of RCA₀

For notations a, b, c the code `p3 a b c` = φ(a,b,c) is a notation exactly when a, b, c are below it. Here this is said with comparisons of notations only:
* `lt_p1`: a < φ(a,b,c) always. `lt_p2`: b < φ(a,b,c) for c ≠ 0. **`le_p2`**: b against φ(a,b,0). **`le_p3`**: c against φ(a,b,c).
* **`vn_p3z`, `vn_p3n`**: so φ(a,b,0) is a notation unless b = φ(a',b',c') with a < a'; and φ(a,b,c), c ≠ 0, is one unless c = φ(a',b',c') with a < a' and b < c, or a = a' and b < b'.
* `p3_lt1`, `p3_lt2`, `p3_lt3`: the three cases in which φ(a,b,c) < φ(a',b',c').
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram
open LogicUnity.CrossRepo.WeakBase RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐] {x y z a b c d e f p q r s a' b' c' r' : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- φ(a,b,c) as a code. -/
abbrev p3 (a b c : 𝔐.N) : 𝔐.N := tv a b c 0
open Classical in
noncomputable def zq (c : 𝔐.N) : Ordering := if c = 0 then .eq else .gt
@[simp] theorem zq_zero : zq (0 : 𝔐.N) = .eq := if_pos rfl
@[simp] theorem zq_tv : zq (tv a b c r) = .gt := if_neg (tv_ne _ _ _ _)
open Classical in
theorem cV_p3 (a b c a' b' c' : 𝔐.N) : cV (p3 a b c) (p3 a' b' c') = sel (cV a a') (sel (cV b (p3 a' b' c')) (cV c (p3 a' b' c')) (zq c) .gt)
    (sel (cV b b') (cV c (p3 a' b' c')) (cV c c') (cV c' (p3 a b c)).swap) (sel (cV b' (p3 a b c)) (cV c' (p3 a b c)) (zq c') .gt).swap := by
  have h := cV_pt (p3 a b c) (p3 a' b' c'); rw [pt_tv, pt_tv] at h; rw [h, TV]; simp [U2, zq]
theorem cV_of_lt (h : vLt x y) : cV x y = .lt := h
theorem cV_of_gt (h : vLt y x) : cV x y = .gt := cV_gt.mpr h
theorem p3_lt1 (h : vLt a a') (hb : vLt b (p3 a' b' c')) (hc : vLt c (p3 a' b' c')) : vLt (p3 a b c) (p3 a' b' c') := by
  classical rw [vLt, cV_p3, cV_of_lt h, cV_of_lt hb, cV_of_lt hc]; rfl
theorem p3_lt2 (hb : vLt b b') (hc : vLt c (p3 a b' c')) : vLt (p3 a b c) (p3 a b' c') := by
  classical rw [vLt, cV_p3, cV_refl, cV_of_lt hb, cV_of_lt hc]; rfl
theorem p3_same : cV (p3 a b c) (p3 a b c') = cV c c' := by classical rw [cV_p3, cV_refl, cV_refl]; rfl
theorem p3_lt3 (hc : vLt c c') : vLt (p3 a b c) (p3 a b c') := p3_same.trans hc
/-- A term against a term without a rest. -/
theorem cV_tv : cV (tv a b c r) (p3 a' b' c') = sel (cV (p3 a b c) (p3 a' b' c')) .lt (cV r 0) .gt := cV_cons
theorem tv_ltp (h : vLt (p3 a b c) (p3 a' b' c')) : vLt (tv a b c r) (p3 a' b' c') := by rw [vLt, cV_tv, cV_of_lt h]; rfl
theorem cV_z (h : Vn r) : cV r 0 = if r = 0 then .eq else .gt := by classical split_ifs with e; exacts [by rw [e, cV_refl], cV_of_gt (pos_vn h e)]
theorem vn_p3 : Vn (p3 a b c) ↔ (Vn a ∧ Vn b ∧ Vn c) ∧ vLt a (p3 a b c) ∧ vLt b (p3 a b c) ∧ vLt c (p3 a b c) := by
  rw [vn_tv]; simp only [hle_zero, vn_zero, and_true, true_and]; tauto
/-- The head of a notation is one, and the parts are below it. -/
theorem vn_head (h : Vn (tv a b c r)) : Vn (p3 a b c) ∧ Vn r := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := vn_tv.mp h; exact ⟨vn_tv.mpr ⟨h0, h1, h2, vn_zero, h4, h5, hle_zero⟩, h3⟩
theorem head_le (h : Vn r) : cV (p3 a b c) (tv a b c r) ≠ .gt := by
  have e : cV (p3 a b c) (tv a b c r) = sel (cV (p3 a b c) (p3 a b c)) .lt (cV 0 r) .gt := cV_cons
  rw [e, cV_refl]; exact zero_le_vn h
theorem part_lt (h : Vn (tv a b c r)) : vLt a (tv a b c r) ∧ vLt b (tv a b c r) ∧ vLt c (tv a b c r) := by
  have l := head_le (a := a) (b := b) (c := c) (vn_head h).2
  obtain ⟨-, h1, h2, h3⟩ := vn_p3.mp (vn_head h).1
  exact ⟨vLt_le h1 l, vLt_le h2 l, vLt_le h3 l⟩

/-- **Each notation up to a is below φ(a,b,c).** -/
theorem le_lt_p1 : ∀ x : 𝔐.N, Vn x → cV x a ≠ .gt → vLt x (p3 a b c) := by
  refine strong1 (R := fun x => Vn x → cV x a ≠ .gt → vLt x (p3 a b c)) (by odd [sig_vn.ap1, OFn.sig, ofn_cV.app2, sig_vLt.ap2]) fun x ih hx l => ?_
  rcases vn_out hx with rfl | ⟨d, e, f, r, rfl⟩
  · exact zero_vLt
  obtain ⟨l1, l2, l3⟩ := part_lt hx
  obtain ⟨⟨-, v2, v3⟩, -⟩ := vn_p3.mp (vn_head hx).1
  have s2 : e < tv d e f r := by have := a2_lt (tv_ne d e f r); rwa [a2_tv] at this
  have s3 : f < tv d e f r := by have := a3_lt (tv_ne d e f r); rwa [a3_tv] at this
  exact tv_ltp (p3_lt1 (vLt_le l1 l) (ih _ s2 v2 (vLt_le l2 l).le) (ih _ s3 v3 (vLt_le l3 l).le))
theorem lt_p1 (h : Vn a) : vLt a (p3 a b c) := le_lt_p1 a h (by rw [cV_refl]; simp)

theorem s2_lt : b < tv a b c r := by have := a2_lt (tv_ne a b c r); rwa [a2_tv] at this
theorem s3_lt : c < tv a b c r := by have := a3_lt (tv_ne a b c r); rwa [a3_tv] at this
theorem p3_z2 (h : vLt b b') : vLt (p3 a b 0) (p3 a b' 0) := p3_lt2 h zero_vLt
/-- A notation with a rest is above its head. -/
theorem head_lt (h : Vn (tv a b c r)) (r0 : r ≠ 0) : vLt (p3 a b c) (tv a b c r) := vLt_same.mpr (pos_vn (vn_head h).2 r0)
open Classical in
theorem p2_step (h : Vn (tv d e f r)) (he : cV e (p3 a e 0) ≠ .gt) (hf : cV f (p3 a f 0) ≠ .gt) : cV (tv d e f r) (p3 a (tv d e f r) 0) = if r = 0 ∧ vLt a d then .eq else .lt := by
  obtain ⟨-, l2, l3⟩ := part_lt h
  have ke := le_vLt he (p3_z2 (a := a) l2)
  have kf := le_vLt hf (p3_z2 (a := a) l3)
  have vr := (vn_head h).2
  rw [cV_tv, cV_p3]
  cases o : cV d a
  · rw [if_neg fun q => vLt_irr (vLt_tr q.2 o), cV_of_lt ke, cV_of_lt kf]; rfl
  · have n : ¬ vLt a d := fun q => by rw [cV_of_gt q] at o; cases o
    rw [if_neg fun q => n q.2, cV_of_lt l2, cV_of_lt kf]; rfl
  · have g := cV_gt.mp o
    rcases eq_or_ne r 0 with rfl | r0
    · rw [if_pos ⟨rfl, g⟩]; simp [cV_refl]
    · rw [if_neg fun q => r0 q.1, cV_of_gt (head_lt h r0)]; rfl
theorem p2_le (a : 𝔐.N) : ∀ b : 𝔐.N, Vn b → cV b (p3 a b 0) ≠ .gt := by
  refine strong1 (R := fun b => Vn b → cV b (p3 a b 0) ≠ .gt) (by odd [sig_vn.ap1, OFn.sig, ofn_cV.app2]) fun x ih hx => ?_
  classical
  rcases vn_out hx with rfl | ⟨d, e, f, r, rfl⟩
  · exact (show vLt 0 (p3 _ _ _) from zero_vLt).le
  obtain ⟨⟨-, v2, v3⟩, -⟩ := vn_p3.mp (vn_head hx).1
  rw [p2_step hx (ih _ s2_lt v2) (ih _ s3_lt v3)]; split_ifs <;> simp
open Classical in
/-- **b against φ(a,b,0)**, for b with the first term φ(a',b',c'): it is below, except if there is no further term and a < a'. -/
theorem le_p2 (h : Vn (tv a' b' c' r')) : cV (tv a' b' c' r') (p3 a (tv a' b' c' r') 0) = if r' = 0 ∧ vLt a a' then .eq else .lt := by
  obtain ⟨⟨-, v2, v3⟩, -⟩ := vn_p3.mp (vn_head h).1; exact p2_step h (p2_le a _ v2) (p2_le a _ v3)
theorem lt_p2 (h : Vn b) (hc : vLt 0 c) : vLt b (p3 a b c) := le_vLt (p2_le a b h) (p3_lt3 hc)

open Classical in
theorem p3_step (h : Vn (tv d e f r)) (he : cV e (p3 a b e) ≠ .gt) (hf : cV f (p3 a b f) ≠ .gt) :
    cV (tv d e f r) (p3 a b (tv d e f r)) = if r = 0 ∧ ((vLt a d ∧ vLt b (p3 d e f)) ∨ (cV d a = .eq ∧ vLt b e)) then .eq else .lt := by
  obtain ⟨-, l2, l3⟩ := part_lt h
  have ke := le_vLt he (p3_lt3 (a := a) (b := b) l2)
  have kf := le_vLt hf (p3_lt3 (a := a) (b := b) l3)
  have vr := (vn_head h).2
  have H : r = 0 ∨ vLt (p3 d e f) (tv d e f r) := or_iff_not_imp_left.mpr (head_lt h)
  rw [cV_tv, cV_p3]
  cases o : cV d a
  · rw [if_neg, cV_of_lt ke, cV_of_lt kf]
    · rfl
    · rintro ⟨-, q | q⟩; exacts [vLt_irr (vLt_tr q.1 o), by cases q.1]
  · have n : ¬ vLt a d := fun q => by rw [cV_of_gt q] at o; cases o
    cases o' : cV e b
    · rw [if_neg, cV_of_lt kf]
      · rfl
      · rintro ⟨-, q | q⟩; exacts [n q.1, vLt_irr (vLt_tr q.2 o')]
    · rw [if_neg, cV_of_lt l3]
      · rfl
      · rintro ⟨-, q | q⟩; exacts [n q.1, by rw [cV_of_gt q.2] at o'; cases o']
    · have g := cV_gt.mp o'
      rcases H with rfl | H
      · rw [if_pos ⟨rfl, .inr ⟨rfl, g⟩⟩]; simp [cV_refl]
      · have r0 : r ≠ 0 := by rintro rfl; exact vLt_irr H
        rw [if_neg fun q => r0 q.1, cV_of_gt H]; rfl
  · have g := cV_gt.mp o
    have n : ¬ (Ordering.gt = .eq) := by simp
    cases o' : cV b (p3 d e f)
    · rcases H with rfl | H
      · rw [if_pos ⟨rfl, .inl ⟨g, o'⟩⟩]; simp [cV_refl]
      · have r0 : r ≠ 0 := by rintro rfl; exact vLt_irr H
        rw [if_neg fun q => r0 q.1, cV_of_gt H]; rfl
    · rw [if_neg]
      · simp
      · rintro ⟨-, q | q⟩; exacts [(by rw [cV_of_lt q.2] at o'; cases o'), (by cases q.1)]
    · rw [if_neg]
      · rfl
      · rintro ⟨-, q | q⟩; exacts [(by rw [cV_of_lt q.2] at o'; cases o'), (by cases q.1)]
theorem p3_le (a b : 𝔐.N) : ∀ c : 𝔐.N, Vn c → cV c (p3 a b c) ≠ .gt := by
  refine strong1 (R := fun c => Vn c → cV c (p3 a b c) ≠ .gt) (by odd [sig_vn.ap1, OFn.sig, ofn_cV.app2]) fun x ih hx => ?_
  classical
  rcases vn_out hx with rfl | ⟨d, e, f, r, rfl⟩
  · exact (show vLt 0 (p3 _ _ _) from zero_vLt).le
  obtain ⟨⟨-, v2, v3⟩, -⟩ := vn_p3.mp (vn_head hx).1
  rw [p3_step hx (ih _ s2_lt v2) (ih _ s3_lt v3)]; split_ifs <;> simp
/-- **c is below φ(a,b,c)**, for c with the first term φ(a',b',c'), except if there is no further term and a < a', b < φ(a',b',c') or a = a', b < b'. -/
theorem le_p3 (h : Vn (tv a' b' c' r')) : vLt (tv a' b' c' r') (p3 a b (tv a' b' c' r')) ↔ ¬ (r' = 0 ∧ ((vLt a a' ∧ vLt b (p3 a' b' c')) ∨ (cV a' a = .eq ∧ vLt b b'))) := by
  classical
  obtain ⟨⟨-, v2, v3⟩, -⟩ := vn_p3.mp (vn_head h).1; rw [vLt, p3_step h (p3_le a b _ v2) (p3_le a b _ v3)]; split_ifs with q
  exacts [iff_of_false (by simp) (not_not.mpr q), iff_of_true rfl q]

/-! ### When φ(a,b,c) is a notation -/

theorem vn_p3zz (h : Vn a) : Vn (p3 a 0 0) := vn_p3.mpr ⟨⟨h, vn_zero, vn_zero⟩, lt_p1 h, zero_vLt, zero_vLt⟩
/-- **φ(a,b,0)**, for b with the first term φ(a',b',c'). -/
theorem vn_p3z (h : Vn a) (k : Vn (tv a' b' c' r')) : Vn (p3 a (tv a' b' c' r') 0) ↔ ¬ (r' = 0 ∧ vLt a a') := by
  classical
  have e := le_p2 (a := a) k
  rw [vn_p3]
  refine ⟨fun q c => ?_, fun q => ⟨⟨h, k, vn_zero⟩, lt_p1 h, by rw [vLt, e, if_neg q], zero_vLt⟩⟩
  have := q.2.2.1; rw [vLt, e, if_pos c] at this; cases this
/-- **φ(a,b,c)**, for c with the first term φ(a',b',c'). -/
theorem vn_p3n (h : Vn a) (h' : Vn b) (k : Vn (tv a' b' c' r')) :
    Vn (p3 a b (tv a' b' c' r')) ↔ ¬ (r' = 0 ∧ ((vLt a a' ∧ vLt b (p3 a' b' c')) ∨ (cV a' a = .eq ∧ vLt b b'))) := by
  rw [vn_p3, ← le_p3 k]; exact ⟨fun q => q.2.2.2, fun q => ⟨⟨h, h', k⟩, lt_p1 h, lt_p2 h' zero_vLt, q⟩⟩
end LogicUnity.CrossRepo.WeakBase.Ram
