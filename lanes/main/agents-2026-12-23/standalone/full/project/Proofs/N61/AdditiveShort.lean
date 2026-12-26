-- Origin: logic-lineages, module Proofs.N61.AdditiveShort; 260 of 295 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.AdditiveSuccessor

/-! # AdditiveShort

17 of the 17 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`PrincipalCofinal`, `principalCofinal_iff_absorb`, `rowOne_succ_iff_principal`, `rowOne_transitive`,
`ShortCofinal`, `rowOne_additive_short_succ_iff`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

def PrincipalCofinal (a : Ord) : Prop :=
  ∀ p < a, ∃ d < a, p < d ∧ IsPrincipal (· + ·) d

theorem principalCofinal_iff_absorb {a : Ord} : PrincipalCofinal a ↔ AbsorbCofinal a := by
  constructor
  · intro h p hp
    obtain ⟨d,hd,hpd,hP⟩ := h p hp
    exact ⟨d,hd,hpd,hP.add_eq_right hpd⟩
  · intro h p hp
    obtain ⟨d,hd,hpd,hAbs⟩ := h p hp
    by_cases h0 : p=0
    · subst p
      exact ⟨1,(Ordinal.one_le_iff_ne_zero.mpr hpd.ne').trans_lt hd,zero_lt_one,isPrincipal_add_one⟩
    · let c : Ord := ω ^ (Ordinal.log ω p + 1)
      have hpc : p < c := lt_opow_succ_log_self one_lt_omega0 _
      have hcd : c ≤ d := by
        have h := mul_le_mul_left' (Ordinal.opow_log_le_self ω h0) (ω : Ord)
        -- Multiplication by omega on the right is monotone, not strictly monotone.
        have h' : (ω : Ord) ^ Ordinal.log ω p * ω ≤ p * ω :=
          mul_le_mul_right' (Ordinal.opow_log_le_self ω h0) _
        have hc : c = (ω : Ord) ^ Ordinal.log ω p * ω := by simp [c,Ordinal.opow_add]
        rw [hc]
        exact h'.trans (Ordinal.add_eq_right_iff_mul_omega0_le.mp hAbs)
      exact ⟨c,hcd.trans_lt hd,hpc,isPrincipal_add_omega0_opow _⟩

theorem rowOne_succ_iff_principal {R : Rows} (hR : presents (· ≤ 1) true R) (a : Ord) :
    R 1 a (Order.succ a) ↔ 0 < a ∧ IsPrincipal (· + ·) a ∧ PrincipalCofinal a := by
  rw [rowOne_additive_succ_iff hR,principalCofinal_iff_absorb]

theorem rowOne_transitive {R : Rows} {A : ℕ → Prop} {additive : Bool}
    (hR : presents A additive R) (hA : A 1) {a b c : Ord} (hab : R 1 a b) (hbc : R 1 b c) :
    R 1 a c := by
  have h₁ := (hR.2 1 Nat.one_pos hA a b).mp hab
  have h₂ := (hR.2 1 Nat.one_pos hA b c).mp hbc
  exact (hR.2 1 Nat.one_pos hA a c).mpr ⟨h₁.1.trans h₂.1,fun ks hk n p hp v hv =>
    (h₁.2 ks hk n p hp v hv).trans (h₂.2 ks hk n p hp v (fun i hi => (hv i hi).trans_le h₁.1))⟩

noncomputable def shortMove (a d x : Ord) : Ord := if x < a then x else d + (x-a)

theorem shortMove_old {a x : Ord} (d : Ord) (hx : x < a) : shortMove a d x = x := if_pos hx

theorem shortMove_tail (a d u : Ord) : shortMove a d (a+u) = d+u := by
  change (if a+u < a then a+u else d+(a+u-a)) = d+u
  rw [if_neg (not_lt_of_ge le_self_add),Ordinal.add_sub_cancel]

def ShortPoint (a b l x : Ord) : Prop := x ≤ b ∨ ∃ u ≤ l, x = a+u

theorem shortMove_le {a d m l x y : Ord} (hm : m < d) (hd : d < a)
    (hx : ShortPoint a m l x) (hy : ShortPoint a m l y) :
    shortMove a d x ≤ shortMove a d y ↔ x ≤ y := by
  rcases hx with hx|⟨u,hu,rfl⟩ <;> rcases hy with hy|⟨v,hv,rfl⟩
  · rw [shortMove_old _ (hx.trans_lt (hm.trans hd)),shortMove_old _ (hy.trans_lt (hm.trans hd))]
  · rw [shortMove_old _ (hx.trans_lt (hm.trans hd)),shortMove_tail]
    exact iff_of_true (hx.trans (hm.le.trans le_self_add)) (hx.trans (hm.le.trans (hd.le.trans le_self_add)))
  · rw [shortMove_old _ (hy.trans_lt (hm.trans hd)),shortMove_tail]
    exact iff_of_false ((hy.trans_lt hm).trans_le le_self_add).not_ge
      ((hy.trans_lt (hm.trans hd)).trans_le le_self_add).not_ge
  · rw [shortMove_tail,shortMove_tail,add_le_add_iff_left,add_le_add_iff_left]

theorem shortMove_eq {a d m l x y : Ord} (hm : m < d) (hd : d < a)
    (hx : ShortPoint a m l x) (hy : ShortPoint a m l y) :
    shortMove a d x = shortMove a d y ↔ x = y := by
  rw [le_antisymm_iff,le_antisymm_iff,shortMove_le hm hd hx hy,shortMove_le hm hd hy hx]

theorem shortMove_add {a d m l x y z : Ord} (hm : m+m < d) (hd : d < a) (hl : l < d)
    (haP : IsPrincipal (· + ·) a) (hdP : IsPrincipal (· + ·) d)
    (hx : ShortPoint a m l x) (hy : ShortPoint a m l y) (hz : ShortPoint a m l z) :
    shortMove a d x + shortMove a d y = shortMove a d z ↔ x+y=z := by
  have hmd : m < d := (le_self_add : m ≤ m+m).trans_lt hm
  have hma := hmd.trans hd
  have old {u : Ord} (h : u ≤ m) : shortMove a d u = u := shortMove_old _ (h.trans_lt hma)
  have xa {u : Ord} (h : u ≤ m) : u+a=a := haP.add_eq_right (h.trans_lt hma)
  have xd {u : Ord} (h : u ≤ m) : u+d=d := hdP.add_eq_right (h.trans_lt hmd)
  rcases hx with hx|⟨u,hu,rfl⟩ <;> rcases hy with hy|⟨v,hv,rfl⟩ <;>
    rcases hz with hz|⟨w,hw,rfl⟩
  · rw [old hx,old hy,old hz]
  · rw [old hx,old hy,shortMove_tail]
    have hxy : x+y ≤ m+m := add_le_add hx hy
    exact iff_of_false ((hxy.trans_lt hm).trans_le le_self_add).ne
      ((hxy.trans_lt (hm.trans hd)).trans_le le_self_add).ne
  · rw [old hx,shortMove_tail,old hz,← add_assoc,xd hx,← add_assoc,xa hx]
    exact iff_of_false ((hz.trans_lt hmd).trans_le le_self_add).ne'
      ((hz.trans_lt hma).trans_le le_self_add).ne'
  · rw [old hx,shortMove_tail,shortMove_tail,← add_assoc,xd hx,← add_assoc,xa hx]
    simp only [add_right_inj]
  · rw [shortMove_tail,old hy,old hz]
    exact iff_of_false ((hz.trans_lt hmd).trans_le (le_self_add.trans le_self_add)).ne'
      ((hz.trans_lt hma).trans_le (le_self_add.trans le_self_add)).ne'
  · rw [shortMove_tail,old hy,shortMove_tail,add_assoc,add_assoc]
    simp only [add_right_inj]
  · rw [shortMove_tail,shortMove_tail,old hz]
    exact iff_of_false ((hz.trans_lt hmd).trans_le (le_self_add.trans le_self_add)).ne'
      ((hz.trans_lt hma).trans_le (le_self_add.trans le_self_add)).ne'
  · have hdU : u+d=d := hdP.add_eq_right (hu.trans_lt hl)
    have haU : u+a=a := haP.add_eq_right ((hu.trans_lt hl).trans hd)
    rw [shortMove_tail,shortMove_tail,shortMove_tail,← add_assoc,add_assoc d u d,hdU,
      ← add_assoc,add_assoc a u a,haU]
    exact iff_of_false (((Ordinal.isNormal_add_right d).strictMono (hw.trans_lt hl)).trans_le le_self_add).ne'
      (((Ordinal.isNormal_add_right a).strictMono ((hw.trans_lt hl).trans hd)).trans_le le_self_add).ne'

theorem tail_no_strict_row {R : Rows} (hR : presents (· ≤ 1) true R) {a u b : Ord}
    (ha : 0 < a) (hu : 0 < u) (hua : u < a) (h : R 1 (a+u) b) : b = a+u := by
  have hl := ((hR.2 1 Nat.one_pos le_rfl _ _).mp h).1
  by_contra hh
  have hf : a+u < b := lt_of_le_of_ne hl (Ne.symm hh)
  have hPrincipal := rowOne_strict_principal hR le_rfl hf h
  have H : a < a+u := by simpa only [add_zero] using (Ordinal.isNormal_add_right a).strictMono hu
  exact (hPrincipal H (hua.trans H)).false

theorem shortMove_row {R : Rows} (hR : presents (· ≤ 1) true R) {a d m l x y : Ord}
    (haP : IsPrincipal (· + ·) a) (hm : m < d) (hd : d < a) (hl : l < d)
    (haR : R 1 a (a+l)) (hdR : R 1 d (d+l)) (hx : ShortPoint a m l x) (hy : ShortPoint a m l y)
    (hCut : x ≤ m → ¬ R 1 x a → ¬ R 1 x d) :
    R 1 (shortMove a d x) (shortMove a d y) ↔ R 1 x y := by
  have hma := hm.trans hd
  have h0 : 0 < d := (zero_le : 0 ≤ m).trans_lt hm
  have old {u : Ord} (h : u ≤ m) : shortMove a d u = u := shortMove_old _ (h.trans_lt hma)
  rcases hx with hx|⟨u,hu,rfl⟩ <;> rcases hy with hy|⟨v,hv,rfl⟩
  · rw [old hx,old hy]
  · rw [old hx,shortMove_tail]
    have ha' : a ≤ a+v := le_self_add
    have hd' : d ≤ d+v := le_self_add
    have harr : R 1 a (a+v) := rowOne_between hR le_rfl ha' ((Ordinal.isNormal_add_right a).monotone hv) haR
    have hNear : d+v < a := haP hd ((hv.trans_lt hl).trans hd)
    have haI : R 1 x (a+v) ↔ R 1 x a :=
      ⟨fun h => rowOne_between hR le_rfl (hx.trans hma.le) ha' h,fun h => rowOne_transitive hR le_rfl h harr⟩
    rw [haI]
    exact ⟨fun h => by_contra (fun hn => hCut hx hn (rowOne_between hR le_rfl (hx.trans hm.le) hd' h)),
      fun h => rowOne_between hR le_rfl (hx.trans (hm.le.trans hd')) hNear.le h⟩
  · rw [shortMove_tail,old hy]
    exact iff_of_false (fun h => ((hy.trans_lt hm).trans_le le_self_add).not_ge ((hR.2 1 Nat.one_pos le_rfl _ _).mp h).1)
      (fun h => ((hy.trans_lt hma).trans_le le_self_add).not_ge ((hR.2 1 Nat.one_pos le_rfl _ _).mp h).1)
  · rw [shortMove_tail,shortMove_tail]
    by_cases H : u = 0
    · subst u
      simp only [add_zero]
      exact iff_of_true (rowOne_between hR le_rfl le_self_add ((Ordinal.isNormal_add_right d).monotone hv) hdR)
        (rowOne_between hR le_rfl le_self_add ((Ordinal.isNormal_add_right a).monotone hv) haR)
    · have hp : 0 < u := pos_of_ne_zero H
      have huv : u < d := hu.trans_lt hl
      have equalD : R 1 (d+u) (d+v) ↔ u=v :=
        ⟨fun h => (add_right_inj _).mp (tail_no_strict_row hR h0 hp huv h).symm,
          fun h => h ▸ row_reflexive hR Nat.one_pos le_rfl _⟩
      have equalA : R 1 (a+u) (a+v) ↔ u=v :=
        ⟨fun h => (add_right_inj _).mp (tail_no_strict_row hR (h0.trans hd) hp (huv.trans hd) h).symm,
          fun h => h ▸ row_reflexive hR Nat.one_pos le_rfl _⟩
      exact equalD.trans equalA.symm

def ShortCofinal (R : Rows) (a l : Ord) : Prop :=
  ∀ p < a, ∃ d < a, p < d ∧ l < d ∧ IsPrincipal (· + ·) d ∧ R 1 d (d+l)

theorem shortCofinal_necessary {R : Rows} (hR : presents (· ≤ 1) true R) {a l : Ord}
    (hl : 0 < l) (hla : l < a) (h : R 1 a (Order.succ (a+l))) :
    ShortCofinal R a l := by
  intro m hm
  let p := max m l
  have hp : p < a := max_lt hm hla
  let ψ : Matrix := .neg (.conj (.neg (.le 0 2)) (.conj (.add 0 3 1) (.row 1 0 1)))
  let env : ℕ → Ord := fun i => if i=0 then p else l
  have hScope : ψ.inScope ([2].sum+2) := by simp [ψ,Matrix.inScope]
  have hEnv : ∀ i < 2, env i < a := by
    intro i _
    unfold env
    split <;> assumption
  have hRow := rowOne_between hR le_rfl le_self_add (Order.le_succ _) h
  let w : Fin 2 → Ord := fun i => if i.val = 0 then a else a+l
  have hs : sigma R (· ≤ 1) true (Order.succ (a+l)) ψ [2] env := by
    refine ⟨w,fun i => ?_,?_⟩
    · apply Order.lt_succ_iff.mpr
      unfold w
      split
      · exact le_self_add
      · rfl
    · simp [ψ,Matrix.eval,sigma,w,env,hp.not_ge,hRow]
  obtain ⟨v,hv,hV⟩ := ((hR.2 1 Nat.one_pos le_rfl a _).mp h).2 [2] (by simp) 2 ψ hScope env hEnv |>.mpr hs
  have hV' : p < v 0 ∧ v 0 + l = v 1 ∧ R 1 (v 0) (v 1) := by
    simpa [ψ,Matrix.eval,sigma,env,not_le] using hV
  have hStrict : v 0 < v 1 := by rw [← hV'.2.1]; exact lt_add_of_pos_right _ hl
  refine ⟨v 0,hv 0,(le_max_left _ _).trans_lt hV'.1,(le_max_right _ _).trans_lt hV'.1,
    rowOne_strict_principal hR le_rfl hStrict hV'.2.2,?_⟩
  exact hV'.2.1.symm ▸ hV'.2.2

theorem shortTuple_move {R : Rows} (hR : presents (· ≤ 1) true R) {a l : Ord}
    (hl : l < a) (haP : IsPrincipal (· + ·) a) (haR : R 1 a (a+l)) (hC : ShortCofinal R a l)
    {n : ℕ} (v : ℕ → Ord) (hv : ∀ i < n, v i ≤ a+l) :
    ∃ d < a, l < d ∧
      (∀ i < n, shortMove a d (v i) < a) ∧
      (∀ p : Matrix, p.inScope n →
        (p.eval R (· ≤ 1) true (shortMove a d ∘ v) ↔ p.eval R (· ≤ 1) true v)) := by
  have h0 : 0 < a := (zero_le : 0 ≤ l).trans_lt hl
  let f : Fin n → Ord := fun i => if v i < a then v i else 0
  let m := Finset.univ.sup f
  have hm : m < a := finite_sup_lt h0 f (fun i => by unfold f; split <;> assumption)
  have point (i : ℕ) (hi : i < n) : ShortPoint a m l (v i) := by
    by_cases h : v i < a
    · exact Or.inl (by simpa only [f,if_pos h] using (Finset.le_sup (f := f)
        (Finset.mem_univ (⟨i,hi⟩ : Fin n))))
    · have he : a + (v i-a) = v i := Ordinal.add_sub_cancel_of_le (not_lt.mp h)
      exact Or.inr ⟨v i-a,(add_le_add_iff_left a).mp (by rw [he]; exact hv i hi),he.symm⟩
  have hs (p : Ord) (hp : p < a) : ∃ d < a, p < d := by
    obtain ⟨d,hd,hpd,_⟩ := hC p hp
    exact ⟨d,hd,hpd⟩
  have cut (i : Fin n) : ∃ c < a, v i < a → ¬ R 1 (v i) a → v i ≤ c ∧ ¬ R 1 (v i) c := by
    by_cases h : v i < a ∧ ¬ R 1 (v i) a
    · obtain ⟨c,hc,hi,hc'⟩ : ∃ c < a, v i ≤ c ∧ ¬ R 1 (v i) c := by
        by_contra! H
        exact h.2 (rowOne_right_at_limit hR le_rfl h.1 hs (fun d hd hda => H d hda hd))
      exact ⟨c,hc,fun _ _ => ⟨hi,hc'⟩⟩
    · exact ⟨0,h0,fun hi hc => False.elim (h ⟨hi,hc⟩)⟩
  choose c hca hc using cut
  let M := max (m+m) (Finset.univ.sup c)
  have hM : M < a := max_lt (haP hm hm) (finite_sup_lt h0 c hca)
  obtain ⟨d,hd,hMd,hld,hdP,hdR⟩ := hC M hM
  have hmmd : m+m < d := (le_max_left _ _).trans_lt hMd
  have hmd : m < d := (le_self_add : m ≤ m+m).trans_lt hmmd
  refine ⟨d,hd,hld,?_,?_⟩
  · intro i hi
    rcases point i hi with h|⟨u,hu,he⟩
    · rw [shortMove_old _ (h.trans_lt hm)]
      exact h.trans_lt hm
    · rw [he,shortMove_tail]
      exact haP hd ((hu.trans_lt hld).trans hd)
  · intro p hp
    refine map_matrix (R := R) (A := (· ≤ 1)) (additive := true) hp
      (fun i hi j hj => shortMove_eq hmd hd (point i hi) (point j hj))
      (fun i hi j hj => shortMove_le hmd hd (point i hi) (point j hj)) ?_
      (fun _ i hi j hj k hk => shortMove_add hmmd hd hld haP hdP (point i hi) (point j hj) (point k hk))
    intro k hk i hi j hj
    have hk' : k=0 ∨ k=1 := by omega
    rcases hk' with rfl|rfl
    · rw [hR.1,hR.1]
      exact shortMove_le hmd hd (point i hi) (point j hj)
    · apply shortMove_row hR haP hmd hd hld haR hdR (point i hi) (point j hj)
      intro hOld hFail hR'
      let j : Fin n := ⟨i,hi⟩
      have H := hc j (hOld.trans_lt hm) hFail
      have hcd : c j ≤ d := (Finset.le_sup (f := c) (Finset.mem_univ j)).trans
        ((le_max_right _ _).trans hMd.le)
      exact H.2 (rowOne_between hR le_rfl H.1 hcd hR')

theorem rowOne_additive_short_succ_iff {R : Rows} (hR : presents (· ≤ 1) true R) {a l : Ord}
    (hl : 0 < l) (hla : l < a) :
    R 1 a (Order.succ (a+l)) ↔ IsPrincipal (· + ·) a ∧ R 1 a (a+l) ∧ ShortCofinal R a l := by
  have ha : a ≤ a+l := le_self_add
  have hab : a < Order.succ (a+l) := ha.trans_lt (Order.lt_succ _)
  constructor
  · intro h
    exact ⟨rowOne_strict_principal hR le_rfl hab h,
      rowOne_between hR le_rfl ha (Order.le_succ _) h,shortCofinal_necessary hR hl hla h⟩
  · rintro ⟨haP,haR,hC⟩
    refine (hR.2 1 Nat.one_pos le_rfl a _).mpr ⟨hab.le,fun ks hks n p hp v hv => ?_⟩
    refine ⟨one_block_up hab.le p ks hks v,?_⟩
    intro h
    rcases ks with (_|⟨k,(_|⟨l',ls⟩)⟩)
    · exact h
    · obtain ⟨w,hw,hW⟩ := h
      let env := push k w v
      have hEnv (i : ℕ) (hi : i < k+n) : env i ≤ a+l := by
        unfold env push
        split
        · exact Order.lt_succ_iff.mp (hw _)
        · exact (hv _ (by omega)).le.trans ha
      have hp' : p.inScope (k+n) := by simpa using hp
      obtain ⟨d,hd,_,hLt,hM⟩ := shortTuple_move hR hla haP haR hC env hEnv
      let w' : Fin k → Ord := fun i => shortMove a d (w i)
      have hNew (i : Fin k) : w' i < a := by
        have hNow := hLt i.val (i.isLt.trans_le (Nat.le_add_right _ _))
        simpa [env,push,i.isLt,w'] using hNow
      refine ⟨w',hNew,fun hh => hW ((hM p hp').mp ?_)⟩
      apply (matrix_eval_agrees R (· ≤ 1) true p hp' (v := push k w' v) (w := shortMove a d ∘ env) ?_).mp hh
      intro i hi
      by_cases hI : i < k
      · simp [push,env,w',hI]
      · have hOld := hv (i-k) (by omega)
        simp [push,env,hI,shortMove_old _ hOld]
    · simp at hks

end Proofs.N61
