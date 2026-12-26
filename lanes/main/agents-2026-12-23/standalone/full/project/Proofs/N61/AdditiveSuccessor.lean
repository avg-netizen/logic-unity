-- Origin: logic-lineages, module Proofs.N61.AdditiveSuccessor; 226 of 254 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import Proofs.N61.IV6Levels
import Proofs.N61.ZeroLanguage

/-! # AdditiveSuccessor

15 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`AbsorbCofinal`, `row_reflexive`, `finite_sup_lt`, `rowOne_right_at_limit`, `rowOne_strict_principal`,
`rowOne_strict_absorbs`, `positive_of_strict_rowOne`, `map_matrix`, `rowOne_additive_succ_iff`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

def AbsorbCofinal (a : Ord) : Prop :=
  ∀ p < a, ∃ d < a, p < d ∧ p+d = d

theorem row_reflexive {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    {k : ℕ} (hk : 0 < k) (hA : A k) (a : Ord) : R k a a :=
  (hR.2 k hk hA a a).mpr ⟨le_rfl,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem finite_sup_lt {a : Ord} (ha : 0 < a) {n : ℕ} (w : Fin n → Ord)
    (hw : ∀ i, w i < a) : Finset.univ.sup w < a := by
  apply (Finset.sup_lt_iff (by exact ha)).mpr
  exact fun i _ => hw i

theorem rowOne_right_at_limit {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    (hA : A 1) {a b : Ord} (hab : a < b)
    (hLim : ∀ p < b, ∃ d < b, p < d)
    (h : ∀ d, a ≤ d → d < b → R 1 a d) : R 1 a b := by
  refine (hR.2 1 Nat.one_pos hA a b).mpr ⟨hab.le,fun ks hks n p hp v hv => ?_⟩
  refine ⟨one_block_up hab.le p ks hks v,?_⟩
  intro hS
  rcases ks with (_|⟨k,(_|⟨l,ls⟩)⟩)
  · exact hS
  · obtain ⟨w,hw,hW⟩ := hS
    obtain ⟨d,hd,hMax⟩ := hLim (max a (Finset.univ.sup w))
      (max_lt hab (finite_sup_lt ((zero_le : 0 ≤ a).trans_lt hab) w hw))
    have hAd : a ≤ d := (le_max_left _ _).trans hMax.le
    have hD := (hR.2 1 Nat.one_pos hA a d).mp (h d hAd hd)
    apply (hD.2 [k] (by simp) n p hp v hv).mpr
    exact ⟨w,fun i => (Finset.le_sup (f := w) (Finset.mem_univ i)).trans_lt
      ((le_max_right _ _).trans_lt hMax),hW⟩
  · simp at hks

theorem rowOne_strict_principal {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    (hA : A 1) {a b : Ord} (hab : a < b) (h : R 1 a b) : IsPrincipal (· + ·) a := by
  apply isPrincipal_add_iff_add_lt_ne_self.mpr
  intro i hi j hj hij
  let p : Matrix := .neg (.add 1 2 0)
  let v : ℕ → Ord := fun k => if k = 0 then i else j
  have hV : ∀ k < 2, v k < a := by
    intro k _
    unfold v
    split <;> assumption
  have hp : p.inScope ([1].sum+2) := by simp [p,Matrix.inScope]
  have hs : sigma R A true b p [1] v := by
    refine ⟨fun _ => a,fun _ => hab,?_⟩
    simp [sigma,p,Matrix.eval,v,hij]
  obtain ⟨w,hw,hW⟩ := ((hR.2 1 Nat.one_pos hA a b).mp h).2 [1] (by simp) 2 p hp v hV |>.mpr hs
  have he : i+j = w 0 := by simpa [sigma,p,Matrix.eval,v] using hW
  exact (hw 0).ne (he.symm.trans hij)

theorem rowOne_strict_absorbs {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    (hA : A 1) {a b : Ord} (hab : a < b) (h : R 1 a b) : AbsorbCofinal a := by
  intro c hc
  let p : Matrix := .neg (.conj (.neg (.le 0 1)) (.add 1 0 0))
  let v : ℕ → Ord := fun _ => c
  have hp : p.inScope ([1].sum+1) := by simp [p,Matrix.inScope]
  have hA' := (rowOne_strict_principal hR hA hab h).add_eq_right hc
  have hs : sigma R A true b p [1] v := by
    refine ⟨fun _ => a,fun _ => hab,?_⟩
    simp [sigma,p,Matrix.eval,v,hc.not_ge,hA']
  obtain ⟨w,hw,hW⟩ := ((hR.2 1 Nat.one_pos hA a b).mp h).2 [1] (by simp) 1 p hp v (fun _ _ => hc) |>.mpr hs
  refine ⟨w 0,hw 0,?_⟩
  simpa [sigma,p,Matrix.eval,v,not_le] using hW

theorem positive_of_strict_rowOne {R : Rows} {A : ℕ → Prop} {additive : Bool}
    (hR : presents A additive R) (hA : A 1) {a b : Ord} (hab : a < b) (h : R 1 a b) : 0 < a := by
  by_contra! ha
  have e : a = 0 := le_antisymm ha zero_le
  subst a
  exact zero_row_strict_impossible hR Nat.one_pos hA hab h

/-- Push one new point down, but keep all the old points in the finite diagram. -/
noncomputable def replaceTop (a d x : Ord) : Ord := if x = a then d else x

theorem replaceTop_le {a d M x y : Ord} (hM : M < d) (hd : d < a)
    (hx : x = a ∨ x ≤ M) (hy : y = a ∨ y ≤ M) :
    replaceTop a d x ≤ replaceTop a d y ↔ x ≤ y := by
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · simp
  · have ha := hy.trans_lt (hM.trans hd)
    simp [replaceTop,ha.ne,(hy.trans_lt hM).not_ge,ha.not_ge]
  · have ha := hx.trans_lt (hM.trans hd)
    simp [replaceTop,ha.ne,hx.trans hM.le,ha.le]
  · have h₁ := hx.trans_lt (hM.trans hd)
    have h₂ := hy.trans_lt (hM.trans hd)
    simp [replaceTop,h₁.ne,h₂.ne]

theorem replaceTop_add {a d M x y z : Ord} (hM : M+M < d) (hd : d < a) (hD : M+d=d)
    (hP : IsPrincipal (· + ·) a) (h0 : 0 < d)
    (hx : x = a ∨ x ≤ M) (hy : y = a ∨ y ≤ M) (hz : z = a ∨ z ≤ M) :
    replaceTop a d x + replaceTop a d y = replaceTop a d z ↔ x+y = z := by
  have hMd : M < d := (Ordinal.le_add_right M M).trans_lt hM
  have hMa : M < a := hMd.trans hd
  have old (x : Ord) (hx : x ≤ M) : replaceTop a d x = x := if_neg (hx.trans_lt hMa).ne
  have top : replaceTop a d a = d := if_pos rfl
  have hAM {x : Ord} (hx : x ≤ M) : x+a=a := hP.add_eq_right (hx.trans_lt hMa)
  have hDM {x : Ord} (hx : x ≤ M) : x+d=d :=
    le_antisymm ((add_le_add_left hx d).trans_eq hD) (Ordinal.le_add_left d x)
  have grow (x y : Ord) (hy : 0 < y) : x < x+y := by
    simpa only [add_zero] using (Ordinal.isNormal_add_right x).strictMono hy
  have hAA := grow a a (h0.trans hd)
  have hDD := grow d d h0
  rcases hx with rfl|hx <;> rcases hy with rfl|hy <;> rcases hz with rfl|hz
  · simp [top,hAA.ne',hDD.ne']
  · simp [top,old z hz,(hz.trans_lt (hMd.trans hDD)).ne',(hz.trans_lt (hMa.trans hAA)).ne']
  · rw [top,old y hy]
    by_cases hh : y = 0
    · simp [hh]
    · simp [(grow d y (pos_of_ne_zero hh)).ne',(grow _ y (pos_of_ne_zero hh)).ne']
  · rw [top,old y hy,old z hz]
    exact iff_of_false ((hz.trans_lt hMd).trans_le (Ordinal.le_add_right _ _)).ne'
      ((hz.trans_lt hMa).trans_le (Ordinal.le_add_right _ _)).ne'
  · simp [top,old x hx,hAM hx,hDM hx]
  · simp [top,old x hx,old z hz,hAM hx,hDM hx,(hz.trans_lt hMd).ne',(hz.trans_lt hMa).ne']
  · have hh : x+y ≤ M+M := add_le_add hx hy
    simp [top,old x hx,old y hy,(hh.trans_lt hM).ne,(hh.trans_lt (hM.trans hd)).ne]
  · simp [old x hx,old y hy,old z hz]

theorem replaceTop_eq {a d M x y : Ord} (hM : M < d) (hd : d < a)
    (hx : x = a ∨ x ≤ M) (hy : y = a ∨ y ≤ M) :
    replaceTop a d x = replaceTop a d y ↔ x = y := by
  rw [le_antisymm_iff,le_antisymm_iff,replaceTop_le hM hd hx hy,replaceTop_le hM hd hy hx]

theorem rowOne_replaceTop {R : Rows} {A : ℕ → Prop} {additive : Bool}
    (hR : presents A additive R) (hA : A 1) {a d M x y : Ord} (hM : M < d) (hd : d < a)
    (hx : x = a ∨ x ≤ M) (hy : y = a ∨ y ≤ M)
    (hCut : x ≤ M → ¬ R 1 x a → ¬ R 1 x d) :
    R 1 (replaceTop a d x) (replaceTop a d y) ↔ R 1 x y := by
  have hMa := hM.trans hd
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · simpa [replaceTop] using
      (iff_of_true (row_reflexive hR Nat.one_pos hA d) (row_reflexive hR Nat.one_pos hA _))
  · rw [replaceTop,if_pos rfl,replaceTop,if_neg (hy.trans_lt hMa).ne]
    exact iff_of_false (fun h => (hy.trans_lt hM).not_ge ((hR.2 1 Nat.one_pos hA _ _).mp h).1)
      (fun h => (hy.trans_lt hMa).not_ge ((hR.2 1 Nat.one_pos hA _ _).mp h).1)
  · rw [replaceTop,if_neg (hx.trans_lt hMa).ne,replaceTop,if_pos rfl]
    exact ⟨fun h => by_contra (fun hn => hCut hx hn h),
      fun h => rowOne_between hR hA (hx.trans hM.le) hd.le h⟩
  · simp [replaceTop,(hx.trans_lt hMa).ne,(hy.trans_lt hMa).ne]

theorem map_matrix {R : Rows} {A : ℕ → Prop} {additive : Bool} {p : Matrix} {n : ℕ}
    (hp : p.inScope n) {v f : ℕ → Ord}
    (hEq : ∀ i < n, ∀ j < n, f i = f j ↔ v i = v j)
    (hLe : ∀ i < n, ∀ j < n, f i ≤ f j ↔ v i ≤ v j)
    (hRo : ∀ k, A k → ∀ i < n, ∀ j < n, R k (f i) (f j) ↔ R k (v i) (v j))
    (hAd : additive = true → ∀ i < n, ∀ j < n, ∀ l < n, f i+f j=f l ↔ v i+v j=v l) :
    p.eval R A additive f ↔ p.eval R A additive v := by
  induction p with
  | eqn i j => exact hEq i hp.1 j hp.2
  | le i j => exact hLe i hp.1 j hp.2
  | row k i j => exact and_congr_right (fun hk => hRo k hk i hp.1 j hp.2)
  | add i j l => exact and_congr_right (fun ha => hAd ha i hp.1 j hp.2.1 l hp.2.2)
  | neg p ih => exact not_congr (ih hp)
  | conj p q ih ih' => exact and_congr (ih hp.1) (ih' hp.2)

theorem additive_top_finite {R : Rows} (hR : presents (· ≤ 1) true R)
    {a : Ord} (h0 : 0 < a) (hP : IsPrincipal (· + ·) a) (hC : AbsorbCofinal a)
    {n : ℕ} (v : ℕ → Ord) (hv : ∀ i < n, v i ≤ a) :
    ∃ d < a, ∀ p : Matrix, p.inScope n →
      (p.eval R (· ≤ 1) true (replaceTop a d ∘ v) ↔ p.eval R (· ≤ 1) true v) := by
  let old : Fin n → Ord := fun i => if v i < a then v i else 0
  let M := Finset.univ.sup old
  have hMa : M < a := finite_sup_lt h0 old (fun i => by
    dsimp [old]
    split <;> assumption)
  have bound (i : ℕ) (hi : i < n) : v i = a ∨ v i ≤ M := by
    by_cases h : v i < a
    · exact Or.inr (by simpa only [old,if_pos h] using
        (Finset.le_sup (f := old) (Finset.mem_univ (⟨i,hi⟩ : Fin n))))
    · exact Or.inl (le_antisymm (hv i hi) (le_of_not_gt h))
  have cut (i : Fin n) : ∃ c < a, v i < a → ¬ R 1 (v i) a → v i ≤ c ∧ ¬ R 1 (v i) c := by
    by_cases h : v i < a ∧ ¬ R 1 (v i) a
    · obtain ⟨c,hc,hx,hr⟩ : ∃ c < a, v i ≤ c ∧ ¬ R 1 (v i) c := by
        by_contra! H
        exact h.2 (rowOne_right_at_limit hR le_rfl h.1
          (fun p hp => by obtain ⟨d,hd,hpd,_⟩ := hC p hp; exact ⟨d,hd,hpd⟩)
          (fun d hd hda => H d hda hd))
      exact ⟨c,hc,fun _ _ => ⟨hx,hr⟩⟩
    · exact ⟨0,h0,fun hv hr => False.elim (h ⟨hv,hr⟩)⟩
  choose c hca hc using cut
  let K := max (M+M) (Finset.univ.sup c)
  have hK : K < a := max_lt (hP hMa hMa) (finite_sup_lt h0 c hca)
  obtain ⟨d,hd,hD,hAbs⟩ := hC K hK
  have hMd : M < d := (Ordinal.le_add_right M M).trans_lt ((le_max_left _ _).trans_lt hD)
  refine ⟨d,hd,fun p hp => map_matrix (R := R) (A := (· ≤ 1)) (additive := true) hp
    (fun i hi j hj => replaceTop_eq hMd hd (bound i hi) (bound j hj))
    (fun i hi j hj => replaceTop_le hMd hd (bound i hi) (bound j hj)) ?_ ?_⟩
  · intro k hk i hi j hj
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl|rfl
    · rw [hR.1,hR.1]
      exact replaceTop_le hMd hd (bound i hi) (bound j hj)
    · apply rowOne_replaceTop hR le_rfl hMd hd (bound i hi) (bound j hj)
      intro hm hn
      let I : Fin n := ⟨i,hi⟩
      have hdC : c I ≤ d :=
        (Finset.le_sup (f := c) (Finset.mem_univ I)).trans ((le_max_right _ _).trans hD.le)
      have hc' := hc I (hm.trans_lt hMa) hn
      exact fun h => hc'.2 (rowOne_between hR le_rfl hc'.1 hdC h)
  · intro _ i hi j hj l hl
    have hK' : M ≤ K := (Ordinal.le_add_right M M).trans (le_max_left _ _)
    have hMd' : M+d=d := le_antisymm ((add_le_add_left hK' d).trans_eq hAbs) (Ordinal.le_add_left d M)
    exact replaceTop_add ((le_max_left _ _).trans_lt hD) hd hMd' hP ((zero_le : 0 ≤ M).trans_lt hMd)
      (bound i hi) (bound j hj) (bound l hl)

theorem rowOne_additive_succ_iff {R : Rows} (hR : presents (· ≤ 1) true R) (a : Ord) :
    R 1 a (Order.succ a) ↔ 0 < a ∧ IsPrincipal (· + ·) a ∧ AbsorbCofinal a := by
  have ha : a < Order.succ a := Order.lt_succ _
  constructor
  · intro h
    exact ⟨positive_of_strict_rowOne hR le_rfl ha h,rowOne_strict_principal hR le_rfl ha h,
      rowOne_strict_absorbs hR le_rfl ha h⟩
  · rintro ⟨h0,hP,hC⟩
    refine (hR.2 1 Nat.one_pos le_rfl a _).mpr ⟨ha.le,fun ks hks n p hp v hv => ?_⟩
    refine ⟨one_block_up ha.le p ks hks v,?_⟩
    intro h
    rcases ks with (_|⟨k,(_|⟨l,ls⟩)⟩)
    · exact h
    · obtain ⟨w,hw,hW⟩ := h
      let env := push k w v
      have hEnv (i : ℕ) (hi : i < k+n) : env i ≤ a := by
        unfold env push
        split
        · simpa only [Order.lt_succ_iff] using hw _
        · exact (hv _ (by omega)).le
      have hp' : p.inScope (k+n) := by simpa using hp
      obtain ⟨d,hd,hD⟩ := additive_top_finite hR h0 hP hC env hEnv
      let w' : Fin k → Ord := fun i => replaceTop a d (w i)
      have hw' (i : Fin k) : w' i < a := by
        have hh : w i ≤ a := Order.lt_succ_iff.mp (hw i)
        by_cases H : w i = a
        · simpa [w',replaceTop,H] using hd
        · simpa [w',replaceTop,H] using lt_of_le_of_ne hh H
      refine ⟨w',hw',fun hh => hW ((hD p hp').mp ?_)⟩
      apply (matrix_eval_agrees R (· ≤ 1) true p hp' (v := push k w' v) (w := replaceTop a d ∘ env) ?_).mp hh
      intro i hi
      by_cases hI : i < k
      · simp [push,env,w',hI,Function.comp_def]
      · have hOld := hv (i-k) (by omega)
        simp [push,env,hI,replaceTop,hOld.ne,Function.comp_def]
    · simp at hks

end Proofs.N61
