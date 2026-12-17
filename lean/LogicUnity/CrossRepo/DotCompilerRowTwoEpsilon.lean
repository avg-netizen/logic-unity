import LogicUnity.CrossRepo.DotCompilerOmegaPower
import LogicUnity.CrossRepo.RnII3Canonical313

/-! A top-spanning row-two edge forces an epsilon index. The
star wrapper is therefore a cofinal supplier of epsilon-index codes,
but not an epsilon ceiling: the first core component already lacks
the necessary two forward row-two targets for a two-slot suffix. -/
namespace LogicUnity.CrossRepo.DotCompilerRowTwoEpsilon

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSerialCalibration RnGeneralCoreHierarchy RnCodedMinima RnCanonicalValueLimit RnKappaIndex
open UnitNotationCompilerPowOmega DotCompilerSerialAll DotCompilerOmegaPower RnKappaRecursion RnCarlsonRecurrence
open scoped Ordinal

abbrev O := Ordinal.{0}
private abbrev rows := RnWilken313.rows
private theorem hR : presents (· ≤ 2) false rows := RnWilken313.presents_rows

private theorem value_spec {c : ℕ} (hc : pattern 2 c) :
    valueIs rows 2 c (canonicalValue 2 c) := by
  rw [← codeValue_eq_canonical hR hc]
  exact codeValue_valueIs hR hc

theorem spanning_edge_epsilon {c : ℕ} (hc : pattern 2 c) (hsize : 1 < size c)
    (he : rel c 2 0 (size c-1)) :
    (ω : O)^valueIndex (asValue c hc) = valueIndex (asValue c hc) := by
  let α := valueIndex (asValue c hc)
  let H := canonicalValue 2 c
  let κ := kappaVal rows α
  have ai : α < canonicalAnswer 2 := valueIndex_lt_answer _
  have eH : lhVal α = H := lhVal_valueIndex _
  have km : Min1 (rows 1) κ := (kappaVal_spec hR ai).1
  obtain ⟨⟨f,hf,ht⟩,hmin⟩ := value_spec hc
  let z : Fin (size c) := ⟨0,hc.1⟩
  let j : Fin (size c) := ⟨size c-1,by omega⟩
  have jt : f j = H := by
    apply le_antisymm (ht.2 ⟨j,rfl⟩)
    obtain ⟨i,hi⟩ := ht.1
    rw [←hi]
    exact hf.1.monotone (show i.val ≤ j.val by change i.val ≤ size c-1; have := i.isLt; omega)
  have zj : f z < H := jt ▸ hf.1 (show z < j by change 0 < size c-1; omega)
  have e2 : rows 2 (f z) H := jt ▸ hf.2 2 le_rfl z j he
  have e1 := rows2_rows1 hR e2
  have kRoot : κ = root (rows 1) H := (kappaVal_eq_root_lhVal rows ai).trans (congrArg _ eH)
  have f0 : κ < f z := by
    have h : κ ≤ f z := kRoot ▸ root_le_of e1
    refine lt_of_le_of_ne h ?_
    intro eq
    exact RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide) km
      (eq.symm ▸ zj) (eq.symm ▸ e2)
  have l (i : Fin (size c)) : κ < f i := f0.trans_le (hf.1.monotone (Nat.zero_le _))
  have ap : 0 < α := by
    by_contra! no
    have az := le_antisymm no (zero_le (a:=α))
    have H0 : H=0 := eH.symm.trans (az ▸ lhVal_zero)
    have zz : f z < 0 := H0 ▸ zj
    exact not_lt_zero zz
  by_contra bad
  change (ω : O)^α ≠ α at bad
  obtain ⟨γ,β,az,bα⟩ := exists_add_opow_last α ap
  have ltβα : β < α := by
    have le := (right_le_opow β one_lt_omega0).trans bα
    refine lt_of_le_of_ne le ?_
    intro eq
    rw [eq] at bα
    exact bad (le_antisymm bα (right_le_opow _ one_lt_omega0))
  have hH : H = κ + lhVal β := by
    have eq := lhVal_add_opow hR (az ▸ ai)
    rw [←az] at eq
    exact eH.symm.trans eq
  let v (i : Fin (size c)) := f i - κ
  have sum (i : Fin (size c)) : κ + v i = f i := Ordinal.add_sub_cancel_of_le (l i).le
  have pv (i : Fin (size c)) : 0 < v i := by
    by_contra! no
    have zz := le_antisymm no (zero_le (a:=v i))
    exact (l i).not_ge (by rw [←sum i,zz,add_zero])
  have sm : StrictMono v := by
    intro i j he
    apply (add_lt_add_iff_left κ).1
    rw [sum,sum]
    exact hf.1 he
  have vc : covers rows 2 c v := by
    refine ⟨sm,?_⟩
    intro k hk i j e
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · exact sm.monotone (show i ≤ j from e)
    have edge := hf.2 k hk i j e
    have ij := presented_row_le hR hk edge
    rw [←sum i,←sum j] at edge ij
    have mono := (add_le_add_iff_left κ).1 ij
    have iso := min1_shift_iff hR km (pv i) mono
    rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
    · exact iso.1.1 edge
    · exact iso.2.1 edge
  have vt : v j = lhVal β := by
    apply (add_right_inj κ).1
    rw [sum,jt,hH]
  have vtop : IsGreatest (Set.range v) (lhVal β) := by
    refine ⟨⟨j,vt⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    rw [←vt]
    exact sm.monotone (show i.val ≤ j.val by change i.val ≤ size c-1; have := i.isLt; omega)
  have lB := hmin ⟨v,vc,vtop⟩
  exact (lhVal_strictMono ltβα ai).not_ge (eH.trans_le lB)

def star (c : ℕ) : ℕ :=
  encodeMatrix 2 (size c+1) fun k i j =>
    decide (i=j ∨ i=0) || (decide (0 < i ∧ 0 < j) && rawRowBit c k (i-1) (j-1))

theorem star_size (c : ℕ) : size (star c) = size c+1 := size_encodeMatrix _ _ _

theorem star_rel {c k i j : ℕ} (hk : 1 ≤ k) (hb : k ≤ 2)
    (hi : i < size c+1) (hj : j < size c+1) :
    rel (star c) k i j ↔ i=j ∨ i=0 ∨ (0 < i ∧ 0 < j ∧ rel c k (i-1) (j-1)) := by
  rw [star,rel_encodeMatrix _ _ _ hk hb hi hj]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,rawRowBit_spec _ _ _ _ (by omega : k ≠ 0)]
  tauto

theorem star_pattern {c : ℕ} (hc : pattern 2 c) : pattern 2 (star c) := by
  refine ⟨by rw [star_size]; omega, ?_⟩
  intro k hk x hx y hy z hz
  rw [star_size] at hx hy hz
  let c' := rootWrap c
  have hcmp {u v : ℕ} (hu : u < size c+1) (hv : v < size c+1) :
      rel (star c) 1 u v ↔ rel c' 1 u v := by
    rw [star_rel (by decide) (by decide) hu hv, wrap_rel (by decide) (by decide) hu hv]
    tauto
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · have h := (wrap_pattern hc).2 0 (by decide) x (by rw [wrap_size];exact hx)
        y (by rw [wrap_size];exact hy) z (by rw [wrap_size];exact hz)
    simp only [zero_add] at h ⊢
    refine ⟨(hcmp hx hx).2 h.1, ?_, ?_, ?_⟩
    · intro p
      exact (show x ≤ y from h.2.1 ((hcmp hx hy).1 p))
    · intro p q
      exact (hcmp hx hz).2 (h.2.2.1 ((hcmp hx hy).1 p) ((hcmp hy hz).1 q))
    · intro p q r
      exact (hcmp hx hy).2 (h.2.2.2 (show x ≤ y from p) (show y ≤ z from q) ((hcmp hx hz).1 r))
  · have e {u v : ℕ} (hu : u < size c+1) (hv : v < size c+1) :=
      star_rel (c:=c) (k:=2) (by decide) le_rfl hu hv
    have l {u v : ℕ} (hu : u < size c+1) (hv : v < size c+1)
        (h : rel (star c) 1 u v) : u ≤ v := by
      rcases (star_rel (by decide) (by decide) hu hv).1 h with rfl | rfl | ⟨up,vp,hh⟩
      · rfl
      · omega
      · have := pattern_rel_le hc 1 (by decide) (by omega : u-1<size c) (by omega : v-1<size c) hh
        omega
    have unroll {u v : ℕ} (hu : u < size c+1) (hv : v < size c+1) (up : 0 < u) (vp : 0 < v)
        (h : rel (star c) 1 u v) : rel c 1 (u-1) (v-1) := by
      rcases (star_rel (by decide) (by decide) hu hv).1 h with rfl | rfl | ⟨_,_,hh⟩
      · exact (hc.2 0 (by decide) (u-1) (by omega) (u-1) (by omega) (u-1) (by omega)).1
      · omega
      · exact hh
    refine ⟨(e hx hx).2 (Or.inl rfl), ?_, ?_, ?_⟩
    · intro h
      rcases (e hx hy).1 h with rfl | rfl | ⟨xp,yp,hh⟩
      · exact (star_rel (by decide) (by decide) hx hx).2 (Or.inl rfl)
      · exact (star_rel (by decide) (by decide) hx hy).2 (Or.inr (Or.inl rfl))
      · exact (star_rel (by decide) (by decide) hx hy).2 (Or.inr (Or.inr ⟨xp,yp,
          subRow hc (by decide) le_rfl (by omega) (by omega) hh⟩))
    · intro h h'
      rcases (e hx hy).1 h with rfl | rfl | ⟨xp,yp,hh⟩
      · exact h'
      · exact (e hx hz).2 (Or.inr (Or.inl rfl))
      · rcases (e hy hz).1 h' with rfl | rfl | ⟨_,zp,tt⟩
        · exact h
        · omega
        · exact (e hx hz).2 (Or.inr (Or.inr ⟨xp,zp,
            (hc.2 1 (by decide) (x-1) (by omega) (y-1) (by omega) (z-1) (by omega)).2.2.1 hh tt⟩))
    · intro a b h
      rcases (e hx hz).1 h with eq | rfl | ⟨xp,zp,hh⟩
      · obtain rfl : x=y := le_antisymm (l hx hy a) (eq ▸ l hy hz b)
        exact (e hx hx).2 (Or.inl rfl)
      · exact (e hx hy).2 (Or.inr (Or.inl rfl))
      · have yp := xp.trans_le (l hx hy a)
        exact (e hx hy).2 (Or.inr (Or.inr ⟨xp,yp,
          (hc.2 1 (by decide) (x-1) (by omega) (y-1) (by omega) (z-1) (by omega)).2.2.2
            (unroll hx hy xp yp a) (unroll hy hz yp zp b) hh⟩))

theorem star_index_epsilon {c : ℕ} (hc : pattern 2 c) :
    (ω : O)^valueIndex (asValue (star c) (star_pattern hc)) =
      valueIndex (asValue (star c) (star_pattern hc)) := by
  apply spanning_edge_epsilon (star_pattern hc)
  · rw [star_size]; have := hc.1; omega
  · rw [star_size,Nat.add_sub_cancel]
    exact (star_rel (by decide) le_rfl (by omega) (by omega)).2 (Or.inr (Or.inl rfl))

theorem star_top_ge {c : ℕ} (hc : pattern 2 c) :
    canonicalValue 2 c ≤ canonicalValue 2 (star c) := by
  let d := star c
  have hd := star_pattern hc
  let g (i : Fin (size c)) : Fin (size d) := ⟨i.val+1,by rw [star_size]; omega⟩
  obtain ⟨⟨f,hf,ht⟩,_⟩ := value_spec hd
  have hc' : covers rows 2 c (f ∘ g) := by
    refine ⟨fun _ _ h => hf.1 (Nat.add_lt_add_right h 1),?_⟩
    intro k hk i j e
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · exact hf.1.monotone (Nat.add_le_add_right (show i.val ≤ j.val from e) 1)
    · apply hf.2 k hk (g i) (g j)
      apply (star_rel (i:=i.val+1) (j:=j.val+1) hp hk (Nat.add_lt_add_right i.isLt 1) (Nat.add_lt_add_right j.isLt 1)).2
      exact Or.inr (Or.inr ⟨by omega,by omega, by simpa only [g, Nat.add_sub_cancel] using e⟩)
  let j : Fin (size c) := ⟨size c-1,by have := hc.1; omega⟩
  have hg : IsGreatest (Set.range (f ∘ g)) (f (g j)) := by
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hc'.1.monotone (show x.val ≤ j.val by change x.val ≤ size c-1; have := x.isLt; omega)
  exact ((value_spec hc).2 ⟨_,hc',hg⟩).trans (ht.2 ⟨_,rfl⟩)

theorem star_index_ge {c : ℕ} (hc : pattern 2 c) :
    valueIndex (asValue c hc) ≤ valueIndex (asValue (star c) (star_pattern hc)) :=
  (valueIndex_le_iff _ _).2 (star_top_ge hc)

/-- Two distinct forward targets cannot both be realized by the
first proper row-two target. This rejects interpreting the star as
the least epsilon ceiling for a nontrivial finite suffix. -/
theorem star_not_epsZero {c : ℕ} (hc : pattern 2 c) (hsize : 2 ≤ size c) :
    ε_ 0 < valueIndex (asValue (star c) (star_pattern hc)) := by
  let d := star c
  have hd := star_pattern hc
  let i₀ : Fin (size d) := ⟨0,by rw [star_size]; omega⟩
  let i₁ : Fin (size d) := ⟨1,by rw [star_size]; omega⟩
  let i₂ : Fin (size d) := ⟨2,by rw [star_size]; omega⟩
  obtain ⟨⟨f,hf,ht⟩,_⟩ := value_spec hd
  have e : rows 2 (f i₀) (f i₁) := hf.2 2 le_rfl i₀ i₁
    ((star_rel (by decide) le_rfl (by omega : 0<size c+1) (by omega : 1<size c+1)).2
      (Or.inr (Or.inl rfl)))
  have low := RnSharpTargetBound.second_target_ge_epsilon_mul_omega_succ hR
    (hf.1 (show i₀ < i₁ by change (0 : ℕ) < 1; decide)) e
  have htop := (low.trans_lt (hf.1 (show i₁ < i₂ by change (1 : ℕ) < 2; decide))).trans_le (ht.2 ⟨i₂,rfl⟩)
  rw [←RnIndexCalibration.valueIndex_P]
  apply (valueIndex_lt_iff _ _).2
  change RnSerialCalibration.P < canonicalValue 2 d
  rw [RnSerialCalibration.P_eq]
  exact htop

/-- Epsilon membership is decidable on valid original codes, without
a translation to epsilon-atom syntax or an ordinal oracle. -/
def epsilonTest (c : ℕ) : Bool := RnCarlson313.test (omegaPowerCode c,c)

theorem epsilonTest_correct {c : ℕ} (hc : pattern 2 c) :
    epsilonTest c = true ↔ (ω : O)^valueIndex (asValue c hc) = valueIndex (asValue c hc) := by
  have hpow := opow_lt_canonicalAnswer_two (valueIndex_lt_answer (asValue c hc))
  have hd := (omegaPower_correct hc hpow).1
  rw [epsilonTest,RnII3Canonical313.test_canonical hd hc]
  change canonicalValue 2 (omegaPowerCode c) ≤ canonicalValue 2 c ↔ _
  have he := valueIndex_le_iff (asValue (omegaPowerCode c) hd) (asValue c hc)
  constructor
  · intro h
    have le := he.2 h
    rw [omegaPower_index hc hpow] at le
    exact le_antisymm le (right_le_opow _ one_lt_omega0)
  · intro eq
    apply he.1
    rw [omegaPower_index hc hpow,eq]

theorem epsilon_witnesses_cofinal {β : O} (hβ : β < canonicalAnswer 2) :
    ∃ (c : ℕ) (hc : pattern 2 c), β ≤ valueIndex (asValue c hc) ∧ epsilonTest c = true := by
  obtain ⟨c,hc,ec⟩ := lhVal_mem hβ
  have eq : asValue c hc = ⟨lhVal β,lhVal_mem hβ⟩ := Subtype.ext ec
  have idx : valueIndex (asValue c hc) = β := by rw [eq,valueIndex_lhVal hβ]
  exact ⟨star c, star_pattern hc, (by simpa only [idx] using star_index_ge hc),
    (epsilonTest_correct (star_pattern hc)).2 (star_index_epsilon hc)⟩

#print axioms spanning_edge_epsilon
#print axioms star_index_epsilon
#print axioms star_index_ge
#print axioms star_not_epsZero
#print axioms epsilonTest_correct
#print axioms epsilon_witnesses_cofinal
end LogicUnity.CrossRepo.DotCompilerRowTwoEpsilon
