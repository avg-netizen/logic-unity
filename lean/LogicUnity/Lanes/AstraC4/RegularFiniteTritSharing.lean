import LogicUnity.Lanes.AstraC4.RegularFinitePairTranslation

/-! For a regular finite actual pair, the two adjacent ternary
increments agree and either annihilates a word containing any
binary difference, on either side. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module DifferenceSpace

noncomputable section
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

private theorem minor_from_mulVecLin {P Q : Mat₂} (e : P.mulVecLin=Q.mulVecLin) : P=Q :=
  Matrix.mulVec_injective (funext fun x=>LinearMap.congr_fun e x)

private theorem mulVecLin_product (P Q : Mat₂) :
    (P*Q).mulVecLin=P.mulVecLin*Q.mulVecLin := Matrix.mulVecLin_mul _ _

private theorem mulVecLin_minus (P Q : Mat₂) :
    (P-Q).mulVecLin=P.mulVecLin-Q.mulVecLin :=
  LinearMap.ext fun x=>Matrix.sub_mulVec P Q x

theorem nonpersistent_regular_actual_pair_increments (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (p : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range p)
    (hf : (localDigit I o .f).det≠0)
    (neq : (componentMinor I p .t).mulVecLin≠(componentMinor I p .f).mulVecLin)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    let Q := componentMinor I p
    let F := (Q .f).mulVecLin
    let E := (Q .t).mulVecLin-F
    let G := (Q .d1).mulVecLin-(Q .d0).mulVecLin
    (Q .d2).mulVecLin-(Q .d1).mulVecLin=G ∧ G*E=0 ∧ E*G=0 ∧ G*F=F*G+F*G := by
  let Q := componentMinor I p
  let E := Q .t-Q .f
  have rel := componentMinor_linearRadix I o p hc hw
  have trans {a b c d : Sym}
      (e : (Q a).mulVecLin*(Q b).mulVecLin=(Q c).mulVecLin*(Q d).mulVecLin) :
      Q a*Q b=Q c*Q d :=
    minor_from_mulVecLin (by simpa only [mulVecLin_product] using e)
  have R : RadixRelations (Q .f) (Q .t) (Q .d0) (Q .d1) (Q .d2) :=
    ⟨trans rel.f0,trans rel.f1,trans rel.f2,trans rel.t0,trans rel.t1,trans rel.t2⟩
  have det {a : Sym} (h : (localDigit I o a).det≠0) : (Q a).det≠0 :=
    fun z=>h ((twoState_local_det_minor I o p hc a).trans z)
  have hb := nonmatching_finite_actual_pair_middle_invertible I hw h00 hs o p hc neq finite
  have sq : E*E=0 := by
    apply minor_from_mulVecLin
    simpa only [E,mulVecLin_product,mulVecLin_minus,Matrix.mulVecLin_zero] using
      nonpersistent_pair_binary_difference_square_zero I o p hc finite
  have sep : E*Q .f*E=0 := by
    apply minor_from_mulVecLin
    have H := two_state_minor_word_zero_of_nonpersistent I o p hc finite [true,false,true] (by decide)
    simpa only [E,mulVecLin_product,mulVecLin_minus,Matrix.mulVecLin_zero,DifferenceSpace.word_cons,
      DifferenceSpace.word_nil,if_true,Bool.false_eq_true,if_false,mul_one,mul_assoc] using H
  obtain ⟨N,_,_,be,ce,nf,_,eg,ge⟩ := regular_radix_nilpotent_translation R (det hf) (det hb) sq sep
  have gf : (Q .d1-Q .d0)*Q .f=Q .f*(Q .d1-Q .d0)+Q .f*(Q .d1-Q .d0) := by
    rw [be,mul_assoc,nf,mul_add,←mul_assoc,←mul_assoc,R.f0]
  have I1 := congrArg Matrix.mulVecLin (ce.trans be.symm)
  have I2 := congrArg Matrix.mulVecLin ge
  have I3 := congrArg Matrix.mulVecLin eg
  have I4 := congrArg Matrix.mulVecLin gf
  simpa only [mulVecLin_minus,mulVecLin_product,Matrix.mulVecLin_zero,Matrix.mulVecLin_add] using
    And.intro I1 (And.intro I2 (And.intro I3 I4))

theorem linear_increment_annihilates_binary_word {V : Type*} [AddCommGroup V] [Module ℝ V]
    {F E G : Module.End ℝ V} (ge : G*E=0) (eg : E*G=0) (gf : G*F=F*G+F*G)
    (w : List Bool) (h : 1≤w.count true) : G*word F E w=0 ∧ word F E w*G=0 := by
  constructor
  · induction w with
    | nil=>simp at h
    | cons b w ih=>
      cases b
      · have e := ih (by simpa using h)
        simp only [word_cons,Bool.false_eq_true,if_false,←mul_assoc]
        rw [gf,add_mul,mul_assoc,e,mul_zero,add_zero]
      · simp only [word_cons,if_true,←mul_assoc,ge,zero_mul]
  · induction w using List.reverseRecOn with
    | nil=>simp at h
    | append_singleton w b ih=>
      cases b
      · have e := ih (by simpa [List.count_append] using h)
        simp only [word_append,word_cons,Bool.false_eq_true,if_false,word_nil,mul_one,mul_assoc]
        have double : (2:ℝ) • (word F E w*(F*G))=0 := by
          rw [two_smul,←mul_add,←gf,←mul_assoc,e,zero_mul]
        exact (smul_eq_zero.mp double).resolve_left (by norm_num)
      · simp only [word_append,word_cons,if_true,word_nil,mul_one,mul_assoc,eg,mul_zero]

theorem nonpersistent_regular_actual_pair_trit_words (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (p : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range p)
    (hf : (localDigit I o .f).det≠0)
    (neq : (componentMinor I p .t).mulVecLin≠(componentMinor I p .f).mulVecLin)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    let Q := fun a => (componentMinor I p a).mulVecLin
    let F := Q .f
    let E := Q .t-F
    ∀ w, 1≤w.count true → ∀ a b : Fin 3,
      Q (tritSym a)*word F E w=Q (tritSym b)*word F E w ∧
      word F E w*Q (tritSym a)=word F E w*Q (tritSym b) := by
  intro Q F E w hwc
  obtain ⟨inc,ge,eg,gf⟩ := nonpersistent_regular_actual_pair_increments I hw h00 hs o p hc hf neq finite
  have eq10 := linear_increment_annihilates_binary_word ge eg gf w hwc
  have eq21 : (Q .d2-Q .d1)*word F E w=0 ∧ word F E w*(Q .d2-Q .d1)=0 := by
    change Q .d2-Q .d1=Q .d1-Q .d0 at inc
    rw [inc]
    exact eq10
  simp only [sub_mul,mul_sub,sub_eq_zero] at eq10 eq21
  intro a b
  have rows (c : Fin 3) : Q (tritSym c)*word F E w=Q .d0*word F E w ∧
      word F E w*Q (tritSym c)=word F E w*Q .d0 := by
    fin_cases c
    · exact ⟨rfl,rfl⟩
    · exact eq10
    · exact ⟨eq21.1.trans eq10.1,eq21.2.trans eq10.2⟩
  exact ⟨(rows a).1.trans (rows b).1.symm,(rows a).2.trans (rows b).2.symm⟩

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.nonpersistent_regular_actual_pair_trit_words
