import LogicUnity.Lanes.AstraC4.SingletonTwoPadCertificate

/-! Exclude the full nonsingular upper-profile branch of the
matching/unequal/unequal/matching ordered singleton layout. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

theorem no_strict_of_singletons_all_zero_upper_trits (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (last : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (one : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (two : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2))
    (zero : ∀ c : Fin 3, leading I (tritSym c) (e 2) (e 2)=0) :
    ∀ r, ¬I.StrictlyOrients r := by
  intro r strict
  obtain ⟨_,f,t⟩ := strict_singleton_pair_positive_profile I e ht hw h00 first last one two strict
  have lower := (ordered_unequal_diagonal_trits ht hw 1 one).2 f.ne' t.ne'
  exact no_strict_of_singleton_two_pad_model I hw h00
    (singleton_two_pad_model I e ht first last lower zero) r strict

theorem no_strict_of_singleton_positive_upper_binaries (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (last : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (one : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (two : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2))
    (f : 0<leading I .f (e 2) (e 2)) (t : 0<leading I .t (e 2) (e 2)) :
    ∀ r, ¬I.StrictlyOrients r :=
  no_strict_of_singletons_all_zero_upper_trits I e ht hw h00 first last one two
    ((ordered_unequal_diagonal_trits ht hw 2 two).2 f.ne' t.ne')

/-- The remaining ordered NPPN branch has a direct link, both lower
binary diagonals positive, exactly one upper binary diagonal zero,
and some nonzero upper trit diagonal. -/
theorem strict_singleton_singular_upper_profile (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (last : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (one : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (two : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2))
    {r : Rule} (strict : I.StrictlyOrients r) :
    0 < leading I .d1 (e 1) (e 2) ∧
    0 < leading I .f (e 1) (e 1) ∧ 0 < leading I .t (e 1) (e 1) ∧
    ((leading I .f (e 2) (e 2)=0 ∧ 0<leading I .t (e 2) (e 2)) ∨
      (0<leading I .f (e 2) (e 2) ∧ leading I .t (e 2) (e 2)=0)) ∧
    ∃ c : Fin 3, 0<leading I (tritSym c) (e 2) (e 2) := by
  obtain ⟨link,f,t⟩ := strict_singleton_pair_positive_profile I e ht hw h00 first last one two strict
  refine ⟨link,f,t,?_,?_⟩
  · have nf := I.nonneg .f (e 2).castSucc (e 2).castSucc
    have nt := I.nonneg .t (e 2).castSucc (e 2).castSucc
    rcases lt_or_eq_of_le nf with fp|fe
    · rcases lt_or_eq_of_le nt with tp|te
      · exact (no_strict_of_singleton_positive_upper_binaries
          I e ht hw h00 first last one two fp tp r strict).elim
      · exact Or.inr ⟨fp,te.symm⟩
    · have tp : 0<leading I .t (e 2) (e 2) := lt_of_le_of_ne nt (fe.trans_ne two.symm)
      exact Or.inl ⟨fe.symm,tp⟩
  · by_contra! no
    have all (c : Fin 3) : leading I (tritSym c) (e 2) (e 2)=0 :=
      le_antisymm (no c) (I.nonneg (tritSym c) (e 2).castSucc (e 2).castSucc)
    exact no_strict_of_singletons_all_zero_upper_trits I e ht hw h00 first last one two all r strict

private theorem upper_profile_diag_product (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) {a b : Sym} (ha : IsDigit a) (hb : IsDigit b) :
    (leading I a*leading I b) (e 2) (e 2)=leading I a (e 2) (e 2)*leading I b (e 2) (e 2) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (e 2)]
  · intro j _ ne
    obtain ⟨j,rfl⟩ := e.surjective j
    rcases lt_trichotomy j 2 with lt|rfl|gt
    · rw [ht a ha _ _ lt,zero_mul]
    · exact (ne rfl).elim
    · rw [ht b hb _ _ gt,mul_zero]
  · simp

private theorem upper_profile_diag_rule (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients)
    {r : Rule} (dr : DigitRule r) {a b c d : Sym}
    (ha : IsDigit a) (hb : IsDigit b) (hc : IsDigit c) (hd : IsDigit d)
    (le : r.lhs=[a,b]) (ri : r.rhs=[c,d]) :
    leading I a (e 2) (e 2)*leading I b (e 2) (e 2)=
      leading I c (e 2) (e 2)*leading I d (e 2) (e 2) := by
  have diag := digit_eq_diagonal I hw dr (e 2).castSucc
  rw [le,ri] at diag
  have side (u v : Sym) :
      (leading I u*leading I v) (e 2) (e 2)=I.eval [u,v] (e 2).castSucc (e 2).castSucc := by
    have H := congrFun (congrFun (leading_eval I [u,v]) (e 2)) (e 2)
    simpa [Matrix.submatrix_apply] using H.symm
  rw [←upper_profile_diag_product I e ht ha hb,←upper_profile_diag_product I e ht hc hd,side,side]
  exact diag

/-- If strictness survives, the positive upper trit is exactly the
one opposite its nonzero binary endpoint. These are the two residual
pad alphabets, not a disproof of the remaining singular branches. -/
theorem strict_singleton_upper_profile_two_alternatives (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (last : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (one : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (two : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2))
    {r : Rule} (strict : I.StrictlyOrients r) :
    let D (c : Sym) := leading I c (e 2) (e 2)
    D .d1=0 ∧
      ((D .f=0 ∧ 0<D .t ∧ D .d0=0 ∧ 0<D .d2) ∨
       (0<D .f ∧ D .t=0 ∧ 0<D .d0 ∧ D .d2=0)) := by
  dsimp only
  obtain ⟨_,_,_,either,⟨i,ip⟩⟩ := strict_singleton_singular_upper_profile
    I e ht hw h00 first last one two strict
  have D1 : leading I .d1 (e 2) (e 2)=0 := (ordered_unequal_diagonal_trits ht hw 2 two).1
  refine ⟨D1,?_⟩
  rcases either with ⟨fz,tp⟩|⟨fp,tz⟩
  · have rel := upper_profile_diag_rule I e ht hw (r:=.t0) (a:=.t) (b:=.d0) (c:=.d1) (d:=.t)
      trivial trivial trivial trivial trivial rfl rfl
    rw [D1,zero_mul] at rel
    have D0 := (mul_eq_zero.mp rel).resolve_left tp.ne'
    have D2 : 0<leading I .d2 (e 2) (e 2) := by
      fin_cases i
      · change 0<leading I .d0 (e 2) (e 2) at ip
        rw [D0] at ip; exact (lt_irrefl _ ip).elim
      · change 0<leading I .d1 (e 2) (e 2) at ip
        rw [D1] at ip; exact (lt_irrefl _ ip).elim
      · exact ip
    exact Or.inl ⟨fz,tp,D0,D2⟩
  · have rel := upper_profile_diag_rule I e ht hw (r:=.f2) (a:=.f) (b:=.d2) (c:=.d1) (d:=.f)
      trivial trivial trivial trivial trivial rfl rfl
    rw [D1,zero_mul] at rel
    have D2 := (mul_eq_zero.mp rel).resolve_left fp.ne'
    have D0 : 0<leading I .d0 (e 2) (e 2) := by
      fin_cases i
      · exact ip
      · change 0<leading I .d1 (e 2) (e 2) at ip
        rw [D1] at ip; exact (lt_irrefl _ ip).elim
      · change 0<leading I .d2 (e 2) (e 2) at ip
        rw [D2] at ip; exact (lt_irrefl _ ip).elim
    exact Or.inr ⟨fp,tz,D0,D2⟩

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_singleton_positive_upper_binaries
#print axioms LogicUnity.Lanes.AstraC4.strict_singleton_singular_upper_profile

#print axioms LogicUnity.Lanes.AstraC4.strict_singleton_upper_profile_two_alternatives
