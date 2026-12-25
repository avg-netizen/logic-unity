p='MainCoitCtbUnif.lean';s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a)
    s=s.replace(a,b)
r("    rw [mem_setOf_eq, mem_setOf_eq, this]\n","    rw [mem_setOf_eq, mem_setOf_eq, this]; exact id\n")
r("    refine srt_unique (List.pairwise_ofFn.mpr fun i j h => hb h) fun i => ?_\n","    refine (srt_unique (List.pairwise_ofFn.mpr fun i j h => hb h) fun i => ?_).symm\n")
r("ae_of_sup _ hS fun b0","ae_of_sup (S := fun _ : I => M.D) hS fun b0")
r("    exact this ▸ h2\n","    rw [this] at h2; exact h2\n")
r("""  refine Iff.trans (iff_of_eq (congrArg _ (Set.ext fun s => iff_of_eq (congrArg _ (funext fun i => Subtype.ext ?_))))) (lg_iff' hE H ρ Q hf hb)
  exact congrFun (e i) s
""","""  have k (s : I → Iio c) : (fun i => vat (F i) s) = fun i => ⟨f i (s ∘ b ∘ ρ i), (hf i).val _⟩ := funext fun i => Subtype.ext (congrFun (e i) s)
  simp only [k]
  exact lg_iff' hE H ρ Q hf hb
""")
i=s.index("  -- all tuples together"); k=s.index("end Two\n")
s=s[:i]+"""  -- all tuples together
  let sh : Fin (n+1) → Σ k : ℕ, (Fin k → I) := Fin.snoc (fun i => ⟨m i, a i⟩) ⟨mK, aK⟩
  have sh1 (i : Fin n) : sh i↟ = ⟨m i, a i⟩ := Fin.snoc_castSucc (α := fun _ => Σ k : ℕ, (Fin k → I)) _ _ i
  have sh2 : sh (Fin.last n) = ⟨mK, aK⟩ := Fin.snoc_last (α := fun _ => Σ k : ℕ, (Fin k → I)) _ _
  obtain ⟨N', b', σ, hb', eb⟩ := increasing_common (n := fun i => (sh i).1) fun i => (sh i).2
  have pack {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {y : Fin n → Lev V (typeLT A)} {f : ∀ i, (Fin (m i) → Iio c) → ZFSet.{u}} (hf : ∀ i, IsCode (y i) (f i))
      {z : Lev V (typeLT A)} {fK : (Fin mK → Iio c) → ZFSet.{u}} (hz : IsCode z fK) {F : Fin n → SName c V I} (eF : ∀ i, (F i).1 = fun s => f i (s ∘ a i)) {K : SName c V I} (eK : K.1 = fun s => fK (s ∘ aK)) :
      ∀ i : Fin (n+1), ∃ g : (Fin (sh i).1 → Iio c) → ZFSet.{u}, IsCode ((Fin.snoc y z : Fin (n+1) → Lev V (typeLT A)) i) g ∧ ((Fin.snoc F K : Fin (n+1) → SName c V I) i).1 = fun s => g (s ∘ (sh i).2) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last, Fin.snoc_last]
      generalize sh (Fin.last n) = S at sh2
      subst sh2; exact ⟨fK, hz, eK⟩
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      have := sh1 i
      generalize sh i↟ = S at this
      subst this; exact ⟨f i, hf i, eF i⟩
  have vs {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (F : Fin n → SName c V I) (K : SName c V I) (s : I → Iio c) :
      (Fin.snoc (fun i => vat (F i) s) (vat K s) : Fin (n+1) → Lev V (typeLT A)) = fun i => vat ((Fin.snoc F K : Fin (n+1) → SName c V I) i) s := by
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  let Q2 : LvR.{u} (n+1) := fun V δ x => In' V (Lev V δ) φ x
  let Q3 : LvR.{u} (n+1) := fun V δ x => ∃ z : Lev V δ, FnQ mK V δ ![z, x (Fin.last n)] ∧ Qan N' (ValG σ Q2) V δ (Fin.snoc (Fin.init x) z : Fin (n+1) → Lev V δ)
  have hQ3 : UF (n+1) Q3 := by
    refine UF.ex (Q := fun V δ x (z : Lev V δ) => FnQ mK V δ ![z, x (Fin.last n)] ∧ Qan N' (ValG σ Q2) V δ (Fin.snoc (Fin.init x) z : Fin (n+1) → Lev V δ)) (UF.and ?_ ?_)
    · refine ((uf_fnQ mK).rename ![Fin.last (n+1), (Fin.last n)↟]).congr fun V δ _ x => iff_of_eq (congrArg _ (funext ?_))
      exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    · refine ((UF.qan (uf_valG σ (UF.of φ))).rename (Fin.snoc (fun i => i↟↟) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp [Fin.init]
  have top : Q3 V (typeLT A) fun i => J ((Fin.snoc Y (zk W c') : Fin (n+1) → Lev W (typeLT A')) i) := by
    choose g' h1 h2 using pack hg kz (F := G) (fun i => rfl) eK
    refine ⟨⟨z, hz⟩, ?_, ?_⟩
    · rw [Fin.snoc_last, hk]
      exact (code_iff hE _).mpr ⟨fK, kz⟩
    · have e : (Fin.init fun i => J ((Fin.snoc Y (zk W c') : Fin (n+1) → Lev W (typeLT A')) i)) = fun i => J (Y i) := by
        funext i; simp [Fin.init]
      rw [e]
      refine (lg_names hE H (ρ := σ) Q2 h1 hb' fun i => by rw [← eb i]; exact h2 i).mp ?_
      simp only [vs] at hK
      exact hK
  obtain ⟨z', h3, h4⟩ := (h.uf Ld LE hQ3 _).mpr top
  rw [Fin.snoc_last] at h3
  rw [Fin.init_snoc] at h4
  obtain ⟨fK', kz'⟩ := (code_iff hE' z').mp h3
  let K' : SName c' W I := ⟨fun s => fK' (s ∘ aK), mK, fK', aK, kz'.sfun, rfl⟩
  choose g' h1 h2 using pack hf kz' (F := F) ef (K := K') rfl
  refine ⟨K', ?_⟩
  simp only [vs]
  exact (lg_names hE' H' (ρ := σ) Q2 h1 hb' fun i => by rw [← eb i]; exact h2 i).mpr h4

"""+s[k:]
r("""end Two
end Logic""","""end Two

/-! ### The theory of the iterate -/

section Theory
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {θ : Cardinal.{u}}
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {k : B} (U : NormalMeasure (Iio k)) (hθ : θ.ord = place k)
include hθ

/-- **A countable level goes elementarily into a level over U.** Its iterates of length θ = κ are well-founded, and witnesses can be chosen by functions along θ. -/
theorem elem_into_full (cL : (Lev V (typeLT A)).Countable) (wf : WellFounded (SIter.mem hE H (Stage θ))) (un : Unif hE H (Stage θ)) :
    ∃ (E : Ordinal.{u}) (i : Str.Iso (siterS hE H (Stage θ)) (levZ (ofZ U) E)), Ample E ∧ place k < E ∧ E < (Order.succ θ).ord ∧ EMap V (typeLT A) (ofZ U) E fun x => i.e (SIter.cst hE H (Stage θ) x) := by
  obtain ⟨E, h1, h2, h3, ⟨i⟩⟩ := compare_countable hE H U hθ cL wf
  refine ⟨E, i, h1, h2, h3, fun n φ x => (cst_elem hE H un φ x).symm.trans ?_⟩
  exact tr_equiv (E := SIter.mem hE H (Stage θ)) (P := SIter.big hE H (Stage θ)) (E' := fun a b : Lev (ofZ U) E => a.1 ∈ b.1) (P' := fun a : Lev (ofZ U) E => a.1 ∈ ofZ U) i.e i.mem i.big n φ _

end Theory

/-- **Two levels with names that go elementarily into the same level are the same.** -/
theorem names_same {W W' V : Set ZFSet.{u}} {d d' E : Ordinal.{u}} (hd : Order.IsSuccLimit d) (hd' : Order.IsSuccLimit d') (P : Ptw W d Fin.elim0) (P' : Ptw W' d' Fin.elim0)
    {i : Lev W d → Lev V E} {i' : Lev W' d' → Lev V E} (h : EMap W d V E i) (h' : EMap W' d' V E i') : d = d' ∧ Lev W d = Lev W' d' ∧ ∀ y ∈ Lev W d, y ∈ W ↔ y ∈ W' := by
  obtain ⟨h1, h2, h3, -⟩ := ptw_unique hd hd' P P' fun φ => ((h.sameTh (q' := Fin.elim0) fun i => i.elim0) φ).trans ((h'.sameTh (q' := Fin.elim0) fun i => i.elim0) φ).symm
  exact ⟨h1, h2, h3⟩

section Example
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (U : NormalMeasure (Iio c))

/-- **The level with names and U.** U is a normal measure on all subsets of κ = θ; δ > κ is a limit cardinal with cof δ ≠ cof κ. The countable level (L_d[W], ∈, W) with the theory of (L_δ[U], ∈, U) and with names has an elementary map
into some (L_E[U], ∈, U), κ < E < κ⁺. So (L_E[U], ∈, U) and (L_δ[U], ∈, U) satisfy the same sentences. -/
theorem names_theory {θ : Cardinal.{u}} (hθ : θ.ord = place c) {μ : Cardinal.{u}} (hμ : typeLT A = μ.ord) (lμ : ∀ x < μ, Order.succ x < μ) (co : (typeLT A).cof ≠ (place c).cof) :
    ∃ (W : Set ZFSet.{u}) (κ' d E : Ordinal.{u}) (i : Lev W d → Lev (ofZ U) E), (Lev W d).Countable ∧ κ' < d ∧ Ample d ∧ NormalAt W κ' d ∧ Ptw W d Fin.elim0 ∧ Ample E ∧ place c < E ∧ E < (Order.succ θ).ord ∧
      EMap W d (ofZ U) E i ∧ SameTh (Fin.elim0 : Fin 0 → Lev (ofZ U) E) (Fin.elim0 : Fin 0 → Lev (ofZ U) (typeLT A)) := by
  obtain ⟨θ', r, h, e'⟩ := nm_card U
  obtain rfl : θ' = θ := Cardinal.ord_injective (e'.trans hθ.symm)
  have cμ : place c < μ.ord := by rw [← hμ]; exact typein_lt_type _ c
  have θμ : θ' < μ := Cardinal.ord_lt_ord.mp (e' ▸ cμ)
  have l : LongC (place c) (typeLT A) := by rw [hμ]; exact long_card (h.trans θμ) lμ cμ
  have hE := l.ample
  have H := normalAt_ofZ U (typeLT A)
  have LE := (hE.closed (pos_type c)).limit
  obtain ⟨W, κ', d, J, q, h0, -, -, Ld, cL, N, WL, ⟨kd, hk⟩, hq, P, -⟩ := exists_ptw hE (typein_lt_type _ c) H (Fin.elim0 : Fin 0 → _)
  obtain rfl : q = Fin.elim0 := Subsingleton.elim _ _
  have l' := h0.long Ld LE H.sub kd hk l
  -- the level as a level of a type
  obtain ⟨A', _, _, eA⟩ : ∃ (A' : Type u) (_ : LinearOrder A') (_ : WellFoundedLT A'), typeLT A' = d := ⟨d.ToType, inferInstance, inferInstance, Ordinal.type_toType d⟩
  obtain ⟨c', ec⟩ := place_onto (A := A') (o := κ') (by rw [eA]; exact kd)
  subst eA ec
  have hE' := l'.ample
  have wf : WellFounded (SIter.mem hE' N (Stage θ')) := wf_down hE H hE' N h0 (Subtype.ext hk) _ (siter_wf_of_common hE H _ fun S hS => by
    choose Y h1 _ h2 using hS
    obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (U.countable Y fun n => (mem_ofZ U (Y n)).mp (h2 n))
    exact ⟨x, mem_iInter.mpr fun n => h1 n (mem_iInter.mp hx n)⟩)
  have un : Unif hE' N (Stage θ') := unif_down hE H hE' N h0 (Subtype.ext hk) _ (card_unif hE H (h.trans θμ) hμ co _)
  obtain ⟨E, i, h1, h2, h3, h4⟩ := elem_into_full hE' N U hθ cL wf un
  exact ⟨W, _, _, E, _, cL, kd, hE', N, P, h1, h2, h3, h4, fun φ => ((h4.sameTh (q := Fin.elim0) (q' := Fin.elim0) fun i => i.elim0) φ).symm.trans ((h0.sameTh (q := Fin.elim0) (q' := Fin.elim0) fun i => i.elim0) φ)⟩

end Example
end Logic""")
open(p,'w').write(s)
