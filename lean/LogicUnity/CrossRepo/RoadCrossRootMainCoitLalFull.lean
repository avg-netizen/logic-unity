import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleImg

/-!
# One bounded formula that recognises levels, for each limit δ > ω

`CoitLowFull` has such a formula for ω·δ = δ; its witnesses lie in levels at limits of limits below δ. For δ = κ + ω there is no limit between κ and δ. Here the condition "z contains each definable subset of w"
is said without formulas: there are a set A of assignments for w and a set F of subsets of A that has the basic relations and is closed under "not both" and under changes of one value (`Fu`).
The truth sets of all formulas are such a family (`truth_family`), and it is an element of L_δ[V], because an assignment is a set of pairs (`cert_unif`).

`fu_sound`: then z has all definable subsets of w. `exists_lvA`: **there is one bounded formula Θ(z, Y, B) such that, for each class V, Θ(z, Y, B) implies that z is a level of V, and for each limit δ > ω and
b < δ there are Y, B in L_δ[V] with Θ(L_b[V], Y, B).**
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Lal
open Set Ordinal FirstOrder Cardinal
open Rel Dir Dir.Ale Cert
open PlainMeas.Jh (IsY)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {V : Set ZFSet.{u}} {a b δ : Ordinal.{u}}

/-! ### The truth sets -/

/-- ω as a set of variables. -/
noncomputable def om : ZFSet.{u} := (ω : Ordinal.{u}).toZFSet
theorem nz_om (m : ℕ) : nz.{u} m ∈ om := zmem.mpr (natCast_lt_omega0 m)
theorem om_nz {i : ZFSet.{u}} (h : i ∈ om) : ∃ m, i = nz m := by
  obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  obtain ⟨m, rfl⟩ := lt_omega0.mp ho
  exact ⟨m, rfl⟩

/-- A formula with variables in ω uses finitely many of them. -/
theorem ix_nx : ∀ {f : Fr.{u}}, f.ix om → ∃ N, f.nx N
  | .mem _ _, ⟨h, h'⟩ => by
    obtain ⟨m, e⟩ := om_nz h; obtain ⟨m', e'⟩ := om_nz h'
    exact ⟨max m m' + 1, ⟨m, Nat.lt_succ_of_le (le_max_left _ _), e⟩, ⟨m', Nat.lt_succ_of_le (le_max_right _ _), e'⟩⟩
  | .eq _ _, ⟨h, h'⟩ => by
    obtain ⟨m, e⟩ := om_nz h; obtain ⟨m', e'⟩ := om_nz h'
    exact ⟨max m m' + 1, ⟨m, Nat.lt_succ_of_le (le_max_left _ _), e⟩, ⟨m', Nat.lt_succ_of_le (le_max_right _ _), e'⟩⟩
  | .big _, h => by obtain ⟨m, e⟩ := om_nz h; exact ⟨m+1, m, Nat.lt_succ_self m, e⟩
  | .nand _ _, ⟨h, h'⟩ => by
    obtain ⟨N, k⟩ := ix_nx h; obtain ⟨M, k'⟩ := ix_nx h'
    exact ⟨max N M, k.mono (le_max_left _ _), k'.mono (le_max_right _ _)⟩
  | .ex _ _, ⟨h, h'⟩ => by
    obtain ⟨m, e⟩ := om_nz h; obtain ⟨N, k⟩ := ix_nx h'
    exact ⟨max N (m+1), ⟨m, (Nat.lt_succ_self m).trans_le (le_max_right _ _), e⟩, k.mono (le_max_left _ _)⟩

/-- T is the set of the assignments in A at which f is true. -/
def TS (V : Set ZFSet.{u}) (E A T : ZFSet.{u}) (f : Fr.{u}) : Prop := ∀ r, r ∈ T ↔ r ∈ A ∧ sat V E f (rel r)

variable [LE : Fact (Order.IsSuccLimit δ)]

/-- **The family of all truth sets is in L_δ[V]**, in one level for all E ∈ L_a[V]. -/
theorem truth_family (hω : ω < δ) (ha : a < δ) : ∃ b < δ, a ≤ b ∧ om ∈ Lev V b ∧ ∀ E ∈ Lev V a, ∃ A ∈ Lev V b, ∃ F ∈ Lev V b, Asg om E A ∧ ∀ T, T ∈ F ↔ ∃ f : Fr.{u}, f.ix om ∧ TS V E A T f := by
  let a1 := max a (Order.succ ω)
  have h1 : a1 < δ := max_lt ha (lsucc hω)
  have mI : om ∈ Lev V a1 := (ord_mem _ _).mpr ((Order.lt_succ _).trans_le (le_max_right _ _))
  obtain ⟨b, hb, ab, tb, h⟩ := cert_unif (V := V) h1 mI
  obtain ⟨G, hG, kG⟩ := box (V := V) (δ := δ) hb
  obtain ⟨G2, hG2, kG2⟩ := box (V := V) (δ := δ) (lsucc hb)
  have Gδ : G ∈ Lev V δ := lev_mono (lsucc hb).le hG
  have G2δ : G2 ∈ Lev V δ := lev_mono (lsucc (lsucc hb)).le hG2
  have Iδ : om ∈ Lev V δ := lev_mono h1.le mI
  have tδ (k) : tt k ∈ Lev V δ := lev_mono hb.le (tb k)
  let P (v : Fin 2 → ZFSet.{u}) (T : ZFSet.{u}) : Prop := ∃ D ∈ G, ∃ S ∈ G, Cor V tt (v 0) om (v 1) D S ∧ (∃ c ∈ D, ∀ r ∈ v 1, r ∈ T ↔ ZFSet.pair c r ∈ S) ∧ ∀ r ∈ T, r ∈ v 1
  have bC : Bq V δ 5 fun v => Cor V tt (v 0) om (v 1) (v 3) (v 4) := by
    have u : Uf.{u} 10 fun V v => Cor V ![v 0, v 1, v 2, v 3, v 4] (v 5) (v 6) (v 7) (v 8) (v 9) := by
      refine (uf_cor (t := ![fun v => v 0, fun v => v 1, fun v => v 2, fun v => v 3, fun v => v 4]) (fun i => by fin_cases i <;> exact ⟨_, fun _ => rfl⟩)
        (f₁ := fun v => v 5) (f₂ := fun v => v 6) (f₃ := fun v => v 7) (f₄ := fun v => v 8) (f₅ := fun v => v 9) ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩).congr
        fun V v => iff_of_eq (congrArg (fun s => Cor V s _ _ _ _ _) (funext fun i => ?_))
      fin_cases i <;> rfl
    refine ((u.bq (V := V) (δ := δ)).comp (F := ![fun _ => tt 0, fun _ => tt 1, fun _ => tt 2, fun _ => tt 3, fun _ => tt 4, fun v => v 0, fun _ => om, fun v => v 1, fun v => v 3, fun v => v 4]) fun i => ?_).congr fun v => ?_
    · fin_cases i <;> first | exact BF.cst (tδ 0) | exact BF.cst (tδ 1) | exact BF.cst (tδ 2) | exact BF.cst (tδ 3) | exact BF.cst (tδ 4) | exact BF.cst Iδ | exact BF.vr' ⟨_, fun _ => rfl⟩
    · exact iff_of_eq (congrArg (fun s => Cor V s (v 0) om (v 1) (v 3) (v 4)) (funext fun i => by fin_cases i <;> rfl))
  have bF : BF V δ 2 fun v => ZFSet.sep (P v) G2 := by
    refine BF.sep (Q := P) (.cst G2δ) ?_
    refine bq_ex (Q := fun v D => ∃ S ∈ G, Cor V tt (v 0) om (v 1) D S ∧ (∃ c ∈ D, ∀ r ∈ v 1, r ∈ v 2 ↔ ZFSet.pair c r ∈ S) ∧ ∀ r ∈ v 2, r ∈ v 1) (.cst Gδ) ?_
    refine bq_ex (Q := fun v S => Cor V tt (v 0) om (v 1) (v 3) S ∧ (∃ c ∈ v 3, ∀ r ∈ v 1, r ∈ v 2 ↔ ZFSet.pair c r ∈ S) ∧ ∀ r ∈ v 2, r ∈ v 1) (.cst Gδ) ?_
    refine Bq.and bC ?_
    bq
    exact BF.pair vb vb
  obtain ⟨d, hd, kd⟩ := bF.1 b hb
  refine ⟨max b d, max_lt hb hd, ((le_max_left _ _).trans ab).trans (le_max_left _ _), lev_mono (ab.trans (le_max_left _ _)) mI, fun E hE => ?_⟩
  obtain ⟨A, mA, hA, hf⟩ := h E (lev_mono (le_max_left _ _) hE)
  have mE : E ∈ Lev V b := lev_mono ((le_max_left _ _).trans ab) hE
  refine ⟨A, lev_mono (le_max_left _ _) mA, _, lev_mono (le_max_right _ _) (kd ![E, A] (Fin.forall_fin_two.mpr ⟨mE, mA⟩)), hA, fun T => ZFSet.mem_sep.trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, D, -, S, -, hC, ⟨c, hc, k⟩, sT⟩
    have sT : ∀ r ∈ T, r ∈ A := sT
    have k : ∀ r ∈ A, r ∈ T ↔ ZFSet.pair c r ∈ S := k
    obtain ⟨f, f1, -, f3⟩ := cor_sound hA hC c hc
    exact ⟨f, f1, fun r => ⟨fun hr => ⟨sT r hr, (f3 r (sT r hr)).mp ((k r (sT r hr)).mp hr)⟩, fun ⟨hr, q⟩ => (k r hr).mpr ((f3 r hr).mpr q)⟩⟩
  · rintro ⟨f, f1, k⟩
    obtain ⟨N, hN⟩ := ix_nx f1
    have cf : Ale.code f ∈ Lev V a1 := lev_mono ((Order.le_succ _).trans (le_max_right _ _)) hN.lev
    obtain ⟨D, mD, S, mS, hC, cD⟩ := hf f f1 cf
    obtain ⟨g, -, g2, g3⟩ := cor_sound hA hC _ cD
    rw [codet_tt] at g2
    obtain rfl := code_inj g2
    have L : Ale.Loc V b b 3 fun v => ZFSet.pair (v 0) (v 2) ∈ v 1 := (show Uf.{u} 3 fun _ v => ZFSet.pair (v 0) (v 2) ∈ v 1 by uf).loc
    obtain ⟨T', hT', kT'⟩ := L.cut (k := 2) le_rfl (v := ![Ale.code f, S]) (Fin.forall_fin_two.mpr ⟨lev_mono ab cf, mS⟩) mA
    have kT' (z) : z ∈ T' ↔ z ∈ A ∧ ZFSet.pair (Ale.code f) z ∈ S := kT' z
    have : T = T' := ZFSet.ext fun r => by rw [k, kT']; exact and_congr_right fun hr => (g3 r hr).symm
    refine ⟨(kG2 _).mpr (this ▸ hT'), D, (kG _).mpr mD, S, (kG _).mpr mS, hC, ⟨_, cD, fun r hr => ?_⟩, fun r hr => ((k r).mp hr).1⟩
    exact ((k r).trans (and_iff_right hr)).trans (g3 r hr).symm

omit LE

/-! ### The condition without formulas -/

/-- **z has each subset of w that F gives**, and F contains the basic relations between the values of the assignments in A and is closed under "not both" and "for some value". -/
def Fu (V : Set ZFSet.{u}) (I w A F z : ZFSet.{u}) : Prop := Asg I w A ∧
  (∀ i ∈ I, ∀ j ∈ I, ∃ T ∈ F, ∀ a ∈ A, a ∈ T ↔ ∃ x ∈ w, ∃ y ∈ w, ZFSet.pair i x ∈ a ∧ ZFSet.pair j y ∈ a ∧ x ∈ y) ∧
  (∀ i ∈ I, ∀ j ∈ I, ∃ T ∈ F, ∀ a ∈ A, a ∈ T ↔ ∃ x ∈ w, ZFSet.pair i x ∈ a ∧ ZFSet.pair j x ∈ a) ∧
  (∀ i ∈ I, ∃ T ∈ F, ∀ a ∈ A, a ∈ T ↔ ∃ x ∈ w, ZFSet.pair i x ∈ a ∧ x ∈ V) ∧
  (∀ T ∈ F, ∀ T' ∈ F, ∃ S ∈ F, ∀ a ∈ A, a ∈ S ↔ ¬ (a ∈ T ∧ a ∈ T')) ∧
  (∀ i ∈ I, ∀ T ∈ F, ∃ S ∈ F, ∀ a ∈ A, a ∈ S ↔ ∃ x ∈ w, ∃ a' ∈ A, Upd I w a' a i x ∧ a' ∈ T) ∧
  ∀ i ∈ I, ∀ T ∈ F, ∀ a ∈ A, ∃ y ∈ z, (∀ x ∈ y, x ∈ w) ∧ ∀ x ∈ w, x ∈ y ↔ ∃ a' ∈ A, Upd I w a' a i x ∧ a' ∈ T

theorem uf_fu : Uf.{u} 6 fun V v => Fu V (v 0) (v 1) (v 2) (v 3) (v 4) := by
  unfold Fu
  uf
  · apply uf_asg <;> exact ⟨_, fun _ => rfl⟩
  all_goals apply uf_upd <;> exact ⟨_, fun _ => rfl⟩

section Fu
variable {I w A F z : ZFSet.{u}}

/-- Each formula has its truth set in F. -/
theorem fu_all (h : Fu V I w A F z) : ∀ {f : Fr.{u}}, f.ix I → ∃ T ∈ F, ∀ a ∈ A, a ∈ T ↔ sat V w f (rel a) := by
  obtain ⟨hA, h1, h2, h3, h4, h5, -⟩ := h
  intro f
  induction f with
  | mem i j => exact fun k => h1 i k.1 j k.2
  | eq i j => exact fun k => h2 i k.1 j k.2
  | big i => exact fun k => h3 i k
  | nand f g ih ih' =>
    intro k
    obtain ⟨T, hT, e⟩ := ih k.1
    obtain ⟨T', hT', e'⟩ := ih' k.2
    obtain ⟨S, hS, eS⟩ := h4 T hT T' hT'
    exact ⟨S, hS, fun a ha => (eS a ha).trans (not_congr (and_congr (e a ha) (e' a ha)))⟩
  | ex i f ih =>
    intro k
    obtain ⟨T, hT, e⟩ := ih k.2
    obtain ⟨S, hS, eS⟩ := h5 i k.1 T hT
    refine ⟨S, hS, fun a ha => (eS a ha).trans (Iff.trans ?_ (Ale.sat_ex hA k.1 k.2 ha).symm)⟩
    exact exists_congr fun x => and_congr_right fun _ => exists_congr fun a' => and_congr_right fun ha' => and_congr_right fun _ => e a' ha'

/-- Changing one value. -/
theorem upd_iff (hA : Asg I w A) {i T a x : ZFSet.{u}} {f : Fr.{u}} (hi : i ∈ I) (hf : f.ix I) (e : ∀ a ∈ A, a ∈ T ↔ sat V w f (rel a)) (ha : a ∈ A) (hx : x ∈ w) :
    (∃ a' ∈ A, Upd I w a' a i x ∧ a' ∈ T) ↔ sat V w f (Ale.upr (rel a) i x) := by
  have k {a'} (h : Upd I w a' a i x) : sat V w f (Ale.upr (rel a) i x) ↔ sat V w f (rel a') := sat_congr hf fun j hj y hy => (h j hj y hy).symm
  constructor
  · rintro ⟨a', h1, h2, h3⟩; exact (k h2).mpr ((e a' h1).mp h3)
  · intro h
    obtain ⟨a', h1, h2⟩ := hA.2.2 a ha i hi x hx
    exact ⟨a', h1, h2, (e a' h1).mpr ((k h2).mp h)⟩

/-- **z has all definable subsets of w.** -/
theorem fu_sound (nI : ∀ m, nz.{u} m ∈ I) (h : Fu V I w A F z) {X : Set ZFSet.{u}} (hX : ∀ q, q ∈ w ↔ q ∈ X) {y : ZFSet.{u}} (hy : y ∈ Def V X) : y ∈ z := by
  obtain ⟨n, χ, p, k⟩ := hy
  obtain ⟨f, N, hf, kf⟩ := exists_fr.{u} (n+1) χ
  have fI := hf.ix (I := I) fun m _ => nI m
  obtain ⟨T, hT, e⟩ := fu_all h fI
  have hA := h.1
  obtain ⟨a, ha, ka⟩ := asg_tup hX hA (fun m _ => nI m) p
  obtain ⟨y', hy', h1, h2⟩ := h.2.2.2.2.2.2 _ (nI n) T hT a ha
  have : y = y' := by
    ext x
    have main (hx : x ∈ w) : x ∈ y ↔ x ∈ y' := by
      have hx' := (hX x).mp hx
      rw [k, h2 x hx, upd_iff hA (nI n) fI e ha hx]
      refine Iff.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx', h⟩⟩ ((kf V X w hX (Fin.snoc p ⟨x, hx'⟩)).symm.trans ?_)
      rw [← tr_snoc]
      exact sat_congr fI fun j hj z hz => or_congr Iff.rfl (and_congr_right fun _ => (ka j hj z hz).symm)
    exact ⟨fun hx => (main ((hX x).mpr ((k x).mp hx).1)).mp hx, fun hx => (main (h1 x hx)).mpr hx⟩
  exact this ▸ hy'

/-- **The truth sets of the formulas satisfy the condition**, if z has all definable subsets of w. -/
theorem fu_of (hA : Asg om w A) (k : ∀ T, T ∈ F ↔ ∃ f : Fr.{u}, f.ix om ∧ TS V w A T f) (hz : ∀ y ∈ Def V {x | x ∈ w}, y ∈ z) : Fu V om w A F z := by
  have mk (f : Fr.{u}) (hf : f.ix om) : ∃ T ∈ F, ∀ a ∈ A, a ∈ T ↔ sat V w f (rel a) :=
    ⟨ZFSet.sep (fun r => sat V w f (rel r)) A, (k _).mpr ⟨f, hf, fun r => ZFSet.mem_sep⟩, fun a ha => ZFSet.mem_sep.trans (and_iff_right ha)⟩
  have un {T : ZFSet.{u}} (hT : T ∈ F) : ∃ f : Fr.{u}, f.ix om ∧ ∀ a ∈ A, a ∈ T ↔ sat V w f (rel a) := by
    obtain ⟨f, h1, h2⟩ := (k T).mp hT; exact ⟨f, h1, fun a ha => (h2 a).trans (and_iff_right ha)⟩
  refine ⟨hA, fun i hi j hj => mk (.mem i j) ⟨hi, hj⟩, fun i hi j hj => mk (.eq i j) ⟨hi, hj⟩, fun i hi => mk (.big i) hi, fun T hT T' hT' => ?_, fun i hi T hT => ?_, fun i hi T hT a ha => ?_⟩
  · obtain ⟨f, h1, h2⟩ := un hT; obtain ⟨g, h3, h4⟩ := un hT'
    obtain ⟨S, hS, e⟩ := mk (.nand f g) ⟨h1, h3⟩
    exact ⟨S, hS, fun a ha => (e a ha).trans (not_congr (and_congr (h2 a ha).symm (h4 a ha).symm))⟩
  · obtain ⟨f, h1, h2⟩ := un hT
    obtain ⟨S, hS, e⟩ := mk (.ex i f) ⟨hi, h1⟩
    refine ⟨S, hS, fun a ha => (e a ha).trans ((Ale.sat_ex hA hi h1 ha).trans ?_)⟩
    exact exists_congr fun x => and_congr_right fun _ => exists_congr fun a' => and_congr_right fun ha' => and_congr_right fun _ => (h2 a' ha').symm
  · obtain ⟨f, h1, h2⟩ := un hT
    refine ⟨ZFSet.sep (fun x => sat V w f (Ale.upr (rel a) i x)) w, hz _ (sat_def (i₀ := i) (fun _ => Iff.rfl) hA ha h1 fun x => ZFSet.mem_sep), fun x hx => (ZFSet.mem_sep.mp hx).1, fun x hx => ?_⟩
    exact (ZFSet.mem_sep.trans (and_iff_right hx)).trans (upd_iff hA hi h1 h2 ha hx).symm
end Fu

/-! ### The formula -/

/-- I contains the natural numbers. -/
def Ind (I : ZFSet.{u}) : Prop := (∃ e ∈ I, ∀ x ∈ e, ¬ x ∈ e) ∧ ∀ i ∈ I, ∃ j ∈ I, (∀ x ∈ j, x ∈ i ∨ x = i) ∧ (∀ x ∈ i, x ∈ j) ∧ i ∈ j

theorem nz_succ (m : ℕ) (z : ZFSet.{u}) : z ∈ nz.{u} (m+1) ↔ z ∈ nz.{u} m ∨ z = nz m := by
  have e : ((m+1 : ℕ) : Ordinal.{u}) = Order.succ (m : Ordinal.{u}) := by rw [Nat.cast_succ, Order.succ_eq_add_one]
  simp only [nz, e, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases (Order.lt_succ_iff.mp ha).lt_or_eq with l | rfl
    · exact .inl ⟨a, l, rfl⟩
    · exact .inr rfl
  · rintro (⟨a, ha, rfl⟩ | rfl)
    · exact ⟨a, ha.trans (Order.lt_succ _), rfl⟩
    · exact ⟨_, Order.lt_succ _, rfl⟩
theorem ind_nz {I : ZFSet.{u}} (h : Ind I) (m : ℕ) : nz.{u} m ∈ I := by
  induction m with
  | zero =>
    obtain ⟨e, he, k⟩ := h.1
    have : nz.{u} 0 = e := by rw [nz, Nat.cast_zero, Ordinal.toZFSet_zero]; exact ((ZFSet.eq_empty _).mpr fun x hx => k x hx hx).symm
    exact this ▸ he
  | succ m ih =>
    obtain ⟨j, hj, h1, h2, h3⟩ := h.2 _ ih
    have : nz.{u} (m+1) = j := ZFSet.ext fun z => by rw [nz_succ]; exact ⟨fun k => k.elim (h2 z) fun e => e ▸ h3, h1 z⟩
    exact this ▸ hj
theorem ind_om : Ind om.{u} := by
  refine ⟨⟨nz 0, nz_om 0, fun x hx => ?_⟩, fun i hi => ?_⟩
  · rw [nz, Nat.cast_zero, Ordinal.toZFSet_zero] at hx; exact absurd hx (ZFSet.notMem_empty _)
  · obtain ⟨m, rfl⟩ := om_nz hi
    exact ⟨nz (m+1), nz_om _, fun x hx => (nz_succ m x).mp hx, fun x hx => (nz_succ m x).mpr (.inl hx), (nz_succ m _).mpr (.inr rfl)⟩

/-- z ∈ Y ∈ B, and Y is a set of levels, by witnesses in B. -/
def Lv (V : Set ZFSet.{u}) (z Y B : ZFSet.{u}) : Prop := Y ∈ B ∧ z ∈ Y ∧ Gs V B Y ∧ ∃ I ∈ B, Ind I ∧ ∀ q ∈ Y, ∀ w ∈ Y, w ∈ q → ∃ A ∈ B, ∃ F ∈ B, Fu V I w A F q

theorem uf_lv : Uf.{u} 3 fun V v => Lv V (v 0) (v 1) (v 2) := by
  unfold Lv Ind
  uf
  · apply uf_gs <;> exact ⟨_, fun _ => rfl⟩
  · exact uf_fu.sub (F := ![fun v => v 3, fun v => v 5, fun v => v 6, fun v => v 7, fun v => v 4, fun v => v 4]) (fun i => by fin_cases i <;> exact ⟨_, fun _ => rfl⟩)

/-- **The elements of Y are levels.** -/
theorem lv_sound {z Y B : ZFSet.{u}} (h : Lv V z Y B) : ∀ q ∈ Y, ∃ β, q = bx V β := by
  obtain ⟨-, -, g, I, -, hI, k⟩ := h
  refine levels_of (fun q hq y hy => ?_) fun q hq b hb hb' y hy => ?_
  · obtain ⟨w, h1, h2, h3⟩ := g q hq y hy
    exact ⟨w, h1, h2, fun X hX => crt_sound hX h3⟩
  · obtain ⟨A, -, F, -, f⟩ := k q hq _ hb hb'
    exact fu_sound (ind_nz hI) f (fun _ => mem_bx) hy

/-- **The witnesses are in L_δ[V]**, for each limit δ > ω. -/
theorem lv_exists (hδ : Order.IsSuccLimit δ) (hω : ω < δ) (hb : b < δ) : ∃ Y ∈ Lev V δ, ∃ B ∈ Lev V δ, (∀ q, q ∈ Y ↔ ∃ β ≤ b, q = bx V β) ∧ Lv V (bx V b) Y B := by
  haveI : Fact (Order.IsSuccLimit δ) := ⟨hδ⟩
  have sb := lsucc hb
  obtain ⟨Y, hY, kY⟩ := exists_Y V _ δ hδ sb
  have kY (q) : q ∈ Y ↔ ∃ β ≤ b, q = bx V β := (isY_iff.mp kY q).trans (exists_congr fun β => and_congr_left' Order.lt_succ_iff)
  obtain ⟨d, hd, -, mI, h1⟩ := truth_family (V := V) hω (lsucc sb)
  obtain ⟨e, he, h2⟩ := crt_unif (V := V) hω (lsucc sb)
  obtain ⟨c, hc, mY⟩ := lev_lt hδ hY
  let D := max (max d e) c
  have hD : D < δ := max_lt (max_lt hd he) hc
  have inB {x} (h : x ∈ Lev V d) : x ∈ bx V D := mem_bx.mpr (lev_mono ((le_max_left _ _).trans (le_max_left _ _)) h)
  have mb {β} (h : β ≤ b) : bx V β ∈ Lev V (Order.succ (Order.succ b)) := lev_mono ((Order.succ_le_succ h).trans (Order.le_succ _)) (bx_mem V β)
  refine ⟨Y, hY, bx V D, lev_mono (lsucc hD).le (bx_mem V D), kY, mem_bx.mpr (lev_mono (le_max_right _ _) mY), (kY _).mpr ⟨b, le_rfl, rfl⟩, fun q hq y hy => ?_, om, inB mI, ind_om, fun q hq w hw wq => ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := (kY q).mp hq
    obtain ⟨γ, hγ, k⟩ := mem_lev.mp (mem_bx.mp hy)
    exact ⟨bx V γ, (kY _).mpr ⟨γ, hγ.le.trans hβ, rfl⟩, mem_bx.mpr (lev_mono (Order.succ_le_of_lt hγ) (bx_mem V γ)),
      h2 _ (mb (hγ.le.trans hβ)) _ (fun _ => mem_bx) y k _ fun x hx => mem_bx.mpr (lev_mono ((le_max_right _ _).trans (le_max_left _ _)) hx)⟩
  · obtain ⟨β, hβ, rfl⟩ := (kY q).mp hq
    obtain ⟨γ, hγ, rfl⟩ := (kY w).mp hw
    obtain ⟨A, mA, F, mF, hA, k⟩ := h1 _ (mb hγ)
    refine ⟨A, inB mA, F, inB mF, fu_of hA k fun y hy => ?_⟩
    rw [show {x | x ∈ bx V γ} = Lev V γ from Set.ext fun _ => mem_bx, ← lev_succ] at hy
    exact mem_bx.mpr (lev_mono (Order.succ_le_of_lt (bx_lt (mem_bx.mp wq))) hy)

/-- **One bounded formula recognises levels, for all limits δ > ω.** Variables: z, Y, B. -/
theorem exists_lvA : ∃ Θ : Fm 3, (∀ (V : Set ZFSet.{u}) (z Y B : ZFSet.{u}), Θ.Sat (ZV V) ![z, Y, B] ↔ Lv V z Y B) ∧
    (∀ (V : Set ZFSet.{u}) (z Y B : ZFSet.{u}), Lv V z Y B → ∃ β, ∀ x, x ∈ z ↔ x ∈ Lev V β) ∧
    ∀ (V : Set ZFSet.{u}) (δ : Ordinal.{u}), Order.IsSuccLimit δ → ω < δ → ∀ b < δ, ∃ z ∈ Lev V δ, ∃ Y ∈ Lev V δ, ∃ B ∈ Lev V δ, (∀ x, x ∈ z ↔ x ∈ Lev V b) ∧ Lv V z Y B := by
  obtain ⟨Θ, h⟩ := uf_lv.{u}
  refine ⟨Θ, fun V z Y B => (h V ![z, Y, B]).symm, fun V z Y B k => ?_, fun V δ hδ hω b hb => ?_⟩
  · obtain ⟨β, rfl⟩ := lv_sound k z k.2.1; exact ⟨β, fun _ => mem_bx⟩
  · obtain ⟨Y, hY, B, hB, -, k⟩ := lv_exists (V := V) hδ hω hb
    exact ⟨bx V b, lev_mono (hδ.succ_lt hb).le (bx_mem V b), Y, hY, B, hB, fun _ => mem_bx, k⟩

end LogicUnity.CrossRepo.MainCoitPart.Lal
