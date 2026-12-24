import EnxPat

/-!
# The level of the closed sets with the next exponent

`enx`: worlds are all ordinals α > 0, patterns `GoodN`, copies `CopyN`, embeddings `EmbN`.
* `enx_passes`: **the five parts of the test, for all α > 0.** `enx_few`: finitely many kinds for each size.
* `enx_names`: **the points of least copies are exactly the points below ω^(ω·ω).**
-/

namespace LogicUnity.CrossRepo.MainBenchEnx
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainBenchCfx (Fst)
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos put ltG ltG_primrec put_primrec)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)

set_option autoImplicit false

universe u v

variable {α β : Ordinal.{u}}

/-! ### Programs -/

theorem lnp_primrec : Primrec lnp :=
  Primrec.list_foldr (h := fun (_ : List (ℕ × ℕ)) (p : (ℕ × ℕ) × List (ℕ × ℕ)) => put nlp p.1 p.2) Primrec.id (Primrec.const [])
    ((put_primrec nlp_primrec).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem leP_primrec : Primrec₂ leP :=
  Primrec.not.comp ((ltG_primrec nlp_primrec).comp (lnp_primrec.comp Primrec.snd) (lnp_primrec.comp Primrec.fst))

section
variable {A : Type*} [Primcodable A]

theorem rk_primrec {D : A → Dn} {s : A → ℕ} (hD : Primrec D) (hs : Primrec s) : Primrec fun a => rk (D a) (s a) :=
  (Primrec.list_getD 0).comp (rankOf_primrec.comp (Primrec.fst.comp hD)) hs

theorem top_primrec {D : A → Dn} (hD : Primrec D) : Primrec fun a => (D a).1.1 - 1 :=
  Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.fst.comp hD)) (Primrec.const 1)

theorem in_primrec {D : A → Dn} {s : A → ℕ} (hD : Primrec D) (hs : Primrec s) : PrimrecPred fun a => s a ∈ (D a).2 :=
  MainMeasBoth.pr_mem hs (Primrec.snd.comp hD)
end

theorem goodN_primrec : PrimrecPred GoodN := by
  have D1 : Primrec fun x : Dn × ℕ => x.1 := Primrec.fst
  have D2 : Primrec fun x : (Dn × ℕ) × ℕ => x.1.1 := D1.comp Primrec.fst
  have D3 : Primrec fun x : ((Dn × ℕ) × ℕ) × ℕ => x.1.1.1 := D2.comp Primrec.fst
  have S2 : Primrec fun x : (Dn × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  refine (good_primrec.comp Primrec.fst).and ((pr_lt (Primrec.const 0) (Primrec.fst.comp Primrec.fst)).and (PrimrecPred.and ?_ ?_))
  · refine pr_all_lt (P := fun (D : Dn) s => ∃ r < D.1.1 - 1, r ≤ s ∧ rk D r = rk D s ∧ ∀ q < r, rk D q < rk D r) (top_primrec Primrec.id) ?_
    refine pr_ex_lt (P := fun (y : Dn × ℕ) r => r ≤ y.2 ∧ rk y.1 r = rk y.1 y.2 ∧ ∀ q < r, rk y.1 q < rk y.1 r) (top_primrec D1) ?_
    refine (pr_le Primrec.snd S2).and ((Primrec.eq.comp (rk_primrec D2 Primrec.snd) (rk_primrec D2 S2)).and ?_)
    exact pr_all_lt (P := fun (z : (Dn × ℕ) × ℕ) q => rk z.1.1 q < rk z.1.1 z.2) Primrec.snd (pr_lt (rk_primrec D3 Primrec.snd) (rk_primrec D3 (Primrec.snd.comp Primrec.fst)))
  · refine pr_all_lt (P := fun (D : Dn) s => ∀ t < D.1.1 - 1, rk D s = rk D t → s ∈ D.2 → t ∈ D.2) (top_primrec Primrec.id) ?_
    refine pr_all_lt (P := fun (y : Dn × ℕ) t => rk y.1 y.2 = rk y.1 t → y.2 ∈ y.1.2 → t ∈ y.1.2) (top_primrec D1) ?_
    exact pr_imp (Primrec.eq.comp (rk_primrec D2 S2) (rk_primrec D2 Primrec.snd)) (pr_imp (in_primrec D2 S2) (in_primrec D2 Primrec.snd))

theorem mkd_primrec {A : Type*} [Primcodable A] {D : A → Dn} {k : A → ℕ} (hD : Primrec D) (hk : Primrec k) : PrimrecPred fun a => Mkd (D a) (k a) :=
  pr_ex_lt (P := fun a s => rk (D a) s = k a ∧ s ∈ (D a).2) (top_primrec hD)
    ((Primrec.eq.comp (rk_primrec (hD.comp Primrec.fst) Primrec.snd) (hk.comp Primrec.fst)).and (in_primrec (hD.comp Primrec.fst) Primrec.snd))

theorem nv_primrec : Primrec₂ nv := by
  classical
  have f : Primrec fun D : Dn => if Mkd D 0 then ((0, 0) : ℕ × ℕ) else (1, 0) := Primrec.ite (mkd_primrec Primrec.id (Primrec.const 0)) (Primrec.const _) (Primrec.const _)
  have g : Primrec₂ fun (D : Dn) (p : ℕ × ℕ × ℕ) => if Mkd D (p.1+1) then (p.2.1, p.2.2 + 1) else (p.2.1 + 1, 0) := by
    have a : Primrec fun x : Dn × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have b : Primrec fun x : Dn × ℕ × ℕ × ℕ => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.ite (mkd_primrec Primrec.fst (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))) (Primrec.pair a (Primrec.succ.comp b)) (Primrec.pair (Primrec.succ.comp a) (Primrec.const 0))
  refine (Primrec.nat_rec f g).of_eq fun D k => ?_
  induction k with
  | zero => simp only [nv]; congr
  | succ k ih => simp only [nv, ih]

theorem expN_primrec : Primrec expN :=
  Primrec.list_map (rankOf_primrec.comp Primrec.fst) (nv_primrec.comp Primrec.fst Primrec.snd).to₂

open Classical in
/-- The codes of the patterns. -/
@[implicit_reducible] noncomputable def goodCodeN : Primcodable {D : Dn // GoodN D} := Primcodable.subtype goodN_primrec

open Classical in
theorem gvalN_primrec : letI := goodCodeN; Primrec (Subtype.val : {D : Dn // GoodN D} → Dn) := Primrec.subtype_val (hp := goodN_primrec)

/-! ### The level -/

/-- **The calculus of the closed sets with the next exponent.** -/
noncomputable def enx : Level.{u+1, u+1} where
  Pat := {D : Dn // GoodN D}
  code := goodCodeN
  size D := D.1.1.1
  size_comp := letI := goodCodeN; (Primrec.fst.comp (Primrec.fst.comp gvalN_primrec)).to_comp
  World := {α : Ordinal.{u} // 0 < α}
  Pt α := Iio α.1
  Copy D _ x := CopyN D.1 x
  Emb _ _ g := EmbN g

theorem enx_least (D : enx.{u}.Pat) (α : enx.{u}.World) (o : enx.Occurs D α) : ∃ c, enx.LeastCopy D α c ∧ ∀ i, (c i).1 = pn D.1 i.val := by
  obtain ⟨x, h⟩ := o
  obtain ⟨b, h1, -⟩ := copyN_least D.2 h
  refine ⟨fun i => ⟨pn D.1 i.val, b i⟩, ⟨h1, fun d hd i => ?_⟩, fun _ => rfl⟩
  obtain ⟨_, _, h3⟩ := copyN_least D.2 hd
  exact h3 i

theorem least_valN {D : enx.{u}.Pat} {α : enx.{u}.World} {c : Fin (enx.size D) → Iio α.1} (h : enx.LeastCopy D α c) (i) : (c i : Ordinal.{u}) = pn D.1 i.val := by
  obtain ⟨d, hd, e⟩ := enx_least D α ⟨c, h.1⟩
  rw [← e]; exact congrArg Subtype.val (le_antisymm (h.2 d hd.1 i) (hd.2 c h.1 i))

theorem enx_uniform : enx.{u}.Uniform := by
  letI := goodCodeN
  refine ⟨fun p => leP ((expN p.1.1.1).take p.1.2) ((expN p.2.1.1).take p.2.2), ?_, fun w D D' o o' => ?_⟩
  · have v {f : (enx.{u}.Pat × ℕ) × (enx.{u}.Pat × ℕ) → enx.{u}.Pat × ℕ} (hf : Primrec f) : Primrec fun p => (expN (f p).1.1).take (f p).2 :=
      Primrec.list_take.comp (Primrec.snd.comp hf) (expN_primrec.comp (gvalN_primrec.comp (Primrec.fst.comp hf)))
    exact (leP_primrec.comp (v Primrec.fst) (v Primrec.snd)).to_comp
  · obtain ⟨c, hc, ec⟩ := enx_least D w o
    obtain ⟨d, hd, ed⟩ := enx_least D' w o'
    refine ⟨c, d, hc, hd, fun i j => ?_⟩
    change _ ↔ (c i).1 ≤ (d j).1
    rw [ec, ed]
    exact leP_iff right_ov _ _

/-- Every pattern occurs in every world α ≥ ω^(ω·ω). -/
theorem enx_large (α : enx.{u}.World) (D : enx.{u}.Pat) (h : Wn ≤ α.1) : enx.Occurs D α :=
  (occursN_iff D.2).mpr fun i _ => (pn_low _ i).trans_le h

/-- In every world it is decidable which patterns occur. -/
theorem enx_occ (α : enx.{u}.World) : enx.{u}.Occ α := by
  classical
  letI := goodCodeN
  by_cases h : Wn ≤ α.1
  · exact computablePred_of (Computable.const true) fun D => iff_of_true rfl (enx_large α D h)
  · obtain ⟨A, hA⟩ := exists_sm α.1 (not_le.mp h)
    have R : PrimrecPred fun D : Dn => ∀ i < D.1.1, leP ((expN D).take i ++ [(0, 0)]) A = true :=
      pr_all_lt (P := fun (D : Dn) i => leP ((expN D).take i ++ [(0, 0)]) A = true) (Primrec.fst.comp Primrec.fst) (Primrec.eq.comp (leP_primrec.comp (Primrec.list_append.comp
        (Primrec.list_take.comp Primrec.snd (expN_primrec.comp Primrec.fst)) (Primrec.const [(0, 0)])) (Primrec.const A)) (Primrec.const true))
    obtain ⟨_, k⟩ := R
    refine computablePred_of (k.comp gvalN_primrec).to_comp fun D => decide_eq_true_iff.trans (Iff.trans ?_ (occursN_iff D.2).symm)
    refine forall₂_congr fun i _ => ?_
    rw [leP_iff right_ov.{u}, smp_app, hA]
    simp [sm, pn, ov, ← Order.succ_eq_add_one]

/-- **The level passes the five parts of the test, for all α > 0.** -/
theorem enx_passes : enx.{u}.Passes :=
  Level.passes_of enx_occ enx_uniform fun _ _ g =>
    ⟨fun H => (embN_iff g).mpr fun D G c hc => H ⟨D, G⟩ c hc, fun H D _ hc => embN_copy H D.2 hc⟩

/-- **Finitely many kinds for each size.** -/
theorem enx_few : enx.{u}.Few := by
  intro n
  refine ((mrp_few.{u} n).image2 (fun C (M : Set (Fin n)) => fun w : {α : Ordinal.{u} // 0 < α} => {c : Fin n → Iio w.1 | c ∈ C w.1 ∧ ClN (Set.range c) ∧
    ∀ s (h : s + 1 < n), (⟨s, by omega⟩ : Fin n) ∈ M ↔ ∃ y, Fst (c ⟨s, by omega⟩) y (c ⟨s+1, h⟩)}) (Set.finite_univ (α := Set (Fin n)))).subset ?_
  rintro C ⟨p, e, rfl⟩
  subst e
  exact ⟨_, ⟨⟨p.1.1, p.2.1⟩, rfl, rfl⟩, {i | i.val ∈ p.1.2}, trivial, rfl⟩

/-! ### Which points have names -/

/-- A closed tuple in which all limits ω·a below an exponent occur is its own least copy. -/
theorem own_least {D : Dn} (G : GoodN D) {x : Fin D.1.1 → Iio α} {ε : ℕ → Ordinal.{u}} (h : Exps D x ε) (z : (x ⟨0, G.2.1⟩ : Ordinal.{u}) = 0)
    (low : ∀ s < D.1.1 - 1, ∃ a b, ε s = ov (a, b) ∧ ∀ a' ≤ a, ∃ r < D.1.1 - 1, ε r = ov (a', 0)) : ∀ i (hi : i < D.1.1), (x ⟨i, hi⟩ : Ordinal.{u}) = pn D i := by
  obtain ⟨H, K, M, dn⟩ := h
  have lt {s t : ℕ} (hs : s < D.1.1 - 1) (ht : t < D.1.1 - 1) : ε s < ε t ↔ rk D s < rk D t := by rw [← not_le, K t ht s hs, not_le]
  -- an unmarked exponent is some ω·(a+1)
  have lim {s : ℕ} (hs : s < D.1.1 - 1) (c : s ∉ D.2) : ∃ a, ε s = ov (a+1, 0) ∧ ∀ a' ≤ a+1, ∃ r < D.1.1 - 1, ε r = ov (a', 0) := by
    obtain ⟨a, b, e, l⟩ := low s hs
    have c := (M s hs).not.mp c
    rcases b with _ | b
    · rcases a with _ | a
      · exact absurd (.inl (by rw [e]; simp [ov])) c
      · exact ⟨a, e, l⟩
    · exact absurd (.inr ⟨ov (a, b), by rw [e]; simp [ov, add_assoc]⟩) c
  have key : ∀ k, ∀ s < D.1.1 - 1, rk D s = k → ε s = ov (nv D k) := by
    intro k
    induction k with
    | zero =>
      intro s hs e
      have m := mkd_iff G hs
      rw [e] at m
      by_cases c : s ∈ D.2
      · rw [nv, if_pos (m.mpr c)]
        rcases (M s hs).mp c with q | ⟨δ, q⟩
        · rw [q]; simp [ov]
        · obtain ⟨t, ht, q'⟩ := dn s hs δ q
          have := (lt ht hs).mp (by rw [q, q']; exact lt_add_of_pos_right _ one_pos)
          omega
      · obtain ⟨a, q, l⟩ := lim hs c
        obtain ⟨r, hr, q'⟩ := l 0 (Nat.zero_le _)
        have := (lt hr hs).mp (by rw [q, q']; exact (right_ov _ _ trivial trivial).mp (by simp [nlp]))
        omega
    | succ k ih =>
      intro s hs e
      obtain ⟨t, ht, q⟩ := rk_pred G hs e
      have it := ih t ht q
      have l : ε t < ε s := (lt ht hs).mpr (by omega)
      have m := mkd_iff G hs
      rw [e] at m
      by_cases c : s ∈ D.2
      · rw [nv_succ (m.mpr c), ← it]
        rcases (M s hs).mp c with r | ⟨δ, r⟩
        · rw [r] at l; exact absurd l (not_lt.mpr zero_le)
        · obtain ⟨u, hu, r'⟩ := dn s hs δ r
          have a := (lt hu hs).mp (by rw [r, r']; exact lt_add_of_pos_right _ one_pos)
          have a := (K u hu t ht).mpr (by omega)
          rw [r, ← Order.succ_eq_add_one, Order.lt_succ_iff] at l
          rw [r, ← r', le_antisymm a (r' ▸ l)]
      · obtain ⟨a, r, low⟩ := lim hs c
        rw [nv, if_neg (fun h => c (m.mp h))]
        have l1 : nlp (nv D k) (a+1, 0) = true := (right_ov.{u} _ _ trivial trivial).mpr (by rw [← it, ← r]; exact l)
        simp only [nlp, decide_eq_true_eq] at l1
        have l1 : (nv D k).1 ≤ a := by omega
        rcases l1.eq_or_lt with l2 | l2
        · rw [l2]; exact r
        · obtain ⟨u, hu, r'⟩ := low ((nv D k).1 + 1) (by omega)
          have b1 := (lt ht hu).mp (by rw [it, r']; exact (right_ov _ _ trivial trivial).mp (by simp [nlp]))
          have b2 := (lt hu hs).mp (by rw [r, r']; exact (right_ov _ _ trivial trivial).mp (by simp [nlp]; omega))
          omega
  intro i
  induction i with
  | zero => intro _; exact z
  | succ i ih => intro hi; rw [pn_succ G hi, H i hi, ih (by omega), key _ i (by omega) rfl]

/-- The points below a power of ω are closed. -/
theorem seg_clN (c : Ordinal.{u}) : ClN {z : Iio α | (z : Ordinal.{u}) < ω ^ c} := by
  refine clN_iff.mpr ⟨fun o h => ?_, cl_iff.mpr fun x _ y hy l => ?_, fun x _ z hz e h p ep => ?_, fun δ p hp ep y ey => ?_⟩
  · change (o : Ordinal.{u}) < _; rw [h]; exact pw_pos _
  · exact (stp_le (Subtype.coe_lt_coe.mpr l)).trans_lt hy
  · change (p : Ordinal.{u}) < _; rw [ep]; exact lt_of_le_of_lt (by rw [h]; exact le_add_self) hz
  · have hp : (p : Ordinal.{u}) < ω ^ c := hp
    rw [ep] at hp
    change (y : Ordinal.{u}) < _; rw [ey]; exact lt_of_le_of_lt ((opow_le_opow_iff_right one_lt_omega0).mpr le_self_add) hp

/-- **The points of least copies are exactly the points below ω^(ω·ω).** -/
theorem enx_names (α : enx.{u}.World) (z : Iio α.1) : (∃ (D : enx.{u}.Pat) (c : Fin (enx.size D) → Iio α.1), enx.LeastCopy D α c ∧ z ∈ Set.range c) ↔ (z : Ordinal.{u}) < Wn := by
  constructor
  · rintro ⟨D, c, hc, i, rfl⟩; rw [least_valN hc]; exact pn_low _ _
  · intro hz
    -- a bound ω·(A+1) for the exponents
    obtain ⟨A, hA⟩ : ∃ A : ℕ, (z : Ordinal.{u}) < ω ^ ov.{u} (A+1, 0) := by
      by_cases z0 : (z : Ordinal.{u}) = 0
      · exact ⟨0, by rw [z0]; exact pw_pos _⟩
      · obtain ⟨⟨a, b⟩, e⟩ := ov_surj ((lt_opow_iff_log_lt one_lt_omega0 z0).mp hz)
        exact ⟨a, (lt_opow_iff_log_lt one_lt_omega0 z0).mpr (by rw [← e]; exact (right_ov _ _ trivial trivial).mp (by simp [nlp]))⟩
    let P : Set (Iio α.1) := {p | ∃ a ≤ A, (p : Ordinal.{u}) = ω ^ ov.{u} (a, 0)}
    have fP : P.Finite := by
      refine Set.Finite.of_finite_image (f := Subtype.val) (((Set.finite_Iic A).image fun a => ω ^ ov.{u} (a, 0)).subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨p, ⟨a, ha, h⟩, rfl⟩; exact ⟨a, ha, h.symm⟩
    obtain ⟨D, x, G, hx, sub, mn⟩ := exists_copyN ((Set.finite_singleton z).union fP) α.2
    have small : ∀ i, (x i : Ordinal.{u}) < ω ^ ov.{u} (A+1, 0) := fun i => by
      refine mn _ (seg_clN (ov.{u} (A+1, 0))) ?_ ⟨i, rfl⟩
      rintro p (rfl | ⟨a, ha, h⟩)
      · exact hA
      · change (p : Ordinal.{u}) < _; rw [h]
        exact (opow_lt_opow_iff_right one_lt_omega0).mpr ((right_ov _ _ trivial trivial).mp (by simp [nlp]; omega))
    obtain ⟨z0, ε, E⟩ := (copyN_iff G x).mp hx
    have own := own_least G E z0 fun s hs => by
      have le : ω ^ ε s ≤ (x ⟨s+1, by omega⟩ : Ordinal.{u}) := by rw [E.1 s (by omega)]; exact le_add_self
      have lt := (opow_lt_opow_iff_right one_lt_omega0).mp (le.trans_lt (small _))
      obtain ⟨⟨a, b⟩, e⟩ := ov_surj (lt.trans (ov_lt _))
      rw [← e] at lt
      have la := (right_ov _ _ trivial trivial).mpr lt
      simp only [nlp, decide_eq_true_eq] at la
      refine ⟨a, b, e.symm, fun a' ha' => ?_⟩
      have l' : ω ^ ov.{u} (a', 0) < α.1 := by
        refine lt_of_le_of_lt (((opow_le_opow_iff_right one_lt_omega0).mpr ?_).trans le) (x _).2
        rw [← e, ← not_lt, ← right_ov _ _ trivial trivial]; simp [nlp]; omega
      obtain ⟨⟨j, hj⟩, ej⟩ := sub (Set.mem_union_right _ (show (⟨_, l'⟩ : Iio α.1) ∈ P from ⟨a', by omega, rfl⟩))
      obtain ⟨r, rfl, er, -⟩ := st_find E.1 (fun _ => z0) hj (congrArg Subtype.val ej)
      exact ⟨r, by omega, er⟩
    obtain ⟨c, hc, ec⟩ := enx_least ⟨D, G⟩ α ⟨x, hx⟩
    obtain ⟨i, hi⟩ := sub (.inl rfl)
    exact ⟨⟨D, G⟩, c, hc, i, Subtype.ext ((ec i).trans ((own i i.2).symm.trans (congrArg Subtype.val hi)))⟩

#print axioms enx_passes
#print axioms enx_few
#print axioms enx_names

end LogicUnity.CrossRepo.MainBenchEnx
