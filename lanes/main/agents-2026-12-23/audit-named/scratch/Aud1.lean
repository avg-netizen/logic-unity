import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvExt

/-! Second reading of `named-mover`: the condition "copies start at 0", maps that are embeddings, what the worlds above ω^(ω+ω) add. Scratch, not part of the library. -/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ cast_strict lnorm exists_sum right_nl sm_app)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false
universe u

/-! ### The main statements with all hypotheses -/

example (b : List ℕ) (h : ℕ → ℕ) (hh : StrictMono h) : ((∀ w, (nmv.{u} b h).Occ w) ∧ (∀ w, (nmv.{u} b h).Least w) ∧ (∀ w, (nmv.{u} b h).Compare w) ∧
    (∀ w w', (nmv.{u} b h).Agree w w') ∧ ∀ w w', (nmv.{u} b h).Recover w w') ↔ Computable h := nmv_passes_iff hh
example (b : List ℕ) (h : ℕ → ℕ) (hh : StrictMono h) (α : Ordinal.{u}) : (nmv.{u} b h).Least α := nmv_least hh α
example (S : Ordinal.{u} → Ordinal.{u}) : (∀ α β, (fam S).Agree α β) ↔ ∀ α, (fam S).Least α := fam_agree_iff S
example (S : Ordinal.{u} → Ordinal.{u}) (α β : Ordinal.{u}) : (fam S).Recover α β := fam_recover S α β
example (b : List ℕ) (h : ℕ → ℕ) (hh : StrictMono h) (α : Ordinal.{u}) (F : Set (Iio α)) (hF : F.Finite) :
    ∃ A : Set (Iio α), A.Finite ∧ ClS (mv b h) A ∧ F ⊆ A ∧ ∀ B, ClS (mv b h) B → F ⊆ B → A ⊆ B := exists_hullS b hh hF

/-! ### Without the condition on 0 -/

/-- The level of S without the condition that copies start at 0. -/
noncomputable def famF (S : Ordinal.{u} → Ordinal.{u}) : Level.{u+1, u+1} where
  Pat := {P : Nam // GoodN P}
  code := namCode
  size P := P.1.1.1
  size_comp := (fam S).size_comp
  World := Ordinal.{u}
  Pt α := Iio α
  Copy P _ x := Copy P.1.1 x ∧ ∀ i j : Fin P.1.1.1, gr P.1.2 i j → S (x i) = x j
  Emb α _ g := Scales g ∧ ∀ x y : Iio α, S x = y → S (g x) = g y

/-- **For 1 + ξ without that condition a pattern with three points has no least copy**: two equal steps, the middle point fixed. The copies 0, ω, ω·2 and ω, ω+1, ω+2 have none below both. -/
theorem free_not_least {α : Ordinal.{u}} (hα : (ω : Ordinal.{u}) + ω < α) : ¬ (famF.{u} fun x => 1 + x).Least α := by
  obtain ⟨D, sz, R⟩ := weak_orders.{u}.1 [0, 0]
  have sz : D.1.1 = 3 := sz
  have GP : GoodN (D.1, [(1, 1)]) := ⟨D.2, fun p hp => by obtain rfl := List.mem_singleton.mp hp; dsimp only; omega⟩
  have st : ∀ s < D.1.1 - 1, ∀ t < D.1.1 - 1, Stp D.1 s t := fun s hs t ht => (R s (by simp; omega) t (by simp; omega)).mpr (by
    have : s < 2 := by omega
    have : t < 2 := by omega
    interval_cases s <;> interval_cases t <;> simp)
  intro H
  have mk (x a : Ordinal.{u}) (h2 : x + ω ^ a + ω ^ a < α) (f : 1 + (x + ω ^ a) = x + ω ^ a) : ∃ c : Fin D.1.1 → Iio α, (famF.{u} fun x => 1 + x).Copy ⟨_, GP⟩ α c ∧
      (c ⟨0, by omega⟩ : Ordinal.{u}) = x ∧ (c ⟨1, by omega⟩ : Ordinal.{u}) = x + ω ^ a ∧ (c ⟨2, by omega⟩ : Ordinal.{u}) = x + ω ^ a + ω ^ a := by
    let v (i : ℕ) : Ordinal.{u} := if i = 0 then x else if i = 1 then x + ω ^ a else x + ω ^ a + ω ^ a
    have hv (i : ℕ) : v i < α := by
      refine lt_of_le_of_lt ?_ h2
      simp only [v]; split_ifs
      exacts [le_self_add.trans le_self_add, le_self_add, le_rfl]
    refine ⟨fun i => ⟨v i.val, hv _⟩, ⟨(copy_iff D.2 _).mpr ⟨fun _ => a, fun i hi => ?_, fun s hs t ht => iff_of_true le_rfl (st s hs t ht)⟩, fun i j r => ?_⟩, rfl, rfl, rfl⟩
    · have : i < 2 := by omega
      interval_cases i <;> simp [v]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (List.mem_singleton.mp r)
      simp only [v, e1, e2]; simpa using f
  have o1 : (1 : Ordinal.{u}) + ω = ω := one_add_of_omega0_le le_rfl
  obtain ⟨x, hx, x0, x1, x2⟩ := mk 0 1 (by simpa using hα) (by simpa using o1)
  obtain ⟨y, hy, y0, y1, y2⟩ := mk ω 0 (by
      rw [opow_zero, add_assoc]; refine lt_trans ((add_lt_add_iff_left _).mpr ?_) hα
      rw [one_add_one_eq_two]; exact_mod_cast natCast_lt_omega0 2) (by rw [← add_assoc, o1])
  obtain ⟨(c : Fin D.1.1 → Iio α), hc⟩ := H ⟨_, GP⟩ ⟨x, hx⟩
  obtain ⟨ε, S, K⟩ := (copy_iff D.2 c).mp hc.1.1
  have c0 : (c ⟨0, by omega⟩ : Ordinal.{u}) = 0 := by
    have : (c ⟨0, by omega⟩ : Ordinal.{u}) ≤ x ⟨0, by omega⟩ := hc.2 x hx _
    rw [x0] at this; exact le_antisymm this zero_le
  have e1 : (c ⟨1, by omega⟩ : Ordinal.{u}) = ω ^ ε 0 := by rw [S 0 (by omega), c0, zero_add]
  have e2 : (c ⟨2, by omega⟩ : Ordinal.{u}) = ω ^ ε 0 + ω ^ ε 0 := by
    have q : ε 1 = ε 0 := le_antisymm ((K 1 (by omega) 0 (by omega)).mpr (st _ (by omega) _ (by omega))) ((K 0 (by omega) 1 (by omega)).mpr (st _ (by omega) _ (by omega)))
    rw [S 1 (by omega), e1, q]
  have fx : 1 + (c ⟨1, by omega⟩ : Ordinal.{u}) = c ⟨1, by omega⟩ := hc.1.2 ⟨1, by change 1 < D.1.1; omega⟩ ⟨1, by change 1 < D.1.1; omega⟩ (List.mem_singleton.mpr rfl)
  have big : ω ≤ (ω : Ordinal.{u}) ^ ε 0 := by
    by_contra q
    obtain ⟨n, hn⟩ := lt_omega0.mp (not_le.mp q)
    rw [e1, hn] at fx
    have : 1 + n = n := by exact_mod_cast fx
    omega
  have : (c ⟨2, by omega⟩ : Ordinal.{u}) ≤ y ⟨2, by omega⟩ := hc.2 y hy _
  rw [e2, y2, opow_zero, add_assoc, one_add_one_eq_two] at this
  have t : (2 : Ordinal.{u}) < ω := by exact_mod_cast natCast_lt_omega0 2
  exact absurd (((add_lt_add_iff_left ω).mpr t).trans_le (add_le_add big big)) (not_lt.mpr this)

/-- So the level of 1 + ξ passes only with the condition on 0. -/
theorem zero_needed : (fam.{u} fun x => 1 + x).Passes ∧ ¬ (famF.{u} fun x => 1 + x).Passes := by
  constructor
  · have := nmv_passes.{u} [0] (h := id) strictMono_id Computable.id
    rwa [nmv, mv_one] at this
  · exact fun H => free_not_least (Order.lt_succ _) (H.2.1 (Order.succ (ω + ω) : Ordinal.{u}))

/-! ### The named map as a map of the level -/

/-- S takes the step by ω^ε to a step by ω^(f ε). -/
def StepMap (S f : Ordinal.{u} → Ordinal.{u}) : Prop := StrictMono f ∧ ∀ x ε, S (x + ω ^ ε) = S x + ω ^ f ε

theorem stepMap_iff {S f : Ordinal.{u} → Ordinal.{u}} (hf : StrictMono f) : StepMap S f ↔ ∀ x, S x = S 0 + lift f x := by
  constructor
  · rintro ⟨-, H⟩ x
    obtain ⟨L, rfl⟩ := exists_sum x
    rw [lift_sm hf]
    induction L using List.reverseRecOn with
    | nil => simp [sm]
    | append_singleton L a ih =>
      rw [smA_app, smA_app, ← add_assoc, ← ih]
      simpa [sm] using H (sm id L) a
  · intro H
    refine ⟨hf, fun x ε => ?_⟩
    obtain ⟨L, rfl⟩ := exists_sum x
    have : sm id L + ω ^ ε = sm id (L ++ [ε]) := by rw [smA_app]; simp [sm]
    rw [H, H (sm id L), this, lift_sm hf, lift_sm hf, smA_app, ← add_assoc]; simp [sm]

theorem mv_step (b : List ℕ) {h : ℕ → ℕ} (hh : StrictMono h) : StepMap (mv.{u} b h) (bar h) :=
  (stepMap_iff (bar_strict hh)).mpr fun x => by rw [mv, mv, lift_zero (bar_strict hh), add_zero]

/-- **S is an embedding of its level iff it fixes 0.** -/
theorem self_emb {S f : Ordinal.{u} → Ordinal.{u}} (H : StepMap S f) {α γ : Ordinal.{u}} (α0 : 0 < α) (k : ∀ x < α, S x < γ) :
    (fam S).Emb α γ (fun x : Iio α => (⟨S x, k x x.2⟩ : Iio γ)) ↔ S 0 = 0 := by
  constructor
  · intro E; exact E.2.1 ⟨0, α0⟩ rfl
  · intro z
    refine ⟨⟨f, H.1.strictMonoOn _, fun x ε _ => H.2 x ε⟩, fun x hx => ?_, fun x y e => ?_⟩
    · change S x = 0; rw [hx, z]
    · change S (S x) = S y; rw [e]

/-- `Types` fails also for tuples that start with 0, for the reason that it fails for `mrp`: 0, 2 is not closed under stops. -/
theorem types_zero (S : Ordinal.{u} → Ordinal.{u}) : ¬ ∃ (P : (fam S).Pat) (e : (fam S).size P = 2), (fam S).Copy P (ω : Ordinal.{u}) (pair (α := (ω : Ordinal.{u})) le_rfl 2 ∘ Fin.cast e) := by
  rintro ⟨P, e, hp⟩
  have := hull_large (α := (ω : Ordinal.{u})) le_rfl 2 P.2.1 hp.1.1 fun z ⟨i, hi⟩ => ⟨Fin.cast e.symm i, hi⟩
  exact absurd (this.trans_eq e) (lt_irrefl _)

/-! ### Least copies for all maps that keep steps -/

theorem copy_solH {b : List ℕ} {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H) {α : Ordinal.{u}} {P : Nam} (g : GoodN P) (x : Fin P.1.1 → Iio α) :
    CopyN (fun x => sm Nat.cast b + lift H x) P x ↔ ∃ V : ℕ → Ordinal.{u}, StrictMono V ∧ SolO H (sysP b P) V ∧ ∀ i : Fin P.1.1, (x i : Ordinal.{u}) = plc V (rankOf P.1) i.val := by
  rw [copyN_iff g (rankOf_spec g.1)]
  exact exists_congr fun V => and_congr_right fun hV => and_congr_left fun _ => (sys_iff hH hV b _ _).symm

theorem least_H (b : List ℕ) {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H) (α : Ordinal.{u}) : (fam fun x => sm Nat.cast b + lift H x).Least α := by
  rintro P ⟨x, hx⟩
  obtain ⟨V₀, -, s0, -⟩ := (copy_solH hH P.2 x).mp hx
  obtain ⟨V, sV, lV⟩ := solo_least hH ⟨V₀, s0⟩
  obtain ⟨V', hV', E⟩ := exists_strict _ V sV.1
  have sV' := solo_congr (fun i hi => (E i hi).symm) sV
  have below {x : Fin P.1.1.1 → Iio α} (hx : CopyN (fun x => sm Nat.cast b + lift H x) P.1 x) (i : Fin P.1.1.1) : plc V' (rankOf P.1.1) i.val ≤ x i := by
    obtain ⟨W, hW, sW, EW⟩ := (copy_solH hH P.2 x).mp hx
    rw [EW]
    exact sm_le_sm hV' hW fun a ha => by
      have := lt_top (List.mem_of_mem_take ha)
      rw [E a this]; exact lV W sW a this
  exact ⟨fun i => ⟨plc V' (rankOf P.1.1) i.val, (below hx i).trans_lt (iio_lt (α := α) (x i))⟩, (copy_solH hH P.2 _).mpr ⟨V', hV', sV', fun _ => rfl⟩, fun y hy i => below hy i⟩

/-- **Every map S that takes steps to steps, with S 0 < ω^ω, has least copies in all worlds, so all worlds agree.** -/
theorem step_least {S f : Ordinal.{u} → Ordinal.{u}} (H : StepMap S f) (z : S 0 < ω ^ (ω : Ordinal.{u})) : (∀ α, (fam S).Least α) ∧ ∀ α β, (fam S).Agree α β := by
  obtain ⟨b, e⟩ := MainMeasCalc.exists_val (S 0) z
  have : S = fun x => sm Nat.cast b + lift f x := funext fun x => by rw [(stepMap_iff H.1).mp H x, MainMeasBoth.sm_val, e]
  have L : ∀ α, (fam S).Least α := by rw [this]; exact least_H b H.1
  exact ⟨L, (fam_agree_iff S).mpr L⟩

/-- `spike` takes no steps to steps. -/
theorem spike_not_step (f : Ordinal.{u} → Ordinal.{u}) : ¬ StepMap spike.{u} f := fun H => by
  obtain ⟨α, h⟩ := spike_not_least.{u}
  refine h ((step_least H ?_).1 α)
  have p : (1 : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := by simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr omega0_pos
  refine lt_of_le_of_lt (add_le_add (b := 1) (d := 1) (by simp) (by split_ifs <;> simp)) (isPrincipal_add_omega0_opow _ p p)

/-! ### What long worlds add -/

/-- **Every name has its value below ω^(ω+ω), and worlds from there on have the same patterns**, for every strictly increasing h. -/
theorem names_low {b : List ℕ} {h : ℕ → ℕ} (hh : StrictMono h) {α : Ordinal.{u}} {P : (nmv.{u} b h).Pat} (o : (nmv b h).Occurs P α) :
    (∀ c : Fin ((nmv b h).size P) → Iio α, (nmv b h).LeastCopy P α c → ∀ i, (c i : Ordinal.{u}) < ω ^ ((ω : Ordinal.{u}) + ω)) ∧
      ∀ β : Ordinal.{u}, ω ^ ((ω : Ordinal.{u}) + ω) ≤ β → (nmv b h).Occurs P β := by
  obtain ⟨V, sV, lV⟩ := solo_least (bar_strict hh) (sol_of_occurs hh o)
  obtain ⟨c, C, ⟨v, hv, -⟩, -⟩ := cut_of_sol sV
  have J := join_sol.{u} C hv
  have small (i : ℕ) : plc V (rankOf P.1.1) i < ω ^ ((ω : Ordinal.{u}) + ω) := by
    obtain ⟨V', hV', E⟩ := exists_strict _ V sV.1
    rw [plc_congr (e := rankOf P.1.1) (fun i hi => (E i hi).symm) i]
    refine sm_lt (right_nl hV') fun a ha => ?_
    have t := lt_top (List.mem_of_mem_take ha)
    rw [E a t]
    refine (lV _ J a t).trans_lt ?_
    rw [join]; split_ifs
    · exact (natCast_lt_omega0 _).trans_le le_self_add
    · exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)
  obtain ⟨L1, L2⟩ := least_of hh sV lV
  refine ⟨fun c hc i => ?_, fun β hβ => (L2 β).mpr fun i _ => (small i).trans_le hβ⟩
  obtain ⟨d, hd, ed⟩ := L1 α o
  rw [Level.least_unique hc hd, ed]; exact small _

end LogicUnity.CrossRepo.MainBenchMrp

open LogicUnity.CrossRepo.MainBenchMrp in
#print axioms zero_needed
#print axioms LogicUnity.CrossRepo.MainBenchMrp.free_not_least
#print axioms LogicUnity.CrossRepo.MainBenchMrp.self_emb
#print axioms LogicUnity.CrossRepo.MainBenchMrp.mv_step
#print axioms LogicUnity.CrossRepo.MainBenchMrp.step_least
#print axioms LogicUnity.CrossRepo.MainBenchMrp.spike_not_step
#print axioms LogicUnity.CrossRepo.MainBenchMrp.names_low
#print axioms LogicUnity.CrossRepo.MainBenchMrp.types_zero
