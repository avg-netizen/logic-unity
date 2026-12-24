import LogicUnity.CrossRepo.RoadWeakBaseCvbSen
open Lean Elab Command LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Cvb
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut ax : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (env.header.moduleNames[i.toNat]!.toString.splitOn "RoadWeakBaseCvb").length > 1 then
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do ax := ax.insert a
  logInfo m!"{toString n} declarations, axioms: {toString ax.toList}"
#check @Cvb.tree_rows
#check @Cvb.rows_change
#check @Cvb.cvr_tap
#check @Cvb.cvr_change
#check @Cvb.cvr_clash
#check @Cvb.cvr_good
#check @Cvb.good_change
#check @Cvb.cvr_eps
#print axioms Uni.stpTree_prv
#print axioms Uni.stpRows_prv
#print axioms Uni.stpCvr_prv
#print axioms Uni.stpClash_prv
#print axioms Uni.kt_stpGood_prv
#print axioms Uni.stpGoodSent_nat
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐] {S S' : Bat.Base 𝔐}
open RCA0 Urd Rco Rcm
/-- KT(Σ): no sequence of tapes of legal sources over S descends in `rLt S`. -/
theorem no_descent_rc (w : KT 𝔐 sig4 sig4) (S : Bat.Base 𝔐) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Rc S (f.val n)) ∧ ∀ n, rLt S (f.val (n + 1)) (f.val n) := by
  rintro ⟨F, f, t, d⟩
  obtain ⟨G, g, h⟩ := sources_rc f t
  exact no_descent_src w ⟨G, g, fun n => (rLt_tap (h _).1 (h _).1).mp (by rw [(h _).2, (h _).2]; exact d n)⟩
#print axioms no_descent_rc
/-- control: a number that is no tape is covered by none and covers none -/
example {U V : 𝔐.N} (h : Cvr S U V) : Rc S U ∧ Rc S V := by obtain ⟨p, q, a, b, c, d, -⟩ := h; exact ⟨⟨p, a, c⟩, ⟨q, b, d⟩⟩
theorem seed_ts (q : 𝔐.N) (k : Leg q) : Emb (atom (1 + 1)) (ts q) := by
  refine strong1 (R := fun q => Leg q → Emb (atom (1 + 1)) (ts q)) (by rdd [sig_leg.ap1, sig_emb.ap2, fn_ts.app1]) (fun q ih k => ?_) q k
  rcases leg_iff.mp k with rfl | ⟨c, l⟩ | c
  · rw [ts_seed]; exact emb_a _
  · have := ih _ (tl_lt (rai_ne c)) l
    rw [c, ts_rai]; split_ifs
    · exact emb_a _
    · exact emb_l (.inr (.inr this))
  · have m : Mo q := ⟨k, c.1⟩
    rw [c.1, ts_mov]; exact emb_l (.inl (ih _ (mp_lt (mov_ne m)).1 m.leg.1))
/-- control: over every step the tape of the seed is covered by the tape of every legal source q; for a move q it is another tape -/
theorem seed_cvr {q : 𝔐.N} (k : Leg q) : Cvr S (tap S 0) (tap S q) := (cvr_tap leg_seed k).mpr (by rw [ts_seed]; exact seed_ts q k)
example {q : 𝔐.N} (k : Mo q) : tap S 0 ≠ tap S q := fun h => mo_long k 0 (((tap_iff.mp h).symm).trans Bat.RR_seed)
/-- control: the order is no empty relation and is irreflexive -/
example {U : 𝔐.N} (h : Rc S U) : ¬ rLt S U U := cvr_clash (cvr_refl h)
-- the formulas mean what the names say, with S for every step
#check @Uni.tru_stpTree
#check @Uni.tru_stpRows
#check @Uni.tru_stpCvr
#check @Uni.tru_stpClash
#check @Uni.tru_stpGood
