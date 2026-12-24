import RoadWeakBaseLopNot

/-!
# WEAK BASE: RCA₀ derives: if no sequence of canonical codes descends, then no sequence of notations below φ(1,0,0,0) descends, and none below Γ₀

* `phiSent`: no sequence of notations with the ternary Veblen function descends. `gamSent`: the same for those with the binary function. `tru_…` say what they state in a model of RCA₀; by `RoadWeakBaseLopStd` the order types on ℕ are φ(1,0,0,0) and Γ₀.
* **`nd_phi_prv`**, **`nd_gam_prv`**: RCA₀ derives both from `ndSent`; `lsrc_phi_prv` from legal sources; `phi_gam_prv`: `phiSent ⟹ gamSent`. `cod_phi_prv`, `cod_gam_prv`: the same for well-orders (`phiWOSent`, `gamWOSent`).
* **`phi_map_prv`**: RCA₀ derives that some function takes each notation to a canonical code and keeps the order in both directions.
* `phiSent_nat`: true in ℕ. `prevSent_not`: with the order reversed RCA₀ refutes the sentence, already for the notations below Γ₀.

Only these derivations are proved; whether RCA₀ derives `phiSent` or `gamSent` itself is not a subject of this file.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

section
variable {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def DfF.a1 (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.a1 (F 𝔐 v V) := h.hd.hd
def DfF.a2 (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.a2 (F 𝔐 v V) := h.hd.tl.hd
def DfF.a3 (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.a3 (F 𝔐 v V) := h.hd.tl.tl
def DfF.pt (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.pt (F 𝔐 v V) := .cons h.hd .zero
end

open Classical in
/-- **The comparison of notations**, by its clauses. -/
def dcV : DfO (n := 2) (k := 0) fun _ _ v _ => cV (v 0) (v 1) :=
  .ofF (.rec2 (F := fun _ _ a b => onum (cV a b)) (fun _ _ G a b => onum (CV (fun a b => ofnum (G a b)) a b))
    (by simp only [CV, TV, U2]; dfr [DfF.a1, DfF.a2, DfF.a3, DfF.pt]) (fun _ _ a b => a + b) (fun _ _ => by rdd) (fun _ _ => by odd [ofn_cV.app2])
    (fun _ _ a b => by simp only [ofnum_onum]; rw [cV_def])
    (fun _ _ G G' a b h => congrArg onum (CV_congr fun x y l => by rw [h _ _ l])))
/-- "x is before y." -/
def dvLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => vLt (v 0 : 𝔐.N) (v 1) := by unfold vLt; dfr [DfO.app2 dcV]
/-- **"x is a notation in normal form."** -/
def dNFV : Df (n := 1) (k := 0) fun 𝔐 _ v _ => NFV (v 0 : 𝔐.N) :=
  .rec1 (fun 𝔐 _ R x => x = 0 ∨ x = tv (a1 x) (a2 x) (a3 x) (tl x) ∧ (R (a1 x) ∧ R (a2 x) ∧ R (a3 x) ∧ R (tl x)) ∧
      (cV (a1 x) (pt x) = .lt ∧ cV (a2 x) (pt x) = .lt ∧ cV (a3 x) (pt x) = .lt) ∧ (tl x = 0 ∨ ¬ cV (pt (tl x)) (pt x) = .gt))
    (by simp only [tv]; dfr [DfF.a1, DfF.a2, DfF.a3, DfF.pt, DfO.app2 dcV])
    (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_nfv) (fun _ _ _ => nfv_iff) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      · rw [h _ (a1_lt e), h _ (a2_lt e), h _ (a3_lt e), h _ (tl_lt e)]
/-- "All first arguments in x are 0." -/
def dZ1 : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Z1 (v 0 : 𝔐.N) :=
  .rec1 (fun 𝔐 _ R x => x = 0 ∨ a1 x = 0 ∧ R (a2 x) ∧ R (a3 x) ∧ R (tl x)) (by dfr [DfF.a1, DfF.a2, DfF.a3])
    (fun _ _ x => x) (fun _ _ => .var 0) (fun _ _ => sig_zo) (fun _ _ _ => zo_iff) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      · rw [h _ (a2_lt e), h _ (a3_lt e), h _ (tl_lt e)]

/-! ### The sentences -/

/-- No sequence of notations descends. -/
def dPhi : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n) :=
  .noDesc (P := fun _ _ x => NFV x) (E := fun _ _ x y => vLt x y) dNFV dvLt
/-- No sequence of notations with the binary function descends. -/
def dGam : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n) ∧ Z1 (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n) :=
  .noDesc (P := fun _ _ x => NFV x ∧ Z1 x) (E := fun _ _ x y => vLt x y) (.and dNFV dZ1) dvLt
/-- **No sequence of notations below φ(1,0,0,0) descends**, as a sentence. -/
def phiSent : Sentence := dPhi.φ
/-- **No sequence of notations below Γ₀ descends**, as a sentence. -/
def gamSent : Sentence := dGam.φ
/-- **What `phiSent` says in a model of RCA₀.** -/
theorem tru_phiSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 phiSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n) := dPhi.tru_iff 𝔐
/-- **What `gamSent` says in a model of RCA₀.** -/
theorem tru_gamSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 gamSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n) ∧ Z1 (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n) := dGam.tru_iff 𝔐

/-- The two well-orders. -/
def dPhiWO : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => WO {x : 𝔐.N | NFV x} (relSet fun x y : 𝔐.N => vLt x y) :=
  .wo (P := fun _ _ x => NFV x) (E := fun _ _ x y => vLt x y) dNFV dvLt (fun _ _ => nfv_lin.dom) fun _ _ => nfv_lin.graph
def dGamWO : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => WO {x : 𝔐.N | NFV x ∧ Z1 x} (relSet fun x y : 𝔐.N => vLt x y) :=
  .wo (P := fun _ _ x => NFV x ∧ Z1 x) (E := fun _ _ x y => vLt x y) (.and dNFV dZ1) dvLt (fun _ _ => gam_lin.dom) fun _ _ => gam_lin.graph
def phiWOSent : Sentence := dPhiWO.φ
def gamWOSent : Sentence := dGamWO.φ
theorem tru_phiWOSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 phiWOSent ↔ WO {x : 𝔐.N | NFV x} (relSet fun x y : 𝔐.N => vLt x y) := dPhiWO.tru_iff 𝔐
theorem tru_gamWOSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 gamWOSent ↔ WO {x : 𝔐.N | NFV x ∧ Z1 x} (relSet fun x y : 𝔐.N => vLt x y) := dGamWO.tru_iff 𝔐

/-! ### The derivations -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
theorem gam_of_phi (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n)) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n) ∧ Z1 (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n) := fun ⟨F, f, l, d⟩ => w ⟨F, f, fun n => (l n).1, d⟩
end
/-- **RCA₀ derives: if no sequence of canonical codes descends, then no sequence of notations below φ(1,0,0,0) descends.** -/
theorem nd_phi_prv : Prv RCA (ndSent ⟹ phiSent) := prv_imp dNd dPhi fun _ _ => phi_nd_cod
/-- The same from legal sources. -/
theorem lsrc_phi_prv : Prv RCA (lsrcSent ⟹ phiSent) := prv_imp dLsrc dPhi fun _ _ => phi_nd_src
theorem phi_gam_prv : Prv RCA (phiSent ⟹ gamSent) := prv_imp dPhi dGam fun _ _ => gam_of_phi
/-- **RCA₀ derives: if no sequence of canonical codes descends, then no sequence of notations below Γ₀ descends.** -/
theorem nd_gam_prv : Prv RCA (ndSent ⟹ gamSent) := prv_imp dNd dGam fun _ _ w => gam_of_phi (phi_nd_cod w)
/-- **RCA₀ derives: if the canonical codes are a well-order, then so are the notations below φ(1,0,0,0).** -/
theorem cod_phi_prv : Prv RCA (codSent ⟹ phiWOSent) := prv_imp dWO dPhiWO fun 𝔐 _ w => by
  have h := w.nd
  unfold NoDescent at h; simp only [less_cod, Set.mem_setOf_eq] at h
  exact { nfv_lin with nd := by unfold NoDescent; simpa only [less_vLt, Set.mem_setOf_eq] using phi_nd_cod h }
/-- **… and so are those below Γ₀.** -/
theorem cod_gam_prv : Prv RCA (codSent ⟹ gamWOSent) := prv_imp dWO dGamWO fun 𝔐 _ w => by
  have h := w.nd
  unfold NoDescent at h; simp only [less_cod, Set.mem_setOf_eq] at h
  exact { gam_lin with nd := by unfold NoDescent; simpa only [less_vLt, Set.mem_setOf_eq] using gam_of_phi (phi_nd_cod h) }

/-! ### The map, as a sentence -/

/-- Some function takes each notation to a canonical code and keeps the order in both directions. -/
def dPhiMap : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ G : 𝔐.sets, IsFun G.1 ∧ (∀ a, NFV a → Cod (vl G.1 a)) ∧ ∀ a b, NFV a → NFV b → (cLt (vl G.1 a) (vl G.1 b) ↔ vLt a b) :=
  .exS (n := 0) (k := 0) (R := fun 𝔐 _ _ G _ => IsFun G.1 ∧ (∀ a, NFV a → Cod (vl G.1 a)) ∧ ∀ a b, NFV a → NFV b → (cLt (vl G.1 a) (vl G.1 b) ↔ vLt a b))
    (.and (.isFun 0) (.and (.all (R := fun 𝔐 _ _ a V => NFV a → Cod (vl (V 0).1 a)) (.imp (.ap1 dNFV (.var 0)) (.ap1 dCod (.vl (.var 0) 0))))
      (.all (R := fun 𝔐 _ _ a V => ∀ b, NFV a → NFV b → (cLt (vl (V 0).1 a) (vl (V 0).1 b) ↔ vLt a b)) (.all (R := fun 𝔐 _ v b V => NFV (v 0) → NFV b → (cLt (vl (V 0).1 (v 0)) (vl (V 0).1 b) ↔ vLt (v 0) b))
        (.imp (.ap1 dNFV (.var 1)) (.imp (.ap1 dNFV (.var 0)) (.iff (.ap2 dcLt (.vl (.var 1) 0) (.vl (.var 0) 0)) (.ap2 dvLt (.var 1) (.var 0)))))))))
def phiMapSent : Sentence := dPhiMap.φ
theorem tru_phiMapSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 phiMapSent ↔ ∃ G : 𝔐.sets, IsFun G.1 ∧ (∀ a, NFV a → Cod (vl G.1 a)) ∧ ∀ a b, NFV a → NFV b → (cLt (vl G.1 a) (vl G.1 b) ↔ vLt a b) := dPhiMap.tru_iff 𝔐
/-- **RCA₀ derives: the notations below φ(1,0,0,0) go into the canonical codes, with the order kept in both directions.** -/
theorem phi_map_prv : Prv RCA phiMapSent := dPhiMap.prv fun 𝔐 _ => by
  have f : IsFun (relSet fun x y : 𝔐.N => y = phT x) := ⟨relSet_mem (by rdd [fn_phT.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have g (x : 𝔐.N) : vl (relSet fun x y : 𝔐.N => y = phT x) x = phT x := (vl_val f x).trans (mem_relSet (R := fun x y => y = phT x).mp (f.pair_val x))
  refine ⟨⟨_, f.mem⟩, f, fun a h => ?_, fun a b h k => ?_⟩
  · rw [g]; exact cod_ph h
  · rw [g, g]; exact cLt_ph h k

/-! ### Controls -/

/-- **Both are true in ℕ.** -/
theorem phiSent_nat : Tru standard phiSent ∧ Tru standard gamSent := by
  have h := phi_nd_cod ((tru_ndSent _).mp lsrcSent_nat.2)
  exact ⟨(tru_phiSent _).mpr h, (tru_gamSent _).mpr (gam_of_phi h)⟩

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- The notation of n: the sum of n terms φ(0,0,0). -/
theorem num_ex : ∃ G : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => G (v 0)) ∧ G 0 = 0 ∧ ∀ n, G (n + 1) = tv 0 0 0 (G n) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else tv 0 0 0 (ent s (pd x))) (by tdd [Fn.tv])
  refine ⟨F, hF, ?_, fun n => ?_⟩
  · obtain ⟨s, h, -⟩ := e 0; rw [h, if_pos rfl]
  · obtain ⟨s, h, val⟩ := e (n + 1)
    rw [h, if_neg (RCA0.succ_ne_zero _), pd_succ, val _ (lt_succ_self n)]
end
/-- No sequence of notations below Γ₀ ascends. -/
def dPrev : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFV (f.val n) ∧ Z1 (f.val n)) ∧ ∀ n, vLt (f.val n) (f.val (n + 1)) :=
  .noDesc (P := fun _ _ x => NFV x ∧ Z1 x) (E := fun _ _ x y => vLt y x) (.and dNFV dZ1) (.ap2 (P := fun _ _ x y => vLt x y) dvLt (.var 1) (.var 0))
def prevSent : Sentence := dPrev.φ
/-- **With the order reversed the sentence is refuted in RCA₀**, by the notations 0, 1, 2, …. -/
theorem prevSent_not : Prv RCA (∼prevSent) := dPrev.not.prv fun 𝔐 _ => by
  classical
  obtain ⟨G, hG, g0, gs⟩ := num_ex (𝔐 := 𝔐)
  have f : IsFun (relSet fun x y : 𝔐.N => y = G x) := ⟨relSet_mem (by rdd [hG.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have g (x : 𝔐.N) : f.val x = G x := mem_relSet (R := fun x y => y = G x).mp (f.pair_val x)
  have z (x : 𝔐.N) (h : x ≠ 0) : cV 0 x = .lt := by rw [cV_def, CV, if_pos rfl, if_neg h]
  have pg (n : 𝔐.N) : G n = 0 ∨ pt (G n) = tv 0 0 0 0 := by
    rcases RCA0.zero_or_succ n with rfl | ⟨m, rfl⟩
    · exact .inl g0
    · exact .inr (by rw [gs, pt_tv])
  have a (n : 𝔐.N) : NFV (G n) ∧ Z1 (G n) ∧ cV (G n) (G (n + 1)) = .lt := by
    refine strong1 (R := fun n => NFV (G n) ∧ Z1 (G n) ∧ cV (G n) (G (n + 1)) = .lt) (by odd [sig_nfv.ap1, sig_zo.ap1, hG.app1, OFn.sig, ofn_cV.app2]) (fun n ih => ?_) n
    rcases RCA0.zero_or_succ n with rfl | ⟨m, rfl⟩
    · rw [gs, g0]; exact ⟨nfv_zero, zo_iff.mpr (.inl rfl), z _ (tv_ne _ _ _ _)⟩
    · obtain ⟨i, j, k⟩ := ih m (lt_succ_self m)
      rw [gs (m + 1), gs m] at *
      refine ⟨nfv_tv.mpr ⟨⟨nfv_zero, nfv_zero, nfv_zero, i⟩, ⟨z _ (tv_ne _ _ _ _), z _ (tv_ne _ _ _ _), z _ (tv_ne _ _ _ _)⟩, (pg m).imp id fun e => by rw [e, cV_refl]; simp⟩,
        zo_iff.mpr (.inr (by rw [a1_tv, a2_tv, a3_tv, tl_tv]; exact ⟨rfl, zo_iff.mpr (.inl rfl), zo_iff.mpr (.inl rfl), j⟩)), ?_⟩
      rw [cV_ne (tv_ne _ _ _ _) (tv_ne _ _ _ _), ← cV_pt, pt_tv, pt_tv, cV_refl, tl_tv, tl_tv, k]; rfl
  exact fun h => h ⟨_, f, fun n => by rw [g]; exact ⟨(a n).1, (a n).2.1⟩, fun n => by rw [g, g]; exact (a n).2.2⟩
end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nd_phi_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nd_gam_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.phi_map_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.prevSent_not
