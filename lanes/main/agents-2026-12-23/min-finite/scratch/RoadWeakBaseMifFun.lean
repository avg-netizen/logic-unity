import RoadWeakBaseMifList

/-!
# WEAK BASE: lists of minimal copies by one function, in every model of RCA₀

* **`idx_fun`**: one function J of the model gives for each pattern D a list of pairs (E, s), a closed pattern and places in it, such that along every infinite well-order the minimal copies of D are exactly the parts at s of the least copies of the E.
  J does not depend on the order. (Infinite: with increasing m-tuples for all m.)
* **`om_list`**: along ω one function gives for every pattern the list of all its minimal copies.
* **`lisF_iff`**: "along every well-order one function gives these lists for all patterns" ⇔ ACA₀.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Mif
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Clr
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- An order with increasing m-tuples for every m. -/
def InfO (D' L : Set 𝔐.N) : Prop := ∀ m, ∃ e, Tup D' L m e
/-- s lists pairs (E, s') such that the minimal copies of D along (D', L) are the parts at s' of the least copies of the E. -/
def LisI (D' L : Set 𝔐.N) (D s : 𝔐.N) : Prop := ∀ d, MinD D' L D d ↔ ∃ i, i < len s ∧ ∃ y, LeaD D' L (fst (ent s i)) y ∧ Pck (fst D) (snd (ent s i)) y d

theorem om_inf : InfO (Set.univ : Set 𝔐.N) (NLt 𝔐) := fun m => by obtain ⟨i, hi, -⟩ := id_first m; exact ⟨i, hi.1⟩
theorem occ_all {D' L : Set 𝔐.N} (l : Lin D' L) (I : InfO D' L) : {E | AxD E ∧ ∃ c, CopD D' L E c} = {E : 𝔐.N | AxD E} :=
  Set.ext fun E => and_iff_left_of_imp fun A => by obtain ⟨m, h, -⟩ := sdN_ex E; exact (occ_names l A h).mpr (I m)

variable (𝔐) in
/-- The function J, with what is needed to compute the lists along ω. -/
theorem idx_ex : ∃ Γ, ∃ g : IsFun (𝔐 := 𝔐) Γ, (∀ E s, AxD E → ∃ e, Can E e ∧ LeaD Set.univ (NLt 𝔐) E e ∧ Pck (len s) s e (g.val (pair E s))) ∧ ∃ J, ∃ j : IsFun (𝔐 := 𝔐) J,
    ∀ D, 0 < fst D → ∃ b, Bnd (fst D) b ∧ ∀ z, (∃ i, i < len (j.val D) ∧ ent (j.val D) i = z) ↔ Bst g {E : 𝔐.N | AxD E} D b z := by
  obtain ⟨Γ, g, hg⟩ := pick_fun 𝔐
  have hO : ({E | AxD E} : Set 𝔐.N) ∈ 𝔐.sets := set0 (sig_axD (.var 0))
  let S (D s b B u : 𝔐.N) : Prop := BndU (fst D) b u ∧ (∀ z, z < b → ∃ d, d < B ∧ g.val z = d) ∧ (∀ i, i < len s → BstB g {E : 𝔐.N | AxD E} B D b (ent s i)) ∧ ∀ z, z < b → BstB g {E : 𝔐.N | AxD E} B D b z → ∃ i, i < len s ∧ ent s i = z
  obtain ⟨J, j, hj⟩ := uniformize (𝔐 := 𝔐) (R := fun D s => ∃ x, S D s (fst x) (fst (snd x)) (snd (snd x)))
    (Sig1.mk (R := fun v x => S (v 0) (v 1) (fst x) (fst (snd x)) (snd (snd x))) (by bdd [sig_bndU, sig_bstB g hO, g.graph, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd])) fun D => by
      obtain ⟨b, hb⟩ := bnd_ex (fst D)
      obtain ⟨u, hu⟩ := (bndU_iff _ _).mp hb
      obtain ⟨B, hB⟩ := val_bd g b
      obtain ⟨s, -, h⟩ := sort_ex (nlt_lin (𝔐 := 𝔐)) (P := fun z => BstB g {E : 𝔐.N | AxD E} B D b z) (by bdd [sig_bstB g hO]) (fun _ _ => trivial) b
      exact ⟨s, pair b (pair B u), by simp only [fst_pair, snd_pair]; exact ⟨hu, fun z hz => ⟨_, hB z hz, rfl⟩, fun i hi => ((h _).mp ⟨i, hi, rfl⟩).2, fun z hz k => (h z).mpr ⟨hz, k⟩⟩⟩
  refine ⟨Γ, g, hg, J, j, fun D _ => ?_⟩
  obtain ⟨x, h1, h2, h3, h4⟩ := hj D
  have hB (z) (hz : z < fst x) : g.val z < fst (snd x) := by obtain ⟨d, h, e⟩ := h2 z hz; exact e ▸ h
  refine ⟨fst x, (bndU_iff _ _).mpr ⟨_, h1⟩, fun z => ⟨?_, fun h => h4 z h.1.1 ((bstB_iff g hB).mpr h)⟩⟩
  rintro ⟨i, hi, rfl⟩; exact (bstB_iff g hB).mp (h3 i hi)

/-- The lists of J are right along every infinite good order. -/
theorem idx_ok {Γ : Set 𝔐.N} {g : IsFun Γ} (hg : ∀ E s, AxD E → ∃ e, Can E e ∧ LeaD Set.univ (NLt 𝔐) E e ∧ Pck (len s) s e (g.val (pair E s))) {D' L : Set 𝔐.N} (l : Lin D' L) (G : GoodO D' L) (I : InfO D' L)
    {D b s : 𝔐.N} (n0 : 0 < fst D) (Bn : Bnd (fst D) b) (h : ∀ z, (∃ i, i < len s ∧ ent s i = z) ↔ Bst g {E : 𝔐.N | AxD E} D b z) : LisI D' L D s := fun d => by
  rw [min_iff_pick hg l (fun _ A ⟨_, h⟩ => least_of_good l G A h) n0 Bn, occ_all l I]
  constructor
  · rintro ⟨E, s', y, h1, h2, h3⟩
    obtain ⟨i, hi, e⟩ := (h _).mpr h1
    exact ⟨i, hi, y, by rwa [e, fst_pair], by rwa [e, snd_pair]⟩
  · rintro ⟨i, hi, y, h2, h3⟩
    have q := (h _).mp ⟨i, hi, rfl⟩
    exact ⟨_, _, y, by rwa [← q.1.2.1.2.1.1], h2, h3⟩

/-- **One function, independent of the order, gives the minimal copies of all patterns along all infinite good orders**, as parts of least copies of closed patterns. -/
theorem idx_fun : ∃ J, ∃ j : IsFun (𝔐 := 𝔐) J, ∀ D, 0 < fst D → ∀ D' L : Set 𝔐.N, Lin D' L → GoodO D' L → InfO D' L → LisI D' L D (j.val D) := by
  obtain ⟨Γ, g, hg, J, j, h⟩ := idx_ex 𝔐
  exact ⟨J, j, fun D n0 D' L l G I => by obtain ⟨b, B, h⟩ := h D n0; exact idx_ok hg l G I n0 B h⟩

theorem om_good : GoodO (Set.univ : Set 𝔐.N) (NLt 𝔐) := (good_iff_least nlt_lin).mp fun E A _ => by obtain ⟨c, h⟩ := can_ex A; exact ⟨c, can_least A h⟩

/-- **Along ω one function gives for every pattern the list of all its minimal copies.** -/
theorem om_list : ∃ F, ∃ f : IsFun (𝔐 := 𝔐) F, ∀ D, 0 < fst D → LisD Set.univ (NLt 𝔐) D (f.val D) := by
  obtain ⟨Γ, g, hg, J, j, h⟩ := idx_ex 𝔐
  obtain ⟨F, f, hf⟩ := uniformize (𝔐 := 𝔐) (R := fun D s => ∃ w, j.val D = w ∧ (len s = len w ∧ ∀ i, i < len w → g.val (ent w i) = ent s i)) (Sig1.mk (R := fun v w => j.val (v 0) = w ∧ (len (v 1) = len w ∧ ∀ i, i < len w → g.val (ent w i) = ent (v 1) i)) (by bdd [j.graph, g.graph, Fn0.len, Fn0.ent])) fun D => by
    obtain ⟨s, -, s2, s3⟩ := exists_seq (R := fun i x => g.val (ent (j.val D) i) = x) (by bdd [g.graph, Fn0.ent]) (len (j.val D)) fun i _ => ⟨_, rfl⟩
    exact ⟨s, _, rfl, s2, s3⟩
  refine ⟨F, f, fun D n0 d => ?_⟩
  obtain ⟨b, B, h⟩ := h D n0
  obtain ⟨_, rfl, f1, f2⟩ := hf D
  rw [idx_ok hg nlt_lin om_good om_inf n0 B h d, f1]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [← f2 i hi]
  have q := (h _).mp ⟨i, hi, rfl⟩
  obtain ⟨e, -, e1, e2⟩ := hg (fst (ent (j.val D) i)) (snd (ent (j.val D) i)) q.1.2.1.1
  rw [q.1.2.1.2.1.2.2.1, ← q.1.2.1.2.1.1] at e2
  refine ⟨fun r => ⟨e, e1, r ▸ e2⟩, fun ⟨y, h1, h2⟩ => ?_⟩
  obtain rfl := LeaD.uniq nlt_lin e1 h1
  exact seq_ext e2.1 h2.1 (e2.2.1.trans h2.2.1.symm) fun p hp => (e2.2.2 p (e2.2.1 ▸ hp)).trans (h2.2.2 p (e2.2.1 ▸ hp)).symm

variable (𝔐) in
/-- Along every well-order one function gives for every pattern the list of all its minimal copies. -/
def LisF : Prop := ∀ D' L : Set 𝔐.N, WO D' L → ∃ F, ∃ f : IsFun F, ∀ D, 0 < fst D → LisD D' L D (f.val D)

/-- **One function to the lists along every well-order is equivalent to ACA₀**, in every model of RCA₀. -/
theorem lisF_iff : LisF 𝔐 ↔ SigmaCA 𝔐 := by
  constructor
  · refine fun H => minFun_iff.mp fun D' L w => ?_
    obtain ⟨F, f, hf⟩ := H D' L w
    obtain ⟨K, k, hk⟩ := uniformize (𝔐 := 𝔐) (R := fun D y => ∃ s, f.val D = s ∧ ent s 0 = y) (Sig1.mk (R := fun v s => f.val (v 0) = s ∧ ent s 0 = v 1) (by bdd [f.graph, Fn0.ent])) fun D => ⟨_, _, rfl, rfl⟩
    refine ⟨K, k, fun D n0 ⟨c, hc⟩ => ?_⟩
    obtain ⟨d, hd, -⟩ := min_ex w n0 hc
    obtain ⟨i, hi, -⟩ := (hf D n0 d).mpr hd
    obtain ⟨_, rfl, e⟩ := hk D
    exact (hf D n0 _).mp ⟨0, zero_le.trans_lt hi, e⟩
  · intro A D' L w
    have l := w.toLin
    have hL := (names_lin l).graph
    have sM : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => MinD D' L (v 0) (v 1) := .and (sig_copD l (.var 0) (.var 1)) (all_sig0 A (R := fun (v : Fin 2 → 𝔐.N) c' => CopD D' L (v 0) c' → (∀ p, p < fst (v 0) → ¬ Less (NmL L) (ent (v 1) p) (ent c' p)) → c' = v 1) (by bdd [sig_copD l, Fn0.less hL, Fn0.ent, Fn0.fst]))
    have sE := all_sig0 A (R := fun (v : Fin 2 → 𝔐.N) d => MinD D' L (v 0) d → ∃ i, i < len (v 1) ∧ ent (v 1) i = d) (by bdd [sM.app2, Fn0.len, Fn0.ent])
    obtain ⟨F, f, hf⟩ := uniformize (𝔐 := 𝔐) (R := fun D s => 0 < fst D → (∀ i, i < len s → MinD D' L D (ent s i)) ∧ ∀ d, MinD D' L D d → ∃ i, i < len s ∧ ent s i = d)
      (Sig0.sig1 (.imp (Fn0.ltF (.const 0) (.fst (.var 0))) (.and (by bdd [sM.app2, Fn0.len, Fn0.ent]) sE))) fun D => by
        by_cases n0 : 0 < fst D
        · obtain ⟨b, B⟩ := bnd_ex (fst D)
          obtain ⟨s, -, -, h⟩ := min_list l w.good n0 B
          exact ⟨s, fun _ => ⟨fun i hi => (h _).mp ⟨i, hi, rfl⟩, fun d hd => (h d).mpr hd⟩⟩
        · exact ⟨0, fun h => absurd h n0⟩
    exact ⟨F, f, fun D n0 d => ⟨fun ⟨i, hi, e⟩ => e ▸ (hf D n0).1 i hi, (hf D n0).2 d⟩⟩

end LogicUnity.CrossRepo.WeakBase.Mif
#print axioms LogicUnity.CrossRepo.WeakBase.Mif.idx_fun
#print axioms LogicUnity.CrossRepo.WeakBase.Mif.om_list
#print axioms LogicUnity.CrossRepo.WeakBase.Mif.lisF_iff
