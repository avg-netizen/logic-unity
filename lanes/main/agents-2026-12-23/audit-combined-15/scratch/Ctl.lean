import LogicUnity.CrossRepo.RoadWeakBaseOmcSen
/-! Second reading of `RoadWeakBaseOmc*`: controls. -/
universe u
namespace LogicUnity.CrossRepo.WeakBase.Omc.Ctl
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Omc
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0
set_option autoImplicit false

/-- 1. In one world: g keeps all patterns iff the image of each closed tuple is a copy of it. `CopM` speaks of the relations, not of data. -/
theorem keepM_cop {D L : Set 𝔐.N} (l : Lin D L) (g : 𝔐.N → 𝔐.N) : KeepM D L D L g ↔ ∀ y c, ClosedM D L y → IsSeq c → len c = len y → (∀ p, p < len y → ent c p = g (ent y p)) → CopM D L y c := by
  constructor
  · intro K y c hy c1 c2 c3
    obtain ⟨P, d⟩ := datM_ex l hy.1.tup.dom
    obtain ⟨a, b⟩ := K y P c hy d c1 c2 c3
    exact (datM_iff d a).mp b
  · intro K y P c hy d c1 c2 c3
    have k := K y c hy c1 c2 c3
    have t : Tup (Pw (FD D) (FL L)) (LexL (FL L)) (len c) c := c2.symm ▸ k.cop.tup
    exact ⟨t, (datM_iff d t).mpr k⟩

/-- 2. The missing half of `two_closed`: for ξ ↦ β + ξ too an increasing tuple with the datum of a closed tuple is closed. -/
theorem two_closedB {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') {B B' y c P : 𝔐.N} (hB' : B' ∈ Pw D' L') (hy : ClosedB D L B y) (d : DatB D L B P y)
    (hc : Tup (Pw D' L') (LexL L') (len c) c) (d' : DatB D' L' B' P c) : ClosedB D' L' B' c := by
  have e : len c = len y := (pair_inj (d'.1.symm.trans d.1)).1
  have F (f : 𝔐.N) : FctB D L B y f ↔ FctB D' L' B' c f := (d.2.2 f).symm.trans (d'.2.2 f)
  have y0 : ClosedB D L 0 y := ⟨hy.tup, hy.zero, hy.stop, fun z hz q hq e => ⟨q, hq, (add0_eq l hz.1 (hy.tup.dom q hq).1 e).symm⟩⟩
  obtain ⟨Q, k⟩ := datB_ex l pw_nil hy.tup.dom
  obtain ⟨R, r1, r2, r3⟩ := two_zero l l' y0 k hc (dat_zero l l' hy.tup hc e F k)
  have c0 := cls_two l l' r1 hc.seq e r3 (fun p hp => hc.dom p (e.symm ▸ hp)) y0
  refine ⟨hc, c0.zero, c0.stop, fun z hz q hq a => ?_⟩
  have hq' : q < len y := e ▸ hq
  have v := (fct_val hq').mp ((F _).mpr ((fct_val hq).mpr ⟨z, hz, a⟩))
  obtain ⟨z0, h0, a0⟩ := v
  obtain ⟨r, hr, rfl⟩ := hy.pre z0 h0 q hq' a0
  have b := (fct_map (e.symm ▸ hr) hq).mp ((F _).mp ((fct_map hr hq').mpr a0))
  exact ⟨r, e.symm ▸ hr, add_canc l' hB' (hc.dom r (e.symm ▸ hr)).1 hz.1 b a⟩

/-- 3. So a function that keeps all patterns for ξ ↦ β + ξ sends closed tuples to closed tuples, and β′ is a name. -/
theorem keepB_closed {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') {B B' : 𝔐.N} (hB : B ∈ Pw D L) {G : Set 𝔐.N} (g : IsFun G) (K : KeepB D L B D' L' B' g.val) :
    B' ∈ Pw D' L' ∧ ∀ y c, ClosedB D L B y → IsSeq c → len c = len y → (∀ p, p < len y → ent c p = g.val (ent y p)) → ClosedB D' L' B' c := by
  obtain ⟨F, σ, I, -, b⟩ := (rec_add l l' hB g).mp K
  have hB' : B' ∈ Pw D' L' := PI.pw (ap_PI l l' I) b hB fun i hi => by
    obtain ⟨hu, e⟩ := b.2.2.2 i (b.2.2.1 ▸ hi); rw [← e]; exact I.dom _ hu
  refine ⟨hB', fun y c hy c1 c2 c3 => ?_⟩
  obtain ⟨P, d⟩ := datB_ex l hB hy.tup.dom
  obtain ⟨a, d'⟩ := K y P c hy d c1 c2 c3
  exact two_closedB l l' hB' hy d a d'

/-- 4. `MinAtM` is `MinAtB` over ω + Y with fewer closed tuples and fewer copies. -/
theorem minAtM_of {D L : Set 𝔐.N} (H : Hnd.MinAtB (FD D) (FL L) 0) : MinAtM D L := fun y hy C hC ne sub => H y hy.1 C hC ne fun c h => (sub c h).cop

#print axioms keepM_cop
#print axioms two_closedB
#print axioms keepB_closed
#print axioms minAtM_of
#print axioms sup_ex
#print axioms all_mul
#print axioms cmp_all
#print axioms occ_all
#print axioms minM_iff
#print axioms minM_fix
#print axioms rec_mul
#print axioms rec_add
#print axioms supM_prv
#print axioms leaM_prv
#print axioms cmpM_prv
#print axioms occM_prv
#print axioms cmpPM_prv
#print axioms cmpAll_prv
#print axioms occAll_prv
#print axioms belM_prv
#print axioms minM_prv
#print axioms minMN_prv
#print axioms recM_prv
#print axioms recB_prv
end LogicUnity.CrossRepo.WeakBase.Omc.Ctl
