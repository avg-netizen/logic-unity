import LogicUnity.CrossRepo.RoadCrossRootMainBenchCttTab
import LogicUnity.CrossRepo.RoadCrossRootMainBenchCttTrick
/-! Tests of the condition `Own`. -/
namespace LogicUnity.CrossRepo.MainBenchCtt
open LogicUnity.CrossRepo.MainBench (Level)
set_option autoImplicit false
universe a b c d

/-- If all facts of L count as "relations defined from maps", L₀ is L, and no level meets the condition. -/
theorem own_self (L : Level.{a, b}) (v : L.World) : ¬ Own (⟨id, fun _ => OrderIso.refl _⟩ : Part L L) v :=
  fun ⟨q, c, hc, n⟩ => n ⟨q, c, id, hc, rfl, fun _ h => h⟩

/-- Where the patterns without maps have one copy each around the points, everything is forced. -/
theorem own_rigid {L₀ : Level.{c, d}} {L : Level.{a, b}} (u : Part L₀ L) (v : L.World)
    (H : ∀ q c, L.Copy q v c → ∃ (p : L₀.Pat) (e : Fin (L₀.size p) → L₀.Pt (u.world v)) (s : Fin (L.size q) → Fin (L₀.size p)), L₀.Copy p (u.world v) e ∧ u.pt v ∘ c = e ∘ s ∧ ∀ e', L₀.Copy p (u.world v) e' → e' = e) :
    ¬ Own u v := by
  rintro ⟨q, c, hc, n⟩
  obtain ⟨p, e, s, he, ec, U⟩ := H q c hc
  refine n ⟨p, e, s, he, ec, fun e' h' => ?_⟩
  rw [U e' h', ← ec]
  exact (iff_of_eq (congrArg (L.Copy q v) (funext fun i => by simp))).mpr hc

/-- In a finite world nothing meets the condition over order. -/
theorem own_finite (L : Level.{a, b}) (v : L.World) [Fintype (L.Pt v)] : ¬ Own (ordPart L) v := by
  refine own_rigid _ v fun q c _ => ?_
  let f : Fin (Fintype.card (L.Pt v)) ≃o L.Pt v := Fintype.orderIsoFinOfCardEq _ rfl
  refine ⟨(Fintype.card (L.Pt v) : ℕ), f, fun i => f.symm (c i), f.strictMono, funext fun i => (f.apply_symm_apply _).symm, fun (e' : Fin (Fintype.card (L.Pt v)) → L.Pt v) (h : StrictMono e') => ?_⟩
  have b : Function.Bijective e' := (Fintype.bijective_iff_injective_and_card e').mpr ⟨h.injective, by simp⟩
  have : StrictMono.orderIsoOfSurjective e' h b.2 = f := Subsingleton.elim _ _
  exact funext fun i => congrArg (fun k : Fin _ ≃o L.Pt v => k i) this

/-- Constants m, n on ℕ. -/
def cons : Level.{0, 0} where
  Pat := ℕ × ℕ
  size _ := 2
  size_comp := Computable.const 2
  World := Bool
  Pt _ := ℕ
  Copy p _ x := x = ![p.1, p.2]
  Emb _ _ _ := True

/-- The same with one map in each world: the identity in one, the successor in the other. The pattern says that it takes m to n. -/
def twoM : Level.{0, 0} where
  Pat := ℕ × ℕ
  size _ := 2
  size_comp := Computable.const 2
  World := Bool
  Pt _ := ℕ
  Copy p w x := x = ![p.1, p.2] ∧ p.2 = p.1 + w.toNat
  Emb _ _ _ := True

def twoP : Part cons twoM := ⟨id, fun _ => OrderIso.refl _⟩

/-- Every copy is forced in its world, but not from one world to the other, and a map that keeps all copies without maps does not keep the copies with maps. -/
theorem forced_not_all : (∀ w, ¬ Own twoP w) ∧ cons.Carries false true (id : ℕ → ℕ) ∧ ¬ twoM.Carries false true (id : ℕ → ℕ) := by
  refine ⟨fun w => ?_, fun p c h => h, fun h => ?_⟩
  · rintro ⟨q, c, hc, n⟩
    refine n ⟨q, c, id, hc.1, rfl, fun e' h' => ⟨h', hc.2⟩⟩
  · have := (h (0, 0) (![0, 0] : Fin 2 → ℕ) ⟨rfl, rfl⟩).2
    exact absurd this (by decide)

/-- The weaker condition: some copy is not forced from world to world. It follows from `Own`, and `mmp` still fails it. -/
def OwnAll {L₀ : Level.{c, d}} {L : Level.{a, b}} (u : Part L₀ L) (v : L.World) : Prop := ∃ q c, L.Copy q v c ∧ ¬ ForcedAll u v q c
theorem Own.all {L₀ : Level.{c, d}} {L : Level.{a, b}} {u : Part L₀ L} {v : L.World} (h : Own u v) : OwnAll u v := by
  obtain ⟨q, c, hc, n⟩ := h; exact ⟨q, c, hc, fun F => n F.forced⟩
theorem mmp_not_ownAll (α : MainBenchMrp.mmp.{a}.World) : ¬ OwnAll mmpPart α := fun ⟨q, c, hc, n⟩ => n (mmp_forced α q c hc)
theorem twoM_ownAll : OwnAll twoP false := by
  refine ⟨(0, 0), (![0, 0] : Fin 2 → ℕ), ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨p, e, s, he, ec, H⟩
  exact absurd (H true e he).2 (by decide)
end LogicUnity.CrossRepo.MainBenchCtt
open LogicUnity.CrossRepo.MainBenchCtt
#print axioms own_self
#print axioms own_rigid
#print axioms own_finite
#print axioms forced_not_all
#print axioms mmp_not_ownAll
#print axioms twoM_ownAll
#print axioms blk_own
