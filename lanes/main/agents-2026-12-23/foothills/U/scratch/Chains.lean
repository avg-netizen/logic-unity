import LogicUnity.CrossRepo.RoadFoothillsDouble
import LogicUnity.CrossRepo.RoadFoothillBaseJump

/-!
# Chains of points that reach their doubles

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the systems E and I.

* `ends`: over any base with one ternary relation `P`, let `κ` reach everything and let such points exist beyond every point. If a finite pattern
  `E x w` in `P` and `≤₁` ("`w` lies at the end of the stretch behind `x`") holds for all of them with some `w`, then below `κ`, beyond each point, there are
  `≤₁`-chains of every finite length whose members reach their own ends. So such chains cannot count collapses.
* `double_chains`: the case of sums, `E x w` being `x + x = w`.
* `no_double`: over a bare stretch of fixed length `ω ^ s` there is not even one such point below the place `ε₀`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsChains
open Ordinal RoadFoothillBase RoadFoothillBase.Jump
open RoadFoothillsRule (O)

/-- `κ` reaches every later point. -/
def Total (R : O → O → Prop) (κ : O) : Prop := ∀ β, κ ≤ β → R κ β

/-- `n` points between `β` and `κ`, each reaching the later ones and its own end. -/
theorem ends {P : O → O → O → Prop} {R : O → O → Prop} (h : ResP P R) (unb : ∀ β, ∃ μ, β < μ ∧ Total R μ) (E : O → O → Prop)
    (keep : ∀ (z w : Fin 2 → O), Cp P R z w → E (z 0) (z 1) → E (w 0) (w 1)) (has : ∀ μ, Total R μ → ∃ w, μ ≤ w ∧ E μ w)
    {κ : O} (hκ : Total R κ) (n : ℕ) {β : O} (hβ : β < κ) :
    ∃ x e : Fin n → O, StrictMono x ∧ (∀ i, β < x i ∧ x i < κ) ∧ (∀ i j, i ≤ j → R (x i) (x j)) ∧ ∀ i, E (x i) (e i) ∧ R (x i) (e i) := by
  classical
  -- `n` points from `κ` on that reach everything
  have pts : ∀ n : ℕ, ∃ x : Fin n → O, StrictMono x ∧ ∀ i, κ ≤ x i ∧ Total R (x i) := fun n => by
    choose f f1 f2 using unb
    let g : ℕ → O := fun k => Nat.rec κ (fun _ y => f y) k
    have g1 : StrictMono g := strictMono_nat_of_lt_succ fun k => f1 (g k)
    have g2 : ∀ k, Total R (g k) := fun k => by cases k with
      | zero => exact hκ
      | succ k => exact f2 (g k)
    exact ⟨fun i => g i, fun i j l => g1 l, fun i => ⟨g1.monotone (Nat.zero_le i.1), g2 i⟩⟩
  obtain ⟨x, x1, x2⟩ := pts n
  choose e e1 e2 using fun i => has (x i) (x2 i).2
  -- copy the points, their ends and `β`
  let z : Option (Fin n ⊕ Fin n) → O := fun o => o.elim β (Sum.elim x e)
  obtain ⟨b, hb⟩ : ∃ b, ∀ a, z a < b := by
    obtain ⟨a, ha⟩ := Finite.exists_max z
    exact ⟨z a + 1, fun c => (ha c).trans_lt (lt_add_one _)⟩
  have hκb : κ ≤ max κ b := le_max_left _ _
  obtain ⟨w, w1, w2, w3⟩ := ((h κ _).1 (hκ _ hκb)).2 _ z fun a => (hb a).trans_le (le_max_right _ _)
  have wβ : w none = β := w3 none hβ
  refine ⟨fun i => w (some (.inl i)), fun i => w (some (.inr i)), fun i j l => (w1.1 _ _).1 (x1 l), fun i => ⟨?_, w2 _⟩, fun i j l => ?_, fun i => ⟨?_, ?_⟩⟩
  · have := (w1.1 none (some (.inl i))).1 (hβ.trans_le (x2 i).1)
    rwa [wβ] at this
  · exact (w1.2.2 _ _).1 ((x2 i).2 _ (x1.monotone l))
  · let g : Fin 2 → Option (Fin n ⊕ Fin n) := ![some (.inl i), some (.inr i)]
    exact keep (z ∘ g) (w ∘ g) ⟨fun _ _ => w1.1 _ _, fun _ _ _ => w1.2.1 _ _ _, fun _ _ => w1.2.2 _ _⟩ (e2 i)
  · exact (w1.2.2 _ _).1 ((x2 i).2 _ (e1 i))

/-- **Over sums there are chains of every finite length of points that reach their doubles**, below each point that reaches everything. -/
theorem double_chains {R : O → O → Prop} (h : ResP (fun x y z : O => x + y = z) R) (unb : ∀ β, ∃ μ, β < μ ∧ Total R μ)
    {κ : O} (hκ : Total R κ) (n : ℕ) {β : O} (hβ : β < κ) :
    ∃ x : Fin n → O, StrictMono x ∧ (∀ i, β < x i ∧ x i < κ) ∧ (∀ i j, i ≤ j → R (x i) (x j)) ∧ ∀ i, R (x i) (x i + x i) := by
  obtain ⟨x, e, h1, h2, h3, h4⟩ := ends h unb (fun x w => x + x = w) (fun z w k hz => (k.2.1 0 0 1).1 hz) (fun μ _ => ⟨μ + μ, le_self_add, rfl⟩) hκ n hβ
  exact ⟨x, h1, h2, h3, fun i => by have := (h4 i).2; rwa [← (h4 i).1] at this⟩

/-- **Over a bare stretch of fixed length no point below the place reaches its double.** -/
theorem no_double {s : O} {R : O → O → Prop} (hs : s < ε₀) (h : Res (fun x : O => x % ω ^ s) R) {x : O} (x0 : x ≠ 0) (hx : x < ε₀) : ¬ R x (x + x) := fun k => by
  obtain ⟨β, h1, h2⟩ := (RoadFoothillsPlaceMod.place hs h).2 x hx
  exact h2 (RoadFoothillsDouble.double hs h x0 k β h1)

#print axioms double_chains
#print axioms no_double
end LogicUnity.CrossRepo.RoadFoothillsChains
