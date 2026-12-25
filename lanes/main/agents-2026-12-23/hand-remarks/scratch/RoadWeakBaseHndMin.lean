import LogicUnity.CrossRepo.RoadWeakBaseCltMin

/-!
# WEAK BASE: minimal elements of sets of copies, for a fixed number of places

`min_iff`: "every nonempty set of copies of one closed pattern along a well-order has a minimal element", for all patterns together, is BΣ⁰₂.

* **`min_fix`**: for each standard number n this holds in every model of RCA₀ for all closed patterns with n places. The induction on n is outside of the model.

So the number of places has to be standard, not the pattern. The proof goes through the places: at a place of a seed or a mark take the copies in C with the least value. This is again a set of the model, and after n steps all seeds and marks are fixed.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Hnd
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Minimal elements in all nonempty sets of copies of the pattern D along (D', L). -/
def MinAt (D' L : Set 𝔐.N) (D : 𝔐.N) : Prop := ∀ C : Set 𝔐.N, C ∈ 𝔐.sets → (∃ c, c ∈ C) → (∀ c, c ∈ C → CopD D' L D c) →
  ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < fst D → ¬ Less (NmL L) (ent c p) (ent c' p)) → c' = c

/-- **Minimal elements for each standard number of places.** -/
theorem min_fix (n : ℕ) {D' L : Set 𝔐.N} (w : WO D' L) {D : 𝔐.N} (A : AxD D) (hn : fst D = (n : 𝔐.N)) : MinAt D' L D := by
  intro C hC ne sub
  have l := w.toLin
  have o := names_lin l
  -- after k steps
  have step : ∀ k : ℕ, k ≤ n → ∃ E : Set 𝔐.N, E ∈ 𝔐.sets ∧ (∃ c, c ∈ E) ∧ (∀ c, c ∈ E → c ∈ C) ∧ ∀ c, c ∈ E → ∀ c', c' ∈ C → (∀ p, p < fst D → ¬ Less (NmL L) (ent c p) (ent c' p)) →
      c' ∈ E ∧ ∀ p, p < (k : 𝔐.N) → (IsSd (ent c' p) ∨ IsM (ent c' p)) → ent c' p = ent c p := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨C, hC, ne, fun _ h => h, fun c _ c' h' _ => ⟨h', fun p hp => absurd (Nat.cast_zero (R := 𝔐.N) ▸ hp) (not_lt_zero p)⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨E, hE, ⟨c₀, h₀⟩, E1, E2⟩ := ih (Nat.le_of_succ_le hk)
      have hp : (k : 𝔐.N) < fst D := by
        rw [hn]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [Nat.cast_add, Nat.cast_succ]; exact (lt_succ_self _).trans_le le_self_add
      have cp {c : 𝔐.N} (h : c ∈ E) := sub c (E1 c h)
      have dm {c : 𝔐.N} (h : c ∈ E) := (cp h).1.dom _ hp
      -- the values at the place k are the least ones on a part of E
      suffices H : ∃ E' : Set 𝔐.N, E' ∈ 𝔐.sets ∧ (∃ c, c ∈ E') ∧ (∀ c, c ∈ E' → c ∈ E) ∧ ∀ c, c ∈ E' → ∀ c', c' ∈ E → ¬ Less (NmL L) (ent c k) (ent c' k) → c' ∈ E' ∧ ((IsSd (ent c' k) ∨ IsM (ent c' k)) → ent c' k = ent c k) by
        obtain ⟨E', a1, a2, a3, a4⟩ := H
        refine ⟨E', a1, a2, fun c h => E1 c (a3 c h), fun c h c' h' le => ?_⟩
        obtain ⟨b1, b2⟩ := E2 c (a3 c h) c' h' le
        obtain ⟨b3, b4⟩ := a4 c h c' b1 (le _ hp)
        refine ⟨b3, fun p hp => ?_⟩
        rw [Nat.cast_succ] at hp
        rcases (lt_succ _ _).mp hp with q | rfl
        exacts [b2 p q, b4]
      by_cases s : Sdp (datR D) (k : 𝔐.N)
      · have sd {c : 𝔐.N} (h : c ∈ E) := (cp h).seed l hp s (A.2.one _ hp)
        obtain ⟨x, h1, h2⟩ := w.min_val (S := fun c => c ∈ E) (by bdd) (g := fun c => sv (ent c (k : 𝔐.N))) (.sv (.ent (.var 0) (.const _))) (fun c h => by obtain ⟨t, ht, q⟩ := sd h; rw [q.sv]; exact ht) h₀
        obtain ⟨t, ht, q⟩ := sd h1
        refine ⟨{c | c ∈ E ∧ sv (ent c (k : 𝔐.N)) = t}, set0 (by bdd [Fn0.sv, Fn0.ent]), ⟨x, h1, q.sv⟩, fun c h => h.1, fun c ⟨h, e⟩ c' h' le => ?_⟩
        obtain ⟨u, hu, r⟩ := sd h; obtain ⟨u', hu', r'⟩ := sd h'
        obtain rfl : u = t := r.sv.symm.trans e
        have a1 := h2 c' h'
        rw [q.sv, r'.sv] at a1
        rw [seedAt_lt r r'] at le
        obtain rfl : u' = u := by rcases l.tot _ _ hu' hu with z | z | z; exacts [absurd z a1, z, absurd z le]
        exact ⟨⟨h', r'.sv⟩, fun _ => nm_one (dm h') (dm h) r'.1 r.1 (r'.2.1.trans r.2.1.symm) (by rw [eq_nil (nm_exp (dm h') r'.1).1 r'.2.2, eq_nil (nm_exp (dm h) r.1).1 r.2.2])⟩
      by_cases mm : (datR D).M (k : 𝔐.N)
      · have mk {c : 𝔐.N} (h : c ∈ E) : ∃ j, Mrk j (ent c (k : 𝔐.N)) := by obtain ⟨j, -, h⟩ := ((cp h).2.mark _ hp).mp mm; exact ⟨j, h⟩
        obtain ⟨j₀, q₀⟩ := mk h₀
        obtain ⟨j, ⟨x, h1, q⟩, h3⟩ := sig_least (P := fun j => ∃ c, c ∈ E ∧ Mrk j (ent c (k : 𝔐.N))) (Sig1.mk (R := fun v c => c ∈ E ∧ Mrk (v 0) (ent c (k : 𝔐.N))) (by bdd [Fn0.mrk, Fn0.ent])) ⟨c₀, h₀, q₀⟩
        refine ⟨{c | c ∈ E ∧ Mrk j (ent c (k : 𝔐.N))}, set0 (by bdd [Fn0.mrk, Fn0.ent]), ⟨x, h1, q⟩, fun c h => h.1, fun c ⟨h, r⟩ c' h' le => ?_⟩
        obtain ⟨i, r'⟩ := mk h'
        rw [mrk_lt r r'] at le
        obtain rfl : i = j := le_antisymm (not_lt.mp le) (not_lt.mp fun z => h3 i z ⟨c', h', r'⟩)
        exact ⟨⟨h', r'⟩, fun _ => mrk_uniq (dm h') (dm h) r' r⟩
      · refine ⟨E, hE, ⟨c₀, h₀⟩, fun _ h => h, fun c h c' h' _ => ⟨h', fun z => absurd z ?_⟩⟩
        rintro (⟨t, -, z⟩ | z)
        · exact s ((cp h').sdp hp z (A.2.one _ hp))
        · exact mm (((cp h').2.mark _ hp).mpr z)
  obtain ⟨E, -, ⟨c, h⟩, E1, E2⟩ := step n le_rfl
  refine ⟨c, E1 c h, fun c' h' le => ?_⟩
  exact cop_eq l A (sub c' h') (sub c (E1 c h)) fun p hp => (E2 c h c' h' le).2 p (hn ▸ hp)

end LogicUnity.CrossRepo.WeakBase.Hnd
#print axioms LogicUnity.CrossRepo.WeakBase.Hnd.min_fix
