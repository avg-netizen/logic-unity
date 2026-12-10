import LogicUnity.Lanes.AstraA2.Prefix

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- A finite sufficient check for completion-stability. -/
def Local (P : Pat) (r : Row × ℕ) : Prop :=
  let hi := r.1.getD r.2 0
  let lo := r.1.getD (r.2-1) 0
  hi ≤ lo ∨ (hi-1 < P.length ∧ fromEnd (P.getD (hi-1) ([],0)).1 3 ≤ lo)

instance (P : Pat) (r : Row × ℕ) : Decidable (Local P r) := by unfold Local; infer_instance

theorem stable_of_local {P : Pat} (test : ∀ r ∈ P, suitable r.1 = true → Local P r) : Stable P := by
  intro tail r hr hs
  let hi := r.1.getD r.2 0
  let lo := r.1.getD (r.2-1) 0
  change ((chainXs (P ++ tail) lo hi hi).drop 1).dropLast = []
  rcases test r hr hs with h | ⟨hidx,hlo⟩
  · rw [chainXs_stop _ (not_lt.mpr h)]
    rfl
  · have get : (P ++ tail).getD (hi-1) ([],0) = P.getD (hi-1) ([],0) := by
      change hi-1 < P.length at hidx
      simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hidx]
    cases e : hi with
    | zero => rfl
    | succ n =>
      rw [chainXs]
      split
      · rw [← e,get,chainXs_stop _ (not_lt.mpr hlo)]; rfl
      · rfl

/-- An ordinal comparison that also extracts rank existence along a descent. -/
def Below (p q : Pat) := ∀ {α : Ordinal.{0}}, HasRankRaw q α → ∃ β ≤ α, HasRankRaw p β

theorem Below.comp {p q r : Pat} (hp : Below p q) (hq : Below q r) : Below p r := by
  intro α hr
  obtain ⟨β,hβ,hq'⟩ := hq hr
  obtain ⟨γ,hγ,hp'⟩ := hp hq'
  exact ⟨γ,hγ.trans hβ,hp'⟩

theorem below_prefix {p q : Pat} (hp : Stable p) (hl : 2 ≤ p.length) (he : p <+: q) : Below p q :=
  fun h => rank_prefix hp hl h he

theorem below_M {p q : Pat} (hc : Raw.case p = .M) (hm : M p = some q) : Below q p := by
  intro α h
  cases h with
  | zero e | del e _ | succ e _ | lim _ _ e _ _ => rw [hc] at e; cases e
  | trans _ e hr => exact ⟨_,le_rfl, Option.some.inj (e.symm.trans hm) ▸ hr⟩

theorem below_E {p q : Pat} (m : ℕ) (hc : Raw.case p = .limit) (he : E p (m+1) = some q) : Below q p := by
  intro α h
  cases h with
  | zero e | del e _ | succ e _ | trans e _ _ => rw [hc] at e; cases e
  | lim f g _ e hr =>
    exact ⟨f m,Ordinal.le_iSup f m, Option.some.inj ((e m).symm.trans he) ▸ hr m⟩

def moves : ℕ → Pat → Option Pat
  | 0,p => some p
  | n+1,p => if Raw.case p = .M then (M p).bind (moves n) else none

theorem below_moves {p q : Pat} {n : ℕ} (hm : moves n p = some q) : Below q p := by
  induction n generalizing p with
  | zero => obtain rfl := Option.some.inj hm; exact fun h => ⟨_,le_rfl,h⟩
  | succ n ih =>
    simp only [moves] at hm
    split at hm
    · next hc =>
        obtain ⟨z,hz,he⟩ := Option.bind_eq_some_iff.mp hm
        exact Below.comp (ih he) (below_M hc hz)
    · contradiction

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.stable_of_local
#print axioms LogicUnity.Lanes.AstraA2.below_moves
