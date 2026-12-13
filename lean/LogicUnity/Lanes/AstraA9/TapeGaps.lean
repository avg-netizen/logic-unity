import LogicUnity.Lanes.AstraA9.TapeReplay
import LogicUnity.Lanes.AstraA8.FiveFrontier

namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy
variable {P Q H B : Pat} {r : R} {x y z i j k n m : ℕ} {S : ℕ → Prop}

/-- The copied interval starts at i. No supported old level ends in
the moving band, and all later links start strictly after i. -/
def Clear (x i : ℕ) (S : ℕ → Prop) (P : Pat) :=
  (∀ u v w, Live P (.level u v w) → S w → w<x ∨ i≤w) ∧
  (∀ h b, Live P (.link h b) → i<b → i<h)

def Dry (x i : ℕ) (B : Pat) :=
  ∀ r∈B, suitable r.1=true → gapHi r<x ∨ i≤gapHi r

theorem Clear.next (d : Clear x i S P) (_l : Line P r) (len : i≤P.length)
    (hi : i<gate r) : Clear x i S (P++[r]) := by
  constructor
  · intro u v w t s
    rcases t.last with ⟨_,eq⟩|⟨t,_⟩
    · change P.length+1=w at eq; omega
    exact d.1 _ _ _ t s
  · intro h b t lt
    rcases t.last with ⟨g,_⟩|⟨t,_⟩
    · cases g; exact hi
    exact d.2 _ _ t lt

theorem Clear.dry (d : Clear x i S P) (p : Book P) (b : Book (P++B))
    (len : i≤P.length) (hi : High (i+1) B) (s : Supports S B) : Dry x i B := by
  induction B using List.reverseRecOn with
  | nil => simp [Dry]
  | append_singleton B r ih =>
    rw [←List.append_assoc] at b
    have ⟨q,l⟩ := b.unsnoc (by have := p.size; simp; omega)
    have g := High.app.mp hi
    have h : i<gate r := g.2 _ (by simp)
    have s' : Supports S B := fun u m=>s _ (by simp [m])
    have a : Clear x i S (P++B) := by
      have g' := g.1
      clear ih s g h hi b l s' r
      induction B using List.reverseRecOn with
      | nil => simpa
      | append_singleton B t ih =>
        rw [←List.append_assoc] at q ⊢
        have ⟨q,l⟩ := q.unsnoc (by have := p.size; simp; omega)
        exact (ih q (High.app.mp g').1).next l (by simp; omega)
          ((High.app.mp g').2 _ (by simp))
    intro t m su
    rcases List.mem_append.mp m with m|m
    · exact ih q g.1 s' _ m su
    obtain rfl := List.mem_singleton.mp m
    have sr := s t (by simp)
    cases l with
    | @root u v w k _ l => exact a.1 u v w l (sr w (by simp [w5]))
    | sealRow _ _ _ v => exact .inr (a.2 _ _ v h).le
    | _ => simp [w4,w6,face,suitable] at su

theorem Dry.finish (d : Dry x i (span P i j)) (v : Valid (P++[r])) (s : Stable P)
    (a : r.1.headD 0=x) (lo : cutLo r=i) (hi : cutHi r=j)
    (cp : copied (P++[r])=some Q) : M (P++[r])=some Q := by
  apply AstraA8.Five.scheduled v s cp
  intro t m su mv
  rw [spanRows,lo,hi] at m
  obtain ⟨u,w⟩ := mv
  rw [a] at u
  rw [lo] at w
  have := d _ m su
  omega

end LogicUnity.Lanes.AstraA9.Tape
