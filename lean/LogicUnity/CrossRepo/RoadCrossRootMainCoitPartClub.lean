import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartIterate
import LogicUnity.CrossRepo.SubtleSplitClub

/-!
# Structures on a regular cardinal whose sets are decided by the club filter

`Decided` lists what is asked of a family of relations on the ordinals below a regular uncountable θ:
closure under Boolean operations, change of variables and projections; every section contains a club or is
disjoint from one; the set of parameters for which a section contains a club is again in the family.
`Decided.measured`: with the functions whose graph is in the family this is a structure with a measure in
the sense of `Measured`. Normality comes from Fodor's lemma, definable choice from the least element,
`Common` from the closure of clubs under countable intersections.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Set
open RnKunenCoiterationFodor (Pt IsStationary fodor_pressing_down isClub_iInter)
open SubtleOmega (clubOn clubNormal univ_stationary isClub_tail)

set_option autoImplicit false

universe u

variable {θ : Cardinal.{u}}

/-- The club filter. -/
abbrev club (r : θ.IsRegular) (h : ℵ₀ < θ) : Filter (Pt θ) := clubOn r h Set.univ

theorem mem_club {r : θ.IsRegular} {h : ℵ₀ < θ} {T : Set (Pt θ)} :
    T ∈ club r h ↔ ∃ C : Set (Pt θ), IsClub C ∧ C ⊆ T := by
  simp [SubtleOmega.mem_clubOn]

theorem club_neBot (r : θ.IsRegular) (h : ℵ₀ < θ) : (club r h).NeBot :=
  (clubNormal r h (univ_stationary h)).proper

theorem club_common (r : θ.IsRegular) (h : ℵ₀ < θ) : Common (club r h) := by
  intro H hH
  have := club_neBot r h
  have m : (⋂ n, H n) ∈ club r h := (clubNormal r h (univ_stationary h)).countable H hH
  exact Filter.nonempty_of_mem m

/-- A family of relations that the club filter decides. -/
structure Decided (r : θ.IsRegular) (h : ℵ₀ < θ) where
  rel : ∀ n : ℕ, Set (Set (Fin n → Pt θ))
  lt : ∀ {n : ℕ} (i j : Fin n), {s | s i < s j} ∈ rel n
  compl : ∀ {n : ℕ} {R : Set (Fin n → Pt θ)}, R ∈ rel n → Rᶜ ∈ rel n
  inter : ∀ {n : ℕ} {R S : Set (Fin n → Pt θ)}, R ∈ rel n → S ∈ rel n → R ∩ S ∈ rel n
  vars : ∀ {n m : ℕ} {R : Set (Fin m → Pt θ)} (σ : Fin m → Fin n), R ∈ rel m → {s | s ∘ σ ∈ R} ∈ rel n
  ex : ∀ {n : ℕ} {R : Set (Fin (n+1) → Pt θ)}, R ∈ rel (n+1) → {s | ∃ x, sn s x ∈ R} ∈ rel n
  decide : ∀ {n : ℕ} {R : Set (Fin (n+1) → Pt θ)}, R ∈ rel (n+1) → ∀ s : Fin n → Pt θ,
    {x | sn s x ∈ R} ∈ club r h ∨ {x | sn s x ∈ R}ᶜ ∈ club r h
  amen : ∀ {n : ℕ} {R : Set (Fin (n+1) → Pt θ)}, R ∈ rel (n+1) →
    {s | {x | sn s x ∈ R} ∈ club r h} ∈ rel n

namespace Decided
variable {r : θ.IsRegular} {h : ℵ₀ < θ} (M : Decided r h) {n m : ℕ}

theorem union {R S : Set (Fin n → Pt θ)} (hR : R ∈ M.rel n) (hS : S ∈ M.rel n) : R ∪ S ∈ M.rel n := by
  have := M.compl (M.inter (M.compl hR) (M.compl hS))
  rwa [compl_inter, compl_compl, compl_compl] at this

theorem eq (i j : Fin n) : {s : Fin n → Pt θ | s i = s j} ∈ M.rel n := by
  have := M.inter (M.compl (M.lt i j)) (M.compl (M.lt j i))
  convert this using 1
  ext s
  simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, not_lt]
  exact ⟨fun e => ⟨e.ge, e.le⟩, fun h => le_antisymm h.2 h.1⟩

theorem rel_nonempty : ∀ n, (M.rel n).Nonempty
  | 0 => ⟨_, M.ex (M.lt 0 0)⟩
  | _+1 => ⟨_, M.lt 0 0⟩

theorem univ_mem (n : ℕ) : Set.univ ∈ M.rel n := by
  obtain ⟨R, h⟩ := M.rel_nonempty n
  simpa using M.union h (M.compl h)

theorem all {k : ℕ} (R : Fin k → Set (Fin n → Pt θ)) (hR : ∀ i, R i ∈ M.rel n) :
    {s | ∀ i, s ∈ R i} ∈ M.rel n := by
  induction k with
  | zero => simpa using M.univ_mem n
  | succ k ih =>
    have := M.inter (ih (fun i => R i.castSucc) fun i => hR _) (hR (Fin.last k))
    convert this using 1
    ext s
    simp [Fin.forall_fin_succ']

theorem exs : ∀ (m : ℕ) {R : Set (Fin (n+m) → Pt θ)}, R ∈ M.rel (n+m) →
    {s : Fin n → Pt θ | ∃ y : Fin m → Pt θ, Fin.append s y ∈ R} ∈ M.rel n
  | 0, R, hR => by
    have e : {s : Fin n → Pt θ | ∃ y : Fin 0 → Pt θ, Fin.append s y ∈ R} = (R : Set (Fin n → Pt θ)) := by
      ext s
      constructor
      · rintro ⟨y, hy⟩
        rwa [Fin.append_right_nil _ _ rfl] at hy
      · intro hs
        refine ⟨Fin.elim0, ?_⟩
        rwa [Fin.append_right_nil _ _ rfl]
    rw [e]; exact hR
  | m+1, R, hR => by
    have := exs m (M.ex (n := n+m) hR)
    convert this using 1
    ext s
    have e (y : Fin m → Pt θ) (x : Pt θ) : Fin.append s (sn y x) = sn (Fin.append s y) x := by
      exact Fin.append_snoc s y x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ Fin.castSucc, y (Fin.last m), ?_⟩
      rw [← e]
      have : sn (y ∘ Fin.castSucc) (y (Fin.last m)) = y := sn_comp y id
      rwa [this]
    · rintro ⟨y, x, hy⟩
      exact ⟨sn y x, by rw [e]; exact hy⟩

/-- Functions with a graph in the family. -/
def fn (n : ℕ) : Set ((Fin n → Pt θ) → Pt θ) :=
  {f | {t : Fin (n+1) → Pt θ | t (Fin.last n) = f (t ∘ Fin.castSucc)} ∈ M.rel (n+1)}

theorem coord (i : Fin n) : (fun s : Fin n → Pt θ => s i) ∈ M.fn n := M.eq (Fin.last n) i.castSucc

theorem graph {f : (Fin n → Pt θ) → Pt θ} (hf : f ∈ M.fn n) (σ : Fin n → Fin m) (j : Fin m) :
    {t : Fin m → Pt θ | t j = f (t ∘ σ)} ∈ M.rel m := by
  have := M.vars (Fin.lastCases j σ : Fin (n+1) → Fin m) hf
  convert this using 1
  ext t
  have e : (t ∘ (Fin.lastCases j σ : Fin (n+1) → Fin m)) ∘ Fin.castSucc = t ∘ σ := by
    funext k; simp
  simp only [mem_setOf_eq, e]
  simp

theorem fn_vars {f : (Fin n → Pt θ) → Pt θ} (hf : f ∈ M.fn n) (σ : Fin n → Fin m) :
    (fun t : Fin m → Pt θ => f (t ∘ σ)) ∈ M.fn m :=
  M.graph hf (Fin.castSucc ∘ σ) (Fin.last m)

theorem pull {R : Set (Fin m → Pt θ)} {g : Fin m → (Fin n → Pt θ) → Pt θ} (hR : R ∈ M.rel m)
    (hg : ∀ k, g k ∈ M.fn n) : {s | (fun k => g k s) ∈ R} ∈ M.rel n := by
  have := M.exs m (M.inter (M.vars (Fin.natAdd n) hR)
    (M.all (fun k => {t : Fin (n+m) → Pt θ | t (Fin.natAdd n k) = g k (t ∘ Fin.castAdd m)})
      fun k => M.graph (hg k) _ _))
  convert this using 1
  ext s
  have e1 (y : Fin m → Pt θ) : Fin.append s y ∘ Fin.natAdd n = y := by funext k; simp
  have e2 (y : Fin m → Pt θ) : Fin.append s y ∘ Fin.castAdd m = s := by funext k; simp
  constructor
  · intro hs
    refine ⟨fun k => g k s, ?_, fun k => ?_⟩
    · change Fin.append s _ ∘ Fin.natAdd n ∈ R
      rw [e1]; exact hs
    · change Fin.append s _ (Fin.natAdd n k) = g k (Fin.append s _ ∘ Fin.castAdd m)
      rw [e2]; simp
  · rintro ⟨y, hy, k⟩
    change Fin.append s y ∘ Fin.natAdd n ∈ R at hy
    rw [e1] at hy
    have : y = fun k => g k s := by
      funext j
      have := k j
      change Fin.append s y (Fin.natAdd n j) = g j (Fin.append s y ∘ Fin.castAdd m) at this
      rw [e2] at this
      simpa using this
    rwa [this] at hy

theorem comp {f : (Fin m → Pt θ) → Pt θ} {g : Fin m → (Fin n → Pt θ) → Pt θ} (hf : f ∈ M.fn m)
    (hg : ∀ k, g k ∈ M.fn n) : (fun s => f fun k => g k s) ∈ M.fn n := by
  have := M.pull (n := n+1) (g := Fin.lastCases (motive := fun _ => (Fin (n+1) → Pt θ) → Pt θ)
    (fun t => t (Fin.last n)) fun k t => g k (t ∘ Fin.castSucc)) hf (fun k => by
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simpa using M.coord _
      · simpa using M.fn_vars (hg j) Fin.castSucc)
  change {t : Fin (n+1) → Pt θ | t (Fin.last n) = f fun k => g k (t ∘ Fin.castSucc)} ∈ M.rel (n+1)
  convert this using 1
  ext t
  simp only [mem_setOf_eq, Fin.lastCases_last]
  refine iff_of_eq (congrArg (t (Fin.last n) = f ·) ?_)
  funext k
  simp

/-- **Definable choice** by the least element. -/
theorem choice {R : Set (Fin (n+1) → Pt θ)} (hR : R ∈ M.rel (n+1)) :
    ∃ f ∈ M.fn n, ∀ s x, sn s x ∈ R → sn s (f s) ∈ R := by
  classical
  -- the relation, made total
  let Q : Set (Fin (n+1) → Pt θ) := R ∪ {t | t ∘ Fin.castSucc ∈ {s | ∃ x, sn s x ∈ R}ᶜ}
  have hQ : Q ∈ M.rel (n+1) := M.union hR (M.vars Fin.castSucc (M.compl (M.ex hR)))
  have init (s : Fin n → Pt θ) (x : Pt θ) : sn s x ∘ Fin.castSucc = s := by funext k; simp [sn]
  have ne (s : Fin n → Pt θ) : {x | sn s x ∈ Q}.Nonempty := by
    by_cases e : ∃ x, sn s x ∈ R
    · exact e.imp fun x hx => .inl hx
    · refine ⟨RnKunenCoiterationFodor.pt_zero h, .inr ?_⟩
      change sn s _ ∘ Fin.castSucc ∈ {s : Fin n → Pt θ | ∃ x, sn s x ∈ R}ᶜ
      rw [init]; exact e
  let f (s : Fin n → Pt θ) : Pt θ := wellFounded_lt.min _ (ne s)
  have f1 (s) : sn s (f s) ∈ Q := wellFounded_lt.min_mem _ (ne s)
  have f2 (s x) (hx : sn s x ∈ Q) : f s ≤ x := not_lt.mp (wellFounded_lt.not_lt_min {x | sn s x ∈ Q} hx)
  refine ⟨f, ?_, fun s x hx => ?_⟩
  · obtain ⟨L, hL, m⟩ : ∃ L ∈ M.rel (n+2), ∀ (t : Fin (n+1) → Pt θ) (y : Pt θ),
        sn t y ∈ L ↔ sn (t ∘ Fin.castSucc) y ∈ Q ∧ y < t (Fin.last n) := by
      let σ : Fin (n+1) → Fin (n+2) := Fin.lastCases (Fin.last (n+1)) fun k => k.castSucc.castSucc
      refine ⟨_, M.inter (M.vars σ hQ) (M.lt (Fin.last (n+1)) (Fin.last n).castSucc), fun t y => ?_⟩
      have e : sn t y ∘ σ = sn (t ∘ Fin.castSucc) y := by
        funext k
        refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [sn, σ]
      rw [mem_inter_iff, mem_setOf_eq, e]
      simp [sn]
    have := M.inter hQ (M.compl (M.ex hL))
    change {t : Fin (n+1) → Pt θ | t (Fin.last n) = f (t ∘ Fin.castSucc)} ∈ M.rel (n+1)
    convert this using 1
    ext t
    have w : sn (t ∘ Fin.castSucc) (t (Fin.last n)) = t := sn_comp t id
    simp only [mem_inter_iff, mem_compl_iff, mem_setOf_eq, m, not_exists, not_and, not_lt]
    constructor
    · intro e
      refine ⟨?_, fun y hy => by rw [e]; exact f2 _ y hy⟩
      have := f1 (t ∘ Fin.castSucc)
      rwa [← e, w] at this
    · rintro ⟨q, l⟩
      exact le_antisymm (l _ (f1 _)) (f2 _ _ (by rwa [w]))
  · rcases f1 s with e | e
    · exact e
    · change sn s (f s) ∘ Fin.castSucc ∈ {s : Fin n → Pt θ | ∃ x, sn s x ∈ R}ᶜ at e
      rw [init] at e
      exact absurd ⟨x, hx⟩ e

/-- **Normality** with a choice of the constant inside the structure. -/
theorem press {f : (Fin (n+1) → Pt θ) → Pt θ} (hf : f ∈ M.fn (n+1)) : ∃ g ∈ M.fn n, ∀ s : Fin n → Pt θ,
    {x | f (sn s x) < x} ∈ club r h → {x | f (sn s x) = g s} ∈ club r h := by
  -- places: the tuple s, the constant c, the point x
  obtain ⟨E, hE, e⟩ : ∃ E ∈ M.rel (n+2), ∀ (s : Fin n → Pt θ) (c x : Pt θ),
      sn (sn s c) x ∈ E ↔ f (sn s x) = c := by
    let σ : Fin (n+1) → Fin (n+2) := Fin.lastCases (Fin.last (n+1)) fun k => k.castSucc.castSucc
    refine ⟨_, M.graph hf σ (Fin.last n).castSucc, fun s c x => ?_⟩
    have : sn (sn s c) x ∘ σ = sn s x := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [sn, σ]
    rw [mem_setOf_eq, this]
    simp only [sn, Fin.snoc_castSucc, Fin.snoc_last]
    exact eq_comm
  obtain ⟨g, hg, c⟩ := M.choice (M.amen hE)
  refine ⟨g, hg, fun s l => ?_⟩
  suffices ∃ b, {x | f (sn s x) = b} ∈ club r h by
    obtain ⟨b, hb⟩ := this
    have := c s b (by simpa only [mem_setOf_eq, e] using hb)
    simpa only [mem_setOf_eq, e] using this
  obtain ⟨C, hC, sub⟩ := mem_club.mp l
  have st : IsStationary C := fun D hD => by
    have := club_neBot r h
    exact Filter.nonempty_of_mem (Filter.inter_mem (mem_club.mpr ⟨C, hC, subset_rfl⟩)
      (mem_club.mpr ⟨D, hD, subset_rfl⟩) : C ∩ D ∈ club r h)
  obtain ⟨b, hb⟩ := fodor_pressing_down r h st (fun x => f (sn s x)) fun x hx => sub hx
  refine ⟨b, ?_⟩
  have d := M.decide hE (sn s b)
  simp only [e] at d
  refine d.resolve_right fun no => ?_
  obtain ⟨D, hD, sD⟩ := mem_club.mp no
  obtain ⟨x, ⟨-, hx⟩, xD⟩ := hb D hD
  exact sD xD hx

/-- **The structure with the club filter as its measure.** -/
def measured : Measured (Pt θ) where
  fn := M.fn
  rel := M.rel
  D := club r h
  neBot := club_neBot r h
  coord := M.coord
  comp := M.comp
  lt {n f g} hf hg := by
    have := M.pull (R := {t : Fin 2 → Pt θ | t 0 < t 1}) (g := ![f, g]) (M.lt 0 1)
      (by intro k; fin_cases k; exacts [hf, hg])
    simpa using this
  compl := M.compl
  inter := M.inter
  pull := M.pull
  tail a := mem_club.mpr ⟨_, isClub_tail h a, subset_rfl⟩
  decide := M.decide
  amen := M.amen
  press := M.press

theorem measured_choice : M.measured.Choice := M.choice

theorem measured_common : Common M.measured.D := club_common r h

end Decided
end LogicUnity.CrossRepo.MainCoitPart
