import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpMap
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContTab

/-!
# Do the maps of a level carry information of their own?

A level L with maps is compared with a level L₀ on the same worlds and points: its patterns without the maps (`Part`). `ordOf L` is order alone on the worlds of L.

* `Forced u v q c`: some finite pattern of L₀ around the copy c of q makes q true: whenever this pattern has a copy in the same world, q has a copy at the same places.
* `Own u v`, **condition 1**: some copy of a pattern of L in the world v is not forced. In words: what the maps say does not follow from any finite pattern without maps.
* `News u v`, **condition 2**: some point of a least copy of L in v is not a point of a least copy of L₀. In words: with the maps more points have a name.

What the conditions give:
* `News.own`: condition 2 implies condition 1, if L₀ has least copies.
* `least_of_forced`: without condition 1 each least copy of L consists of points of a least copy of L₀.
* `carries_of_forced`: if all copies are forced, also from one world to another, then every map that keeps the copies of L₀ keeps the copies of L.

The conditions are proposals. No definition of the library is changed.
-/

namespace LogicUnity.CrossRepo.MainBenchCtt
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false

universe a b c d

/-- L₀ is a calculus on the worlds and points of L: the patterns without maps. -/
structure Part (L₀ : Level.{c, d}) (L : Level.{a, b}) where
  world : L.World → L₀.World
  pt : ∀ v, L.Pt v ≃o L₀.Pt (world v)

/-- Order alone on the worlds of L: the pattern n is an increasing tuple with n points. -/
abbrev ordOf (L : Level.{a, b}) : Level.{a, b} where
  Pat := ℕ
  size n := n
  size_comp := Computable.id
  World := L.World
  Pt := L.Pt
  Copy _ _ x := StrictMono x
  Emb _ _ g := StrictMono g

/-- Every level lies over order alone. -/
def ordPart (L : Level.{a, b}) : Part (ordOf L) L := ⟨id, fun _ => OrderIso.refl _⟩

/-- The points with a name: the points of the least copies. -/
def Named (L : Level.{a, b}) (v : L.World) : Set (L.Pt v) := {x | ∃ p c, L.LeastCopy p v c ∧ ∃ i, c i = x}

section
variable {L₀ : Level.{c, d}} {L : Level.{a, b}} (u : Part L₀ L)

/-- The tuple c is part of a copy e, at the places s, of a pattern p of L₀, and in the world v each copy of p has a copy of q at these places. -/
def Forced (v : L.World) (q : L.Pat) (c : Fin (L.size q) → L.Pt v) : Prop :=
  ∃ (p : L₀.Pat) (e : Fin (L₀.size p) → L₀.Pt (u.world v)) (s : Fin (L.size q) → Fin (L₀.size p)), L₀.Copy p (u.world v) e ∧ u.pt v ∘ c = e ∘ s ∧
    ∀ e', L₀.Copy p (u.world v) e' → L.Copy q v ((u.pt v).symm ∘ e' ∘ s)

/-- **Condition 1**: in the world v some copy is not forced by a finite pattern without maps. -/
def Own (v : L.World) : Prop := ∃ q c, L.Copy q v c ∧ ¬ Forced u v q c

/-- **Condition 2**: in the world v the level names a point that has no name without the maps. -/
def News (v : L.World) : Prop := ∃ x ∈ Named L v, u.pt v x ∉ Named L₀ (u.world v)

variable {u}

/-- A forced least copy consists of points of a least copy without maps. -/
theorem least_of_forced {v : L.World} (h₀ : L₀.Least (u.world v)) {q : L.Pat} {c : Fin (L.size q) → L.Pt v} (hc : L.LeastCopy q v c) (F : Forced u v q c) :
    ∀ i, u.pt v (c i) ∈ Named L₀ (u.world v) := by
  obtain ⟨p, e, s, he, ec, H⟩ := F
  obtain ⟨e₀, l₀⟩ := h₀ p ⟨e, he⟩
  intro i
  refine ⟨p, e₀, l₀, s i, le_antisymm ((l₀.2 e he (s i)).trans (congrFun ec i).ge) ?_⟩
  have := (u.pt v).monotone (hc.2 _ (H e₀ l₀.1) i)
  simpa using this

/-- **New names are information of their own.** -/
theorem News.own {v : L.World} (h₀ : L₀.Least (u.world v)) (h : News u v) : Own u v := by
  obtain ⟨_, ⟨q, c, hc, i, rfl⟩, n⟩ := h
  exact ⟨q, c, hc.1, fun F => n (least_of_forced h₀ hc F i)⟩

/-- Without condition 1 the names are those of the level without maps. -/
theorem named_of_not_own {v : L.World} (h₀ : L₀.Least (u.world v)) (h : ¬ Own u v) : ∀ x ∈ Named L v, u.pt v x ∈ Named L₀ (u.world v) :=
  fun x hx => by_contra fun n => h (News.own h₀ ⟨x, hx, n⟩)

variable (u) in
/-- Forced also from the world v to every other world. -/
def ForcedAll (v : L.World) (q : L.Pat) (c : Fin (L.size q) → L.Pt v) : Prop :=
  ∃ (p : L₀.Pat) (e : Fin (L₀.size p) → L₀.Pt (u.world v)) (s : Fin (L.size q) → Fin (L₀.size p)), L₀.Copy p (u.world v) e ∧ u.pt v ∘ c = e ∘ s ∧
    ∀ v' e', L₀.Copy p (u.world v') e' → L.Copy q v' ((u.pt v').symm ∘ e' ∘ s)

theorem ForcedAll.forced {v : L.World} {q : L.Pat} {c : Fin (L.size q) → L.Pt v} (h : ForcedAll u v q c) : Forced u v q c := by
  obtain ⟨p, e, s, h1, h2, h3⟩ := h
  exact ⟨p, e, s, h1, h2, h3 v⟩

/-- **If everything is forced, the maps give no condition on embeddings**: a map that keeps the copies without maps keeps all copies. -/
theorem carries_of_forced {v v' : L.World} (H : ∀ q c, L.Copy q v c → ForcedAll u v q c) (g : L.Pt v → L.Pt v')
    (hg : L₀.Carries (u.world v) (u.world v') fun x => u.pt v' (g ((u.pt v).symm x))) : L.Carries v v' g := by
  intro q c hc
  obtain ⟨p, e, s, he, ec, K⟩ := H q c hc
  have := K v' _ (hg p e he)
  refine (iff_of_eq (congrArg (L.Copy q v') (funext fun i => ?_))).mp this
  have k : e (s i) = u.pt v (c i) := (congrFun ec i).symm
  simp [k]

end

/-- The names of order alone lie in the beginning: if x 0 < x 1 < … are points, then a named point is below one of them. -/
theorem named_ord {L : Level.{a, b}} {v : L.World} {x : ℕ → L.Pt v} (hx : StrictMono x) {y : L.Pt v} (hy : y ∈ Named (ordOf L) v) : ∃ n, y ≤ x n := by
  obtain ⟨n, c, hc, i, rfl⟩ := hy
  exact ⟨i.val, hc.2 (fun j : Fin n => x j.val) (hx.comp Fin.val_strictMono) i⟩

/-- Order alone has least copies along well-orders. -/
theorem ord_least {L : Level.{a, b}} {v : L.World} [WellFoundedLT (L.Pt v)] : (ordOf L).Least v := by
  intro (n : ℕ) hn
  obtain ⟨c, hc⟩ := hn
  let I : InitialSeg ((· < ·) : Fin n → Fin n → Prop) ((· < ·) : L.Pt v → L.Pt v → Prop) := (OrderEmbedding.ofStrictMono c hc).ltEmbedding.collapse
  refine ⟨I, fun a b l => I.map_rel_iff.mpr l, fun d hd i => ?_⟩
  have hd : StrictMono d := hd
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_contra k
    obtain ⟨j, e⟩ := I.mem_range_of_rel (not_le.mp k)
    have l : j < i := I.map_rel_iff.mp (by rw [e]; exact not_le.mp k)
    exact absurd (ih j l) (not_le.mpr (by change d j < I j; rw [e]; exact hd l))

end LogicUnity.CrossRepo.MainBenchCtt
