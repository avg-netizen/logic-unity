import LogicUnity.CrossRepo.RoadCrossRootMainBenchOcc
import LogicUnity.CrossRepo.RoadCrossRootMainBench

/-! Audit 26, part A: levels that pass the test for a reason nobody wants. -/

namespace LogicUnity.CrossRepo.MainBench.Audit26
open LogicUnity.CrossRepo.MainBench

universe a b

/-- For given patterns, worlds and copies there is exactly one choice of embeddings for which `Recover` holds. -/
theorem recover_iff (L : Level.{a, b}) (w w' : L.World) : L.Recover w w' ↔ L.Emb w w' = L.Carries w w' :=
  ⟨fun h => funext fun g => propext (h g).symm, fun h g => by rw [h]⟩

/-- Constants as patterns: the name n has one point, and in w exactly one copy, its value v w n. The embeddings are the
maps that send each value to the value of the same name. -/
abbrev tag {N : Type} [Primcodable N] {X : Type b} [LinearOrder X] {W : Type a} (ok : W → N → Prop) (v : W → N → X) :
    Level.{a, b} where
  Pat := N
  size _ := 1
  size_comp := Computable.const 1
  World := W
  Pt _ := X
  Copy n w c := ok w n ∧ c = fun _ => v w n
  Emb w w' g := ∀ n, ok w n → ok w' n ∧ g (v w n) = v w' n

section
variable {N : Type} [Primcodable N] {X : Type b} [LinearOrder X] {W : Type a} (ok : W → N → Prop) (v : W → N → X)

theorem tag_least {w : W} {n : N} (h : ok w n) : (tag ok v).LeastCopy n w fun _ => v w n :=
  ⟨⟨h, rfl⟩, by rintro d ⟨-, rfl⟩; exact le_rfl⟩

/-- **Any computable presentation of a linear order passes**, with constants as patterns. -/
theorem tag_passes (h : ∀ w, ComputablePred (ok w))
    (H : ∃ t : N × N → Bool, Computable t ∧ ∀ w m n, ok w m → ok w n → (t (m, n) = true ↔ v w m ≤ v w n)) :
    (tag ok v).Passes := by
  obtain ⟨t, ht, H⟩ := H
  refine Level.passes_of (fun w => (h w).of_eq fun n => ⟨fun k => ⟨_, k, rfl⟩, fun ⟨_, k, _⟩ => k⟩)
    ⟨fun x => t (x.1.1, x.2.1), ht.comp ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd)),
      fun w p q ⟨_, hp, _⟩ ⟨_, hq, _⟩ => ⟨_, _, tag_least ok v hp, tag_least ok v hq, fun _ _ => H w p q hp hq⟩⟩
    fun w w' g => ⟨fun G n k => ?_, ?_⟩
  · obtain ⟨k', e⟩ := G n _ ⟨k, rfl⟩
    exact ⟨k', congrFun e (0 : Fin 1)⟩
  · rintro G n _ ⟨k, rfl⟩
    exact ⟨(G n k).1, funext fun _ => (G n k).2⟩

end

/-- The rationals pass: no well-order is needed, and nothing moves. -/
theorem rat_passes : (tag (N := ℕ) (W := Unit) (fun _ _ => True) fun _ n => n).Passes :=
  tag_passes _ _ (fun _ => computablePred_of (Computable.const true) fun _ => iff_of_true rfl trivial)
    ⟨_, Primrec.nat_le.decide.to_comp, fun _ _ _ _ _ => decide_eq_true_iff⟩

/-- **The second score gives a level that passes, on the same points**: take the entries of the lists as constants. -/
theorem of_front {L : Level.{a, b}} {w : L.World} (ne : Nonempty (L.Pt w)) (h : L.Front w) :
    ∃ (ok : Unit → L.Pat × ℕ → Prop) (v : Unit → L.Pat × ℕ → L.Pt w), (tag ok v).Passes ∧
      ∀ p c, Minimal (L.Copy p w) c → ∀ i, ∃ m, ok () (p, m) ∧ v () (p, m) = c i := by
  classical
  obtain ⟨N, _, ν, le, F, hle, hF, hν, H⟩ := h
  let e (n : L.Pat × ℕ) : Option N := (F n.1).flatten[n.2]?
  have he : Computable e :=
    Computable.list_getElem?.comp ((Primrec.list_flatten.to_comp.comp hF).comp Computable.fst) Computable.snd
  have val {n : L.Pat × ℕ} {y : N} (hy : e n = some y) : ∃ x, ν y = some x := by
    obtain ⟨l, hl, hy⟩ := List.mem_flatten.mp (List.mem_of_getElem? hy)
    obtain ⟨c, -, hc⟩ := (H n.1).1 l hl
    have : ν y ∈ l.map ν := List.mem_map_of_mem hy
    rw [show l.map ν = _ from hc] at this
    obtain ⟨x, -, hx⟩ := List.mem_map.mp this
    exact ⟨x, hx.symm⟩
  let ok (_ : Unit) (n : L.Pat × ℕ) : Prop := (e n).isSome = true
  let v (_ : Unit) (n : L.Pat × ℕ) : L.Pt w := ((e n).bind ν).getD (Classical.choice ne)
  refine ⟨ok, v, tag_passes ok v (fun _ => ?_) ⟨fun x => ((e x.1).bind fun a => (e x.2).map fun b => le (a, b)).getD false, ?_,
    fun _ m n hm hn => ?_⟩, fun p c hc i => ?_⟩
  · exact computablePred_of (Primrec.option_isSome.to_comp.comp he) fun _ => Iff.rfl
  · refine Computable.option_getD (Computable.option_bind (he.comp Computable.fst) ?_) (Computable.const false)
    refine Computable.option_map (he.comp (Computable.snd.comp Computable.fst)) ?_
    exact hle.comp ((Computable.snd.comp Computable.fst).pair Computable.snd)
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hn
    obtain ⟨x, hx⟩ := val hy
    obtain ⟨x', hx'⟩ := val hz
    simpa [v, hy, hz, hx, hx'] using hν y z x x' hx hx'
  · obtain ⟨d, l, -, u, hu, hd⟩ := (H p).2 c hc.prop
    obtain ⟨d', m', hd'⟩ := (H p).1 u hu
    have dd : d = d' := by
      have := hd.symm.trans hd'
      exact List.ofFn_injective (List.map_injective_iff.mpr (Option.some_injective _) this)
    obtain rfl : c = d := le_antisymm (hc.le_of_le (dd ▸ m'.prop) l) l
    have : some (c i) ∈ u.map ν := by
      rw [show u.map ν = _ from hd]; exact List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
    obtain ⟨y, hy, hx⟩ := List.mem_map.mp this
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (List.mem_flatten.mpr ⟨u, hu, hy⟩)
    have hm : e (p, m) = some y := hm
    exact ⟨m, by simp [ok, hm], by simp [v, hm, hx]⟩

/-- One mover along ω: with the entries of the lists of minimal copies as constants the test is passed, and the names name
every point of every minimal copy. Compare `oneMover_not_passes`. -/
theorem oneMover_tag : ∃ (ok : Unit → (ℕ × List (ℕ × ℕ)) × ℕ → Prop) (v : Unit → (ℕ × List (ℕ × ℕ)) × ℕ → oneMover.{0}.Pt om),
    (tag ok v).Passes ∧ ∀ p c, Minimal (oneMover.{0}.Copy p om) c → ∀ i, ∃ m, ok () (p, m) ∧ v () (p, m) = c i :=
  of_front ⟨natIso 0⟩ (movers_front single single_comp)

open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse BOPath.Above BOPath.Above.Product in
/-- **Mixed with the ranks as points passes as soon as `MixedOcc` is proved**: every tape is one constant, its rank. -/
theorem mixed_tag (h : MixedOcc) : ∃ v : Unit → LogicUnity.TrackA.Raw.Pat → Ordinal.{0},
    (∀ P, InLanguage epsStep P → HasRankRaw P (v () P)) ∧ (tag (fun _ P => InLanguage epsStep P) v).Passes := by
  classical
  obtain ⟨t, ht, H⟩ := mixed_compare
  have ex (P) (hP : InLanguage epsStep P) : ∃ x, HasRankRaw P x := by
    obtain ⟨x, -, hx, -⟩ := H P P hP hP
    exact ⟨x, hx⟩
  let v (_ : Unit) (P : LogicUnity.TrackA.Raw.Pat) : Ordinal.{0} := if hP : InLanguage epsStep P then (ex P hP).choose else 0
  have hv (P) (hP : InLanguage epsStep P) : HasRankRaw P (v () P) := by
    simp only [v, dif_pos hP]; exact (ex P hP).choose_spec
  refine ⟨v, hv, tag_passes _ _ (fun _ => h) ⟨t, ht, fun _ P Q hP hQ => ?_⟩⟩
  obtain ⟨x, y, hx, hy, e⟩ := H P Q hP hQ
  rw [hasRankRaw_unique (hv P hP) hx, hasRankRaw_unique (hv Q hQ) hy]
  exact e

/-- **Agreement does not say that one world is a beginning of the other.** The names 0, 1, 2 have these values; the name 1
does not occur in the world `true`. The two worlds agree on 0 and 2, and in `false` the point 1 lies between them. -/
theorem not_initial : (tag (N := ℕ) (W := Bool) (fun w n => w = true → n ≠ 1) fun _ n => n).Passes := by
  refine tag_passes _ _ (fun w => ?_) ⟨_, Primrec.nat_le.decide.to_comp, fun _ _ _ _ _ => decide_eq_true_iff⟩
  cases w
  · exact computablePred_of (Computable.const true) fun _ => iff_of_true rfl (by simp)
  · exact computablePred_of (f := fun n => !decide (n = 1)) (Primrec.not.comp (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide).to_comp
      fun n => by simp

/-- `order` allows seeds that no point uses: this pattern with the one point "seed 0" does not occur along an order with one
element, though the point is there. -/
theorem order_unused (w : Iterate.{0, 0}) (h : Cardinal.mk w.I = 1) :
    ¬ order.Occurs (2, [(some 0, [])]) w ∧ order.Occurs (1, [(some 0, [])]) w := by
  rw [order_occurs, order_occurs, h]
  norm_num


end LogicUnity.CrossRepo.MainBench.Audit26

#check LogicUnity.CrossRepo.MainBench.Audit26.mixed_tag LogicUnity.CrossRepo.MainBench.mixedOcc
#print axioms LogicUnity.CrossRepo.MainBench.Audit26.mixed_tag
