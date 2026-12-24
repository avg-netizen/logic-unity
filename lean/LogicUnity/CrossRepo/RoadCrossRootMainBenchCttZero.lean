import LogicUnity.CrossRepo.RoadCrossRootMainBenchCttDef

/-!
# The two conditions for stage 0

Stage 0 has no maps. Its relations of order one and two take their place, and order alone is the part without them.

* `zero_limit`: a point a with a ≤₁ b, a < b, has infinitely many points below it.
* `zero_news`: **along every hierarchy with some a ≤₁ b, a < b, conditions 1 and 2 hold over order alone.** `zero_none`: along the other hierarchies condition 2 fails. `zero_somewhere`: there are hierarchies of the first kind.
-/

namespace LogicUnity.CrossRepo.MainBenchCtt
open LogicUnity.CrossRepo.MainBench (Hier zero)
open OriginalProblems.Patterns Alexander313.Carlson Alexander313.Carlson.Finite

set_option autoImplicit false

universe u

/-- A point with a ≤₁ b, a < b has points z 0 < z 1 < … below it. -/
theorem zero_limit (w : Hier.{u}) {x y : w.β} (l : x < y) (h : w.B.r₁ x y) : ∃ z : ℕ → w.β, StrictMono z ∧ ∀ n, z n < x := by
  have first : ∃ z, z < x := by
    obtain ⟨f, hf, -⟩ := w.B.first h {x} fun z hz => by rw [Finset.mem_singleton.mp hz]; exact l
    exact ⟨f x, hf x (Finset.mem_singleton_self x)⟩
  have step (z : w.β) (hz : z < x) : ∃ z', z < z' ∧ z' < x := by
    obtain ⟨f, hf, fix, mono, -⟩ := w.B.first h {z, x} fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hz.trans l
      · rw [Finset.mem_singleton.mp hv]; exact l
    have a : z ∈ ({z, x} : Finset w.β) := Finset.mem_insert_self _ _
    have b : x ∈ ({z, x} : Finset w.β) := Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
    exact ⟨f x, (fix z a hz).symm.trans_lt (mono z a x b hz), hf x b⟩
  obtain ⟨z₀, h₀⟩ := first
  choose g g1 g2 using step
  let s (n : ℕ) : {z // z < x} := Nat.rec ⟨z₀, h₀⟩ (fun _ p => ⟨g p.1 p.2, g2 p.1 p.2⟩) n
  exact ⟨fun n => (s n).1, strictMono_nat_of_lt_succ fun n => g1 (s n).1 (s n).2, fun n => (s n).2⟩

/-- **Conditions 1 and 2 for stage 0**: the least pair a ≤₁ b, a < b gives a new name. -/
theorem zero_news (w : Hier.{u}) (h : ∃ x y, x < y ∧ w.B.r₁ x y) : News (ordPart zero.{u}) w ∧ Own (ordPart zero.{u}) w := by
  haveI : WellFoundedLT (zero.{u}.Pt w) := ⟨w.B.wf⟩
  have n : News (ordPart zero.{u}) w := by
    obtain ⟨x, y, l, r⟩ := h
    have m : StrictMono (![x, y] : Fin 2 → w.β) := Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; exact l
    obtain ⟨c, e, p, E⟩ := MainBench.exact_code two_pos m
    have o : zero.Occurs c w := ⟨_, p, E⟩
    obtain ⟨d, hd⟩ := MainBench.zero_passes.2.1 w c o
    let i : Fin (size c) := Fin.cast e.symm 0
    let j : Fin (size c) := Fin.cast e.symm 1
    have ij : i < j := show (0 : ℕ) < 1 from Nat.zero_lt_one
    have r' : rel c 1 i j := (E.2 i j).1.mpr r
    have k : w.B.r₁ (d i) (d j) := (hd.1.2.2 i j).1.mp r'
    obtain ⟨z, hz, lt⟩ := zero_limit w (hd.1.2.1 ij) k
    refine ⟨d i, ⟨c, d, hd, i, rfl⟩, fun q => ?_⟩
    obtain ⟨n, hn⟩ := named_ord (L := zero.{u}) (v := w) hz q
    exact absurd (lt n) (not_lt.mpr hn)
  exact ⟨n, n.own (@ord_least zero.{u} w ⟨w.B.wf⟩)⟩

/-- **Without such a pair there are no new names.** -/
theorem zero_none (w : Hier.{u}) (h : ¬ ∃ x y, x < y ∧ w.B.r₁ x y) : ¬ News (ordPart zero.{u}) w := by
  haveI : WellFoundedLT (zero.{u}.Pt w) := ⟨w.B.wf⟩
  rintro ⟨_, ⟨c, d, hd, i, rfl⟩, n⟩
  obtain ⟨e, he⟩ := ord_least (L := zero.{u}) (v := w) (size c) ⟨d, hd.1.2.1⟩
  have t (f : Fin (size c) → w.β) (hf : StrictMono f) (i j) : (w.B.r₁ (f i) (f j) ↔ i = j) ∧ (w.B.r₂ (f i) (f j) ↔ i = j) := by
    have a : w.B.r₁ (f i) (f j) → i = j := fun r => by
      rcases (w.B.le₁ r).eq_or_lt with q | q
      · exact hf.injective q
      · exact absurd ⟨_, _, q, r⟩ h
    exact ⟨⟨a, fun q => q ▸ w.B.refl₁ _⟩, ⟨fun r => a (w.B.sub₂ r), fun q => q ▸ w.B.refl₂ _⟩⟩
  have E : zero.Copy c w e := ⟨hd.1.1, he.1, fun i j => ⟨((hd.1.2.2 i j).1.trans (t d hd.1.2.1 i j).1).trans (t e he.1 i j).1.symm,
    ((hd.1.2.2 i j).2.trans (t d hd.1.2.1 i j).2).trans (t e he.1 i j).2.symm⟩⟩
  exact n ⟨size c, e, he, i, le_antisymm (he.2 d hd.1.2.1 i) (hd.2 e E i)⟩

/-- There are hierarchies with such a pair: Carlson's, where every pattern occurs. -/
theorem zero_somewhere : ∃ w : Hier.{1}, News (ordPart zero.{1}) w ∧ Own (ordPart zero.{1}) w := by
  obtain ⟨w, H⟩ := MainBench.zero_full
  refine ⟨w, zero_news w ?_⟩
  obtain ⟨c, e, h⟩ := MainBench.code_of 2 fun k i j => i ≤ j ∧ (k = 1 ∨ i = j)
  have p : pattern 2 c := by
    have r {k i j : ℕ} (hk : k ≤ 2) (hi : i < 2) (hj : j < 2) : rel c k i j ↔ i ≤ j ∧ (k ≤ 1 ∨ i = j) := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · rw [rel, if_pos rfl]; simp
      · rw [h k i j hp.ne' hk hi hj]; exact and_congr_right fun _ => or_congr (by omega) Iff.rfl
    refine ⟨by omega, fun k hk i hi j hj l hl => ?_⟩
    rw [e] at hi hj hl
    rw [r (by omega) hi hi, r (by omega) hi hj, r (by omega) hi hj, r (by omega) hj hl, r (by omega) hj hl, r (by omega) hi hl]
    omega
  obtain ⟨f, -, hf, E⟩ := H c p
  let i : Fin (size c) := Fin.cast e.symm 0
  let j : Fin (size c) := Fin.cast e.symm 1
  exact ⟨f i, f j, hf (show (0 : ℕ) < 1 from Nat.zero_lt_one), (E i j).1.mp ((h 1 0 1 one_ne_zero one_le_two two_pos one_lt_two).mpr ⟨Nat.zero_le 1, .inl rfl⟩)⟩

end LogicUnity.CrossRepo.MainBenchCtt
