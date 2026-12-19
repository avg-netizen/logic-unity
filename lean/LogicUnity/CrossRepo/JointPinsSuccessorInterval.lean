import LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin

/-!
# JOINTPINS — a common limit interval at a first failing lower pin

Take the least strict upper bound on the possible images of p that can be
enforced by one finite test. Re-test an actual image of that test to keep
the entire low part of a new diagram inside the same interval. The original
test can involve points above the bound a.
-/

namespace LogicUnity.CrossRepo.JointPinsSuccessorInterval

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a p d : Ω} {F G : Finset Ω} {f g : Ω → Ω}

/-- A finite positive copy into the part below a, over the points strictly below p. -/
structure Copy (a p : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop where
  mono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y
  fix : ∀ x ∈ F, x < p → f x = x
  bound : ∀ x ∈ F, f x < a
  keep : ∀ n x y, E n x y → (∀ i ≤ n, x i ∈ F ∧ y i ∈ F) → E n (f ∘ x) (f ∘ y)

theorem Copy.restrict (h : Copy a p G f) (sub : F ⊆ G) : Copy a p F f :=
  ⟨fun x hx y hy => h.mono x (sub hx) y (sub hy),
   fun x hx => h.fix x (sub hx), fun x hx => h.bound x (sub hx),
   fun n x y e mem => h.keep n x y e fun i hi =>
    ⟨sub (mem i hi).1, sub (mem i hi).2⟩⟩

theorem Copy.comp (hf : Copy a p F f) (hg : Copy a p (F.image f) g) :
    Copy a p F (g ∘ f) := by
  have im (x) (hx : x ∈ F) := Finset.mem_image_of_mem f hx
  refine ⟨fun x hx y hy l => hg.mono _ (im x hx) _ (im y hy) (hf.mono x hx y hy l),
    ?_, fun x hx => hg.bound _ (im x hx), ?_⟩
  · intro x hx l
    have e := hf.fix x hx l
    simpa only [Function.comp_apply, e] using hg.fix _ (im x hx) (e.symm ▸ l : f x < p)
  · exact fun n x y e mem => hg.keep n _ _ (hf.keep n x y e mem) fun i hi =>
      ⟨im _ (mem i hi).1, im _ (mem i hi).2⟩

theorem exists_copy [NoMaxOrder Ω] (hprev : ∀ q < p, FixedParam a q)
    (hne : ∃ q, q < p) (F : Finset Ω) : ∃ f, Copy a p F f := by
  classical
  obtain ⟨q₀, hq₀⟩ := hne
  let G := insert q₀ (insert a F)
  have sub : F ⊆ G := fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have ha : a ∈ G := by simp [G]
  let L := G.filter (· < p)
  have hL : L.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨by simp [G], hq₀⟩⟩
  let q := L.max' hL
  have hq : q < p := (Finset.mem_filter.mp (L.max'_mem hL)).2
  have ne : G.Nonempty := ⟨a, ha⟩
  obtain ⟨b, hb⟩ := exists_gt (G.max' ne)
  have low (x) (hx : x ∈ G) := (G.le_max' x hx).trans_lt hb
  obtain ⟨f, r⟩ := (hprev q hq b (low a ha).le).respond G low
  refine ⟨f, Copy.restrict (G := G) ⟨r.mono, ?_, r.bound, r.keep⟩ sub⟩
  intro x hx l
  have hxq : x ≤ q := L.le_max' x (Finset.mem_filter.mpr ⟨hx, l⟩)
  rcases hxq.lt_or_eq with lt | eq
  · exact r.fix x hx lt
  · subst x
    exact r.pin 0 (by decide) hx

/-- One finite test forces the image of p strictly below d. -/
def Trapped (a p d : Ω) : Prop :=
  ∃ F : Finset Ω, p ∈ F ∧ ∀ f, Copy a p F f → f p < d

theorem above_of_least (hd : IsLeast {z | Trapped a p z} d)
    (F : Finset Ω) {t : Ω} (ht : t < d) :
    ∃ f, Copy a p F f ∧ t ≤ f p := by
  classical
  by_contra! bad
  have h : Trapped a p t := ⟨insert p F, by simp, fun f hf =>
    bad f (hf.restrict (Finset.subset_insert _ _))⟩
  exact (not_le.mpr ht) (hd.2 h)

/-- Every finite test can be carried along while p is sent at least as high
as requested and the part below d stays strictly below d. -/
theorem bounded_copy (hd : IsLeast {z | Trapped a p z} d) (hp : p < d)
    (F : Finset Ω) {t : Ω} (ht : t < d) :
    ∃ g, Copy a p F g ∧ t ≤ g p ∧ ∀ x ∈ F, x < d → g x < d := by
  classical
  obtain ⟨W, hpW, cap⟩ := hd.1
  let L := (insert p F).filter (· < d)
  have ne : L.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨by simp, hp⟩⟩
  obtain ⟨f, hf, hr⟩ := above_of_least hd W (Finset.mem_filter.mp (L.max'_mem ne)).2
  obtain ⟨g, hg, htg⟩ := above_of_least hd (F ∪ W.image f) ht
  have hgf := cap _ (hf.comp (hg.restrict Finset.subset_union_right))
  refine ⟨g, hg.restrict Finset.subset_union_left, htg, ?_⟩
  intro x hx hxd
  have hxr : x ≤ f p :=
    (L.le_max' x (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx, hxd⟩)).trans hr
  rcases hxr.lt_or_eq with lt | eq
  · exact (hg.mono x (Finset.mem_union_left _ hx) _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem f hpW)) lt).trans hgf
  · rw [eq]
    exact hgf


/-- Failure gives one finite test forcing a strict increase. -/
theorem force_up (hpa : p < a) (bad : ¬ FixedParam a p) (hl : LowerPinBelow a p) :
    ∃ F : Finset Ω, p ∈ F ∧ ∀ f, Copy a p F f → p < f p := by
  classical
  obtain ⟨k, Q, j, ⟨v, hv, hj⟩, minQ⟩ := hl
  by_contra! h
  apply bad
  intro b hab
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F _low => ?_⟩
  · intro i l il l1
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 1 := by omega
    exact hpa
  · intro i l il l1
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 1 := by omega
    exact hpa.trans_le hab
  · rintro (_ | i) hi
    exacts [le_rfl, hab]
  · let G := insert p (F ∪ Finset.univ.image v)
    have sub : F ⊆ G := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    have mem (i) : v i ∈ G := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i)))
    obtain ⟨f, hf, hle⟩ := h G (Finset.mem_insert_self _ _)
    have hge := minQ _ (realizesParam_map hv mem hf.mono hf.keep hf.fix)
      (fun i => hf.bound _ (mem i))
    have eq : f p = p := le_antisymm hle (by simpa [hj] using hge)
    have r := hf.restrict sub
    refine ⟨f, r.mono, r.fix, ?_, r.bound, r.keep⟩
    rintro (_ | i) hi hy
    · exact eq
    · exact absurd (_low _ hy) (lt_irrefl b)

/-- A single common endpoint for all finite tests, including tests with
coordinates above a. The endpoint is canonical and may equal a. -/
structure IntervalAt (a p d : Ω) : Prop where
  least : IsLeast {z | Trapped a p z} d
  lt : p < d
  le : d ≤ a
  limit : ∀ t < d, ∃ u, t < u ∧ u < d

theorem interval_of_failure [NoMaxOrder Ω] (hprev : ∀ q < p, FixedParam a q)
    (hne : ∃ q, q < p) (hpa : p < a) (bad : ¬ FixedParam a p)
    (hl : LowerPinBelow a p) : ∃ d, IntervalAt a p d := by
  classical
  have ha : Trapped a p a := ⟨{p}, by simp, fun _ hf => hf.bound p (by simp)⟩
  let S := {z | Trapped a p z}
  have ne : S.Nonempty := ⟨a, ha⟩
  let d := wellFounded_lt.min S ne
  have hd : IsLeast S d :=
    ⟨wellFounded_lt.min_mem S ne, fun _ hz => not_lt.mp (wellFounded_lt.not_lt_min S hz)⟩
  obtain ⟨W, hpW, cap⟩ := hd.1
  obtain ⟨B, hpB, up⟩ := force_up hpa bad hl
  obtain ⟨f, hf⟩ := exists_copy hprev hne (B ∪ W)
  have hfW := hf.restrict (Finset.subset_union_right (s₁ := B) (s₂ := W))
  have hpf := up f (hf.restrict Finset.subset_union_left)
  refine ⟨d, hd, hpf.trans (cap f hfW), hd.2 ha, ?_⟩
  intro t ht
  obtain ⟨g, hg, htg⟩ := above_of_least hd (insert p (W.image f)) ht
  have hm := hg.mono p (by simp) (f p)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hpW)) hpf
  exact ⟨g (f p), htg.trans_lt hm,
    cap _ (hfW.comp (hg.restrict (Finset.subset_insert _ _)))⟩

/-- Arbitrary finite context is allowed. The same map works for all
points of the test in [p,d) and preserves every width of E. -/
theorem IntervalAt.slide (h : IntervalAt a p d) (F : Finset Ω) {t : Ω} (ht : t < d) :
    ∃ f, Copy a p F f ∧ ∀ x ∈ F, p ≤ x → x < d → t < f x ∧ f x < d := by
  classical
  obtain ⟨u, htu, hud⟩ := h.limit t ht
  obtain ⟨f, hf, huf, cap⟩ := bounded_copy h.least h.lt (insert p F) hud
  refine ⟨f, hf.restrict (Finset.subset_insert _ _), ?_⟩
  intro x hx hpx hxd
  have mem : x ∈ insert p F := Finset.mem_insert_of_mem hx
  refine ⟨?_, cap x mem hxd⟩
  rcases hpx.eq_or_lt with eq | lt
  · rw [← eq]
    exact htu.trans_le huf
  · exact (htu.trans_le huf).trans (hf.mono p (by simp) x mem lt)

theorem leastFailParam_interval (reg : OmegaRegular Ω)
    (gap : (iterCore reg 1).1 < coreLimit reg)
    (hl : LowerPinBelow (iterCore reg 1).1 (leastFailParam reg gap)) :
    ∃ d, IntervalAt (iterCore reg 1).1 (leastFailParam reg gap) d := by
  haveI := reg.noMaxOrder
  exact interval_of_failure (fun _ hq => fixedParam_of_lt_leastFailParam reg gap hq)
    ⟨_, botElem_lt_leastFailParam reg gap⟩ (leastFailParam_lt_stageOne reg gap)
    (leastFailParam_not_fixedParam reg gap) hl

theorem successor_interval (reg : OmegaRegular Ω)
    (gap : (iterCore reg 1).1 < coreLimit reg) {q : Ω}
    (hq : q ⋖ leastFailParam reg gap) :
    ∃ d, IntervalAt (iterCore reg 1).1 (leastFailParam reg gap) d :=
  leastFailParam_interval reg gap ((lowerPin_of_covBy hq).below _)


/-- Every incoming row extends to the same d. This allows any number
of earlier pins and they may move. Only the first crossing matters. -/
theorem IntervalAt.extend (h : IntervalAt a p d) {n : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (low : x n < p) (prev : ∀ i < n, y i < p) (high : p ≤ y n) :
    E n x (Function.update y n d) := by
  classical
  have yu (i) (hi : i < n) : Function.update y n d i = y i :=
    Function.update_of_ne hi.ne _ _
  refine unfold_E.mpr ⟨⟨e.shape.left, ?_, ?_⟩, fun F hF => ?_⟩
  · intro i j ij jn
    rw [yu i (ij.trans_le jn)]
    rcases jn.eq_or_lt with rfl | lt
    · rw [Function.update_self]
      exact (prev i ij).trans h.lt
    · rw [yu j lt]
      exact e.shape.right i j ij jn
  · intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · rw [Function.update_self]
      exact (low.trans h.lt).le
    · rw [yu i lt]
      exact e.shape.le i hi
  · rw [Function.update_self] at hF
    let I := Finset.range (n+1)
    let G := insert p (I.image x ∪ I.image y)
    have mem (i) (hi : i ≤ n) : x i ∈ G ∧ y i ∈ G := by
      have hi' : i ∈ I := Finset.mem_range.mpr (by omega)
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem x hi')),
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem y hi'))⟩
    have ne : (insert p F).Nonempty := ⟨p, by simp⟩
    have lt : ∀ t ∈ insert p F, t < d := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | hmem
      exacts [h.lt, hF t hmem]
    obtain ⟨f, hf, move⟩ := h.slide G (lt _ ((insert p F).max'_mem ne))
    have hpG : p ∈ G := Finset.mem_insert_self _ _
    have hpy : f p ≤ f (y n) := by
      rcases high.eq_or_lt with eq | l
      · rw [eq]
      · exact (hf.mono p hpG _ (mem n le_rfl).2 l).le
    have fx (i) (hi : i ≤ n) : (f ∘ x) i = x i := by
      apply hf.fix _ (mem i hi).1
      rcases hi.eq_or_lt with rfl | l
      · exact low
      · exact (e.shape.left _ _ l le_rfl).trans low
    have he : E n x (f ∘ y) := (hf.keep n x y e mem).congr fx (fun _ _ => rfl)
    obtain ⟨g, hg⟩ := he.respond F (fun t ht =>
      ((insert p F).le_max' t (Finset.mem_insert_of_mem ht)).trans_lt
        ((move p hpG le_rfl h.lt).1.trans_le hpy))
    refine ⟨g, hg.mono, hg.fix, ?_, hg.bound, hg.keep⟩
    intro i hi hm
    rcases hi.eq_or_lt with rfl | l
    · rw [Function.update_self] at hm
      exact absurd (hF d hm) (lt_irrefl _)
    · have eq : Function.update y n d i = (f ∘ y) i :=
        (yu i l).trans (hf.fix _ (mem i hi).2 (prev i l)).symm
      rw [eq] at hm ⊢
      exact hg.pin i hi hm

/-- Apply the extension at the first coordinate crossing the cut.
The stage-one barrier then puts d strictly below stage one. -/
theorem IntervalAt.lt_stageOne_of_cross (reg : OmegaRegular Ω)
    (h : IntervalAt (iterCore reg 1).1 p d) {n : ℕ} {x y : ℕ → Ω}
    (e : E n x y) {i : ℕ} (hi : i ≤ n) (hx : x i < p) (hy : p ≤ y i) :
    d < (iterCore reg 1).1 := by
  classical
  have ex : ∃ j, p ≤ y j := ⟨i, hy⟩
  let j := Nat.find ex
  have ji : j ≤ i := Nat.find_min' ex hy
  have hxj : x j < p := by
    rcases ji.eq_or_lt with eq | lt
    · rwa [eq]
    · exact (e.shape.left j i lt hi).trans hx
  have ej : E j x y := e.restrict (φ := id) (fun _ _ l _ => l) rfl (ji.trans hi)
  have ed := h.extend ej hxj (fun k hk => not_le.mp (Nat.find_min ex hk)) (Nat.find_spec ex)
  have hd := (JointPinsStageTwoTest.E_lt_stageOne_iff reg ed (i := j) le_rfl).mp
    (hxj.trans (h.lt.trans_le h.le))
  simpa using hd

/-- A moving source at p must recur cofinally below d with the
same target. The complete row is copied, including its upper pins. -/
theorem IntervalAt.moving_source (h : IntervalAt a p d) {n : ℕ} {x y : ℕ → Ω}
    (e : E n x y) {i : ℕ} (hi : i ≤ n) (hx : x i < p) (hy : y i = p)
    {t : Ω} (ht : t < d) :
    ∃ u v, E n u v ∧ u i = x i ∧ t < v i ∧ v i < d ∧ v n < a := by
  classical
  let I := Finset.range (n+1)
  let G := I.image x ∪ I.image y
  have mem (j) (hj : j ≤ n) : x j ∈ G ∧ y j ∈ G := by
    have hj' : j ∈ I := Finset.mem_range.mpr (by omega)
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem x hj'),
      Finset.mem_union_right _ (Finset.mem_image_of_mem y hj')⟩
  obtain ⟨f, hf, move⟩ := h.slide G ht
  have hvi := move _ (mem i hi).2 hy.ge (hy.trans_lt h.lt)
  exact ⟨_, _, hf.keep n x y e mem, hf.fix _ (mem i hi).1 hx, hvi.1, hvi.2,
    hf.bound _ (mem n le_rfl).2⟩


/-- A finite set of possible source values for even one row suffices
to lift the parameter. No bound on the number of possible roofs is needed. -/
theorem successor_of_finite_sources [NoMaxOrder Ω] {q : Ω} (hq : q ⋖ p)
    (ha : p < a) (hfix : FixedParam a q) {n : ℕ} {x y : ℕ → Ω}
    (e : E n x y) {i : ℕ} (hi : i ≤ n) (hx : x i < p) (hy : y i = p)
    (S : Finset Ω)
    (finite : ∀ u v, E n u v → u i = x i → v n < a → p < v i → v i ∈ S) :
    FixedParam a p := by
  classical
  by_contra bad
  have prev (r) (hr : r < p) : FixedParam a r :=
    hfix.mono_left (le_of_not_gt fun gt => hq.2 gt hr)
  obtain ⟨d, h⟩ := interval_of_failure prev ⟨q, hq.lt⟩ ha bad ((lowerPin_of_covBy hq).below _)
  let L := (insert p S).filter (· < d)
  have ne : L.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨by simp, h.lt⟩⟩
  have le : p ≤ L.max' ne :=
    L.le_max' p (Finset.mem_filter.mpr ⟨by simp, h.lt⟩)
  obtain ⟨u, v, he, eq, lt, vd, va⟩ :=
    h.moving_source e hi hx hy (Finset.mem_filter.mp (L.max'_mem ne)).2
  have mem := finite u v he eq va (le.trans_lt lt)
  exact (not_le.mpr lt) (L.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem mem, vd⟩))

#print axioms Copy.restrict
#print axioms Copy.comp
#print axioms exists_copy
#print axioms above_of_least
#print axioms bounded_copy
#print axioms force_up
#print axioms interval_of_failure
#print axioms IntervalAt.slide
#print axioms leastFailParam_interval
#print axioms successor_interval
#print axioms IntervalAt.extend
#print axioms IntervalAt.lt_stageOne_of_cross
#print axioms IntervalAt.moving_source
#print axioms successor_of_finite_sources

end LogicUnity.CrossRepo.JointPinsSuccessorInterval
