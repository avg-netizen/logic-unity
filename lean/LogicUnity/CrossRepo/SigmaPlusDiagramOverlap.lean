import LogicUnity.CrossRepo.SigmaPlusDiagramLaws
import LogicUnity.CrossRepo.ReflectionBaseLadder

/-! # What one suitable overlap gives in D⁺

The route of `ReflectionDiagramOverlapClique` goes through unchanged for
Σ₁⁺ maps: a high overlap (`f` fixes below `a`, `a ↦ e`, `e ↦ c`) clips at
its own cap to the step-one fact `[a, e, c]/1`, the finite pullbacks of
the overlap give the marked-ladder extension, hence an infinite step-one
clique below `a`, hence a certificate of every Clean forest in D⁺. The
successor law gives the canonical five-entry core `[a, a+1, e, e+1, c]/2`. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

open ReflectionCompletion Ordinal Order

section Overlap

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

theorem first_stepOne_of_overlap {a e c : Ω} (ae : a < e) (ec : e < c)
    (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a, ae.le⟩).val = e) (cap : (f.fn ⟨e, le_rfl⟩).val = c) :
    Fact [a, e, c] 1 := by
  apply (fact_iff_candidate (show ([a, e, c] : List Ω).getLast? = some c from rfl)).2
  change candidate Fact c [a, e, c] 1 false
  refine ⟨⟨by simp [ae, ec, ae.trans ec], by decide, by simp⟩, by simp, a, e, rfl, rfl, ec,
    clip f ⟨e, le_rfl⟩ c cap false, ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    exact fixed (lift ⟨e, le_rfl⟩ x) hx
  · intro i x y hx hy
    have ib := (List.getElem?_eq_some_iff.mp hy).1
    simp only [List.length_cons, List.length_nil] at ib
    have i2 : i < 2 := by omega
    rw [clip_apply]
    interval_cases i
    · have : lift ⟨e, le_rfl⟩ x = ⟨a, ae.le⟩ := Subtype.ext (Option.some.inj hx.symm)
      rw [this, hit]; exact Option.some.inj hy
    · have : lift ⟨e, le_rfl⟩ x = ⟨e, le_rfl⟩ := Subtype.ext (Option.some.inj hx.symm)
      rw [this, cap]; exact Option.some.inj hy
  · exact cap

/-- The marked-ladder extension step, from one pullback of the overlap. -/
theorem extension_of_overlap {a e c : Ω} (ae : a < e) (ec : e < c)
    (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a, ae.le⟩).val = e) (cap : (f.fn ⟨e, le_rfl⟩).val = c) :
    BaseLadder.Extension (system (Ω := Ω)) a e := by
  classical
  have first := first_stepOne_of_overlap ae ec f fixed hit cap
  intro q qa K small marks
  let F := insert q (insert a (insert e (insert c K)))
  have bounded : ∀ x ∈ F, x ≤ c := by
    intro x hx
    simp only [F, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact (qa.trans (ae.trans ec)).le
    · exact (ae.trans ec).le
    · exact ec.le
    · exact le_rfl
    · exact ((small x hx).trans (ae.trans ec)).le
  obtain ⟨h, _, ord, pin, keep⟩ := back_ambient f F bounded
  have keep3 (x y z : Ω) (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F) (t : Fact [x, y, z] 1) :
      Fact [h x, h y, h z] 1 := by
    have vis : Vis Fact c true [x, y, z] 1 := ⟨t, Or.inr ⟨rfl, rfl⟩⟩
    have sub : ∀ w ∈ [x, y, z], w ∈ F := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    simpa only [List.map_cons, List.map_nil] using (keep _ 1 sub vis).1
  have pE : h e = a := pin e (by simp [F]) ⟨a, ae.le⟩ hit
  have pC : h c = e := pin c (by simp [F]) ⟨e, le_rfl⟩ cap
  have p (x : Ω) (hx : x ∈ F) (xa : x < a) : h x = x :=
    pin x hx ⟨x, xa.le.trans ae.le⟩ (fixed _ xa)
  have qF : q ∈ F := by simp [F]
  have aF : a ∈ F := by simp [F]
  have eF : e ∈ F := by simp [F]
  have cF : c ∈ F := by simp [F]
  have Kf (x : Ω) (hx : x ∈ K) : x ∈ F := by simp [F, hx]
  refine ⟨h a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [p q qF qa] using ord q qF a aF qa
  · simpa only [pE] using ord a aF e eF ae
  · intro x hx
    simpa only [p x (Kf x hx) (small x hx)] using ord x (Kf x hx) a aF (small x hx)
  · have t := keep3 a e c aF eF cF first
    rw [pE, pC] at t
    exact t
  · intro x hx
    have t := keep3 x a e (Kf x hx) aF eF (marks x hx)
    rw [p x (Kf x hx) (small x hx), pE] at t
    exact t
  · intro x hx y hy yes
    have t := keep3 x y a (Kf x hx) (Kf y hy) aF yes
    rw [p x (Kf x hx) (small x hx), p y (Kf y hy) (small y hy)] at t
    exact t

theorem stepOne_clique_of_overlap {a e c q : Ω} (qa : q < a) (ae : a < e) (ec : e < c)
    (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a, ae.le⟩).val = e) (cap : (f.fn ⟨e, le_rfl⟩).val = c) :
    ∃ X : ℕ → Ω, StrictMono X ∧ (∀ i, X i < a) ∧
      ∀ i j k, i < j → j < k → Fact [X i, X j, X k] 1 := by
  obtain ⟨X, inc, below, _, tri⟩ := BaseLadder.ladder_of_extension system
    (extension_of_overlap ae ec f fixed hit cap) (fun _ => q) (fun _ => qa)
  exact ⟨X, inc, fun i => (below i).2.1, tri⟩

theorem all_clean_forests_of_overlap {a e c q : Ω} (qa : q < a) (ae : a < e) (ec : e < c)
    (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a, ae.le⟩).val = e) (cap : (f.fn ⟨e, le_rfl⟩).val = c)
    (F : LogicUnity.TrackA.F) :
    ∃ X, CleanRows.Cert (⟨Fact, reflect_fact⟩ : CleanRows.Sys Ω) (LogicUnity.TrackA.Raw.pat F) X := by
  obtain ⟨X, inc, _, tri⟩ := stepOne_clique_of_overlap qa ae ec f fixed hit cap
  exact ⟨X, ForestOrbit.cert_of_triangles ⟨Fact, reflect_fact⟩ F X
    (fun i j lt _ => inc lt) (fun i j k ij jk _ => tri i j k ij jk)⟩

end Overlap

/-- On the ordinals: one suitable fact of any width in D⁺ certifies every
Clean forest in D⁺. -/
theorem all_clean_forests_of_suitable {xs : List Ordinal.{0}} {l : ℕ}
    (fact : Fact xs l) (sz : xs.length = 2*l+1) (l2 : 2 ≤ l)
    (F : LogicUnity.TrackA.F) :
    ∃ X, CleanRows.Cert (⟨Fact, reflect_fact⟩ : CleanRows.Sys Ordinal.{0})
      (LogicUnity.TrackA.Raw.pat F) X := by
  obtain ⟨a, e, c, hd, _, he, ae, ec, ⟨sorted, lpos, llt⟩, _, f, pins⟩ := fact_unpack fact
  have il : xs.length - 1 - l = l := by omega
  rw [il] at he
  have h0 : xs[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have ae' : a < e := lt_of_idx sorted h0 he lpos
  have a0 : a ≠ 0 := (fact_head_limit fact hd).1
  revert f pins
  rw [show (l != 1) = true from bne_iff_ne.mpr (by omega)]
  intro f pins
  have hit : (f.fn ⟨a, ae⟩).val = e := pins.row 0 _ _ h0 (by simpa using he)
  exact all_clean_forests_of_overlap (pos_iff_ne_zero.mpr a0) ae' ec f pins.fixed hit pins.cap F

/-- The canonical five-entry core of any suitable fact in D⁺. -/
theorem suitable_five_core {xs : List Ordinal.{0}} {l : ℕ}
    (fact : Fact xs l) (sz : xs.length = 2*l+1) (l2 : 2 ≤ l) {a e c : Ordinal.{0}}
    (first : xs.head? = some a) (middle : xs[l]? = some e) (last : xs.getLast? = some c) :
    Fact [a, a+1, e, e+1, c] 2 := by
  obtain ⟨a', e', c', hd, hc, he, ae, ec, ⟨sorted, lpos, llt⟩, _, f, pins⟩ := fact_unpack fact
  have il : xs.length - 1 - l = l := by omega
  rw [il] at he
  have aa : a = a' := Option.some.inj (first.symm.trans hd)
  have ee : e = e' := Option.some.inj (middle.symm.trans he)
  have cc : c = c' := Option.some.inj (last.symm.trans hc)
  subst aa ee cc
  have h0 : xs[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have ae' : a < e := lt_of_idx sorted h0 middle lpos
  revert f pins
  rw [show (l != 1) = true from bne_iff_ne.mpr (by omega)]
  intro f pins
  have hit : (f.fn ⟨a, ae⟩).val = e := pins.row 0 _ _ h0 (by simpa using middle)
  -- `a + 1 < e`: the second entry lies strictly between `a` and `e`
  have a1e : a + 1 < e := by
    have h1 : xs[1]? = some xs[1] := List.getElem?_eq_getElem (by omega)
    exact (add_one_le_iff.mpr (lt_of_idx sorted h0 h1 (by omega))).trans_lt
      (lt_of_idx sorted h1 middle (by omega))
  have hs : (f.fn ⟨a+1, a1e.le⟩).val = e + 1 := (map_succ f a1e.le).trans (congrArg (· + 1) hit)
  have ec' : e + 1 < c := by
    have := f.mono (show (⟨a+1, a1e.le⟩ : Point e) < ⟨e, show e ≤ e from le_rfl⟩ from a1e)
    change (f.fn ⟨a+1, a1e.le⟩).val < (f.fn ⟨e, show e ≤ e from le_rfl⟩).val at this
    rwa [hs, pins.cap] at this
  have aa1 := lt_add_one a
  have ee1 := lt_add_one e
  apply (fact_iff_candidate (show ([a, a+1, e, e+1, c] : List Ordinal).getLast? = some c from rfl)).2
  change candidate Fact c [a, a+1, e, e+1, c] 2 true
  refine ⟨⟨by simp [List.pairwise_cons, aa1, ae', ec, a1e, ec', ee1, ae'.trans ee1, ae'.trans ec,
      a1e.trans ee1, a1e.trans ec], by decide, by simp⟩, by simp, a, e, rfl, rfl, ec,
    f, ⟨pins.fixed, ?_, pins.cap⟩⟩
  intro i x y sx sy
  have idx := (List.getElem?_eq_some_iff.mp sy).1
  have le : i < 3 := by simp only [List.length_cons, List.length_nil] at idx; omega
  interval_cases i
  · have ex : x = ⟨a, ae⟩ := Subtype.ext (Option.some.inj sx.symm)
    rw [ex, hit]; exact Option.some.inj sy
  · have ex : x = ⟨a+1, a1e.le⟩ := Subtype.ext (Option.some.inj sx.symm)
    rw [ex, hs]; exact Option.some.inj sy
  · have ex : x = ⟨e, show e ≤ e from le_rfl⟩ := Subtype.ext (Option.some.inj sx.symm)
    rw [ex, pins.cap]; exact Option.some.inj sy

end LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.first_stepOne_of_overlap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.stepOne_clique_of_overlap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.all_clean_forests_of_suitable
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.suitable_five_core
