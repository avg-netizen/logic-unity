import LogicUnity.CrossRepo.ReflectionDiagramExcessObstruction

/-! An overlap with room above its second moved point can see its own
earlier clipping. Unmasked truth is transported twice, not just once. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open Ordinal Order Clipping DiagramLanguage

/-- A step-two row whose last point is z and whose other pins are above q. -/
def RowEndsAbove (n : ℕ) (q z : Ordinal.{0}) : Prop :=
  ∃ s : Fin n → Ordinal.{0}, (∀ i, q < s i) ∧ Fact (List.ofFn s ++ [z]) 2

/-- Pull a whole open-ended row back simultaneously while the last point
is strictly interior on the right. The other pins need not be images. -/
theorem pullback_unmasked_row {d c : Ordinal.{0}} (f : Map Fact d c true)
    {n : ℕ} (q z : Point d) (room : (f.fn z).val < c)
    (h : RowEndsAbove n (f.fn q).val (f.fn z).val) :
    RowEndsAbove n q.val z.val := by
  obtain ⟨s,low,row⟩ := h
  have shape := (fact_shape row).1.1
  have sz (i : Fin n) : s i < (f.fn z).val := by
    have hpair := List.pairwise_append.mp shape
    exact hpair.2.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (by simp)
  let v : Bool ⊕ Fin n → Point c :=
    Sum.elim (fun b => if b then f.fn z else f.fn q)
      (fun i => ⟨s i,(sz i).le.trans (f.fn z).prop⟩)
  let keys : List (Bool ⊕ Fin n) := List.ofFn Sum.inr ++ [.inl true]
  have keyVal : keys.map v = List.ofFn (fun i : Fin n =>
      (⟨s i,(sz i).le.trans (f.fn z).prop⟩ : Point c)) ++ [f.fn z] := by
    simp [keys,v,List.map_ofFn,Function.comp_def]
  have visible : view Fact c true (keys.map v) 2 := by
    rw [keyVal]
    refine ⟨?_,Or.inl ?_⟩
    · simpa only [List.map_append,List.map_cons,List.map_nil,List.map_ofFn,Function.comp_def] using row
    · intro p hp
      simp only [List.mem_append,List.mem_ofFn,List.mem_singleton] at hp
      rcases hp with ⟨i,rfl⟩ | rfl
      · exact (sz i).trans room
      · exact room
  have shaped (xs : List (Point c)) (l : ℕ) (t : view Fact c true xs l) :
      xs.Pairwise (· < ·) ∧ l < xs.length := by
    have T := (fact_shape t.1).1
    have sorted := T.1
    rw [List.pairwise_map] at sorted
    exact ⟨sorted,by simpa using T.2.2⟩
  obtain ⟨w,inc,pins,keeps⟩ :=
    reflect_shaped_diagram (view Fact d true) (view Fact c true) f v shaped
  have q0 : w (.inl false) = q := pins _ q rfl
  have z0 : w (.inl true) = z := pins _ z rfl
  refine ⟨fun i => (w (.inr i)).val,fun i => ?_,?_⟩
  · have edge := inc (.inl false) (.inr i) (show v (.inl false) < v (.inr i) from low i)
    rw [q0] at edge
    exact edge
  · have moved := (keeps keys 2 visible).1
    simpa [keys,List.map_ofFn,Function.comp_def,z0] using moved

/-- Any spare overlap yields actual suitable rows ending at its second
and first moved anchors, and at its critical point itself. The new
rows can use arbitrarily late first entries. -/
theorem spare_suitable_at_all_anchors {a e d c : Ordinal.{0}} (H : SpareOverlap a e d c) :
    ∃ z, e < z ∧ z < c ∧ ∀ q < a,
      RowEndsAbove 4 q z ∧ RowEndsAbove 4 q e ∧ RowEndsAbove 4 q a := by
  obtain ⟨ae,ed,f,fixed,hit,cap⟩ := H
  let A : Point d := ⟨a,ae.le.trans ed.le⟩
  let E : Point d := ⟨e,ed.le⟩
  let z := (f.fn E).val
  have ez : e < z := hit ▸ (map_lt f A E).2 ae
  have zc : z < c := cap ▸ (map_lt f E ⟨d,show d ≤ d from le_rfl⟩).2 ed
  let g := restrictView f E true
  have top := suitable_five_of_one_overlap ae ez g
    (fun p hp => fixed (liftPoint E p) hp) hit rfl
  refine ⟨z,ez,zc,fun q qa => ?_⟩
  let Q : Point d := ⟨q,qa.le.trans A.prop⟩
  have fixQ : (f.fn Q).val = q := fixed _ qa
  have start : RowEndsAbove 4 q z := by
    refine ⟨![a,a+1,e,e+1],?_ ,?_⟩
    · intro i
      fin_cases i
      exacts [qa,qa.trans (lt_add_one _),qa.trans ae,(qa.trans ae).trans (lt_add_one _)]
    · exact top
  have mid : RowEndsAbove 4 q e := by
    apply pullback_unmasked_row f Q E zc
    simpa only [fixQ] using start
  have head : RowEndsAbove 4 q a := by
    apply pullback_unmasked_row f Q A (show (f.fn A).val < c from hit.symm ▸ ez.trans zc)
    simpa only [fixQ,show (f.fn A).val = e from hit] using mid
  exact ⟨start,mid,head⟩

/-- The conclusion remains true even if the proposed extension's
target cap is *above* the least suitable roof. The two pinned images,
not the extension's terminal top, cause the obstruction. -/
theorem no_extension_of_first_suitable {a e d c z : Ordinal.{0}}
    (ae : a < e) (ed : e < d)
    (first : ∀ y < z, ¬ ∃ s : Fin 4 → Ordinal.{0}, Fact (List.ofFn s ++ [y]) 2)
    (f : Map Fact d c true) (fixed : ∀ x : Point d, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a,ae.le.trans ed.le⟩).val = e)
    (hit₂ : (f.fn ⟨e,ed.le⟩).val = z) (cap : (f.fn ⟨d,show d ≤ d from le_rfl⟩).val = c) :
    False := by
  let A : Point d := ⟨a,ae.le.trans ed.le⟩
  let E : Point d := ⟨e,ed.le⟩
  have ez := (map_lt f A E).2 ae
  change (f.fn A).val < (f.fn E).val at ez
  rw [show (f.fn A).val = e from hit,show (f.fn E).val = z from hit₂] at ez
  have zc : z < c := cap ▸ (hit₂ ▸ (map_lt f E ⟨d,show d ≤ d from le_rfl⟩).2 ed)
  let Q : Point d := ⟨0,show 0 ≤ d from zero_le⟩
  have qa : 0 < a := positive_first_move f A.prop (hit.symm ▸ ae)
  have fixQ : (f.fn Q).val = 0 := fixed _ qa
  have base := suitable_five_of_one_overlap ae
    (show e < (f.fn E).val from hit₂.symm ▸ ez) (restrictView f E true)
    (fun p hp => fixed (liftPoint E p) hp) hit rfl
  have starts : RowEndsAbove 4 (f.fn Q).val (f.fn E).val := by
    rw [fixQ,show (f.fn E).val = z from hit₂]
    refine ⟨![a,a+1,e,e+1],?_ ,?_⟩
    swap
    · change Fact [a,a+1,e,e+1,z] 2
      simpa only [show (f.fn E).val = z from hit₂] using base
    intro i
    fin_cases i
    exacts [qa,qa.trans (lt_add_one _),qa.trans ae,(qa.trans ae).trans (lt_add_one _)]
  obtain ⟨xs,_,row⟩ := pullback_unmasked_row f Q E (hit₂.symm ▸ zc) starts
  exact first e ez ⟨xs,row⟩

/-- A source with two readable points past e sees its own six-point
excess core. It has such rows already at each earlier successor. -/
theorem longer_spare_at_earlier_successors {a e d c : Ordinal.{0}}
    (ae : a < e) (ed : e+1 < d) (f : Map Fact d c true)
    (fix : ∀ x : Point d, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a,ae.le.trans ((lt_add_one e).trans ed).le⟩).val = e)
    (cap : (f.fn ⟨d,show d ≤ d from le_rfl⟩).val = c) (q : Ordinal.{0}) (qa : q < a) :
    RowEndsAbove 5 q (e+1) ∧ RowEndsAbove 5 q (a+1) := by
  have ed₀ := (lt_add_one e).trans ed
  have ad := ae.le.trans ed₀.le
  have move : a < (f.fn ⟨a,ad⟩).val := hit.symm ▸ ae
  have ae' : a+1 < e := by
    have one : (1 : Ordinal) < ω ^ (ω : Ordinal) :=
      one_lt_omega0.trans_le (right_le_opow ω one_lt_omega0)
    exact ((isNormal_add_right a).strictMono one).trans_le (hit ▸ critical_image_gap f ad move fix)
  let A1 : Point d := ⟨a+1,ae'.le.trans ed₀.le⟩
  let E1 : Point d := ⟨e+1,ed.le⟩
  let E : Point d := ⟨e,ed₀.le⟩
  let Q : Point d := ⟨q,qa.le.trans ad⟩
  let z := (f.fn E).val
  have E1z : (f.fn E1).val = z+1 := map_succ f ed.le
  have A1e : (f.fn A1).val = e+1 := (map_succ f A1.prop).trans (congrArg (·+1) hit)
  have z1c := (map_lt f E1 ⟨d,show d ≤ d from le_rfl⟩).2 ed
  change (f.fn E1).val < (f.fn ⟨d,show d ≤ d from le_rfl⟩).val at z1c
  rw [cap] at z1c
  have e1c : (f.fn A1).val < c := (map_lt f A1 E1).2
    ((ae').trans (lt_add_one _)) |>.trans z1c
  have q0 : (f.fn Q).val = q := fix _ qa
  have start : RowEndsAbove 5 (f.fn Q).val (f.fn E1).val := by
    rw [q0,E1z]
    refine ⟨![a,a+1,e,e+1,z],?_ ,excess_six_exact ae ed₀ f fix hit⟩
    have ez := (map_lt f ⟨a,ad⟩ E).2 ae
    change (f.fn ⟨a,ad⟩).val < z at ez
    rw [hit] at ez
    intro i
    fin_cases i
    exacts [qa,qa.trans (lt_add_one _),qa.trans ae,(qa.trans ae).trans (lt_add_one _),qa.trans (ae.trans ez)]
  have earlier := pullback_unmasked_row f Q E1 z1c start
  exact ⟨earlier,pullback_unmasked_row f Q A1 e1c (by rwa [q0,A1e])⟩

/-- No spare can occur when its high target has the least suitable top:
it has already produced a suitable row strictly below that target. -/
theorem no_spare_at_first_suitable {a e d c : Ordinal.{0}}
    (first : ∀ z < c, ¬ ∃ s : Fin 4 → Ordinal.{0}, Fact (List.ofFn s ++ [z]) 2) :
    ¬ SpareOverlap a e d c := by
  intro H
  obtain ⟨z,_,zc,found⟩ := spare_suitable_at_all_anchors H
  obtain ⟨ae,ed,f,_,hit,_⟩ := H
  have a0 := positive_first_move f (ae.le.trans ed.le) (hit.symm ▸ ae)
  obtain ⟨xs,_,row⟩ := (found 0 a0).1
  exact first z zc ⟨xs,row⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.pullback_unmasked_row
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.spare_suitable_at_all_anchors
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.no_spare_at_first_suitable

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.no_extension_of_first_suitable
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.longer_spare_at_earlier_successors
