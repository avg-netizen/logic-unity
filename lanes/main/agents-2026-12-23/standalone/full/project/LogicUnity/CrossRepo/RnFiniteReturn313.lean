-- Origin: logic-unity, module LogicUnity.CrossRepo.RnFiniteReturn313; 187 of 203 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import LogicUnity.CrossRepo.RnShiftRules313
import LogicUnity.CrossRepo.RnSplice313

/-! # RnFiniteReturn313

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCoreConverse313:
`finite_return`.
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnCoreConverse313

open Alexander313.Carlson

open RnShift313 (Frame Spread Live)

variable {a b : O} {U G : Finset O} {f : O → O}

def carrier (U : Finset O) (f : O → O) (b : O) := U ∪ (U.filter (· < b)).image f

/-- Start with the ordinary downward copy and send the copied interval
back to its originals. Split the old tail at the extent of the first
relation from a. The endpoint links of the downward rule determine which
edges can cross this split. -/
theorem Block.frame (D : Block .two U a b f) (ab : a < b) (r : R2 a b) :
    ∃ d h, Frame a b (Str.ofOrdinals (carrier U f b)) d h ∧
      (∀ x ∈ U, x < b → h (f x) = x) ∧ (∀ x ∈ carrier U f b, d x ≤ 1 ↔ x < a) ∧
      (∀ x ∈ carrier U f b, d x = 0 → h x = x) ∧
      (∀ x ∈ carrier U f b, d x ≤ 1 → h x < b) ∧ d a = 2 := by
  classical
  let S := carrier U f b
  have pre (z) (hz : z ∈ S ∧ z < a) : ∃ x ∈ U, x < b ∧ f x = z := by
    rcases Finset.mem_union.mp hz.1 with h|h
    · exact ⟨z,h,hz.2.trans ab,D.fixed z h hz.2⟩
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h
    exact ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2,e⟩
  let h (z) := if e : z ∈ S ∧ z < a then (pre z e).choose else b
  have inv (z) (hz : z ∈ S) (l : z < a) : h z ∈ U ∧ h z < b ∧ f (h z) = z := by
    simp only [h,dif_pos (And.intro hz l)]
    exact (pre _ ⟨hz,l⟩).choose_spec
  have fix (x) (hx : x ∈ U) (l : x < b) : h (f x) = x := by
    have m : f x ∈ S := Finset.mem_union_right _
      (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hx,l⟩))
    obtain ⟨u,n,w⟩ := inv _ m (D.low _ hx l)
    exact le_antisymm (le_of_not_gt fun t => w.not_gt ((D.lt hx l u n).mpr t))
      (le_of_not_gt fun t => w.not_lt ((D.lt u n hx l).mpr t))
  have high (x) (l : a ≤ x) : h x = b := dif_neg fun t => l.not_gt t.2
  have old (x) (hx : x ∈ S) (l : a ≤ x) : x ∈ U := by
    rcases Finset.mem_union.mp hx with u|u
    · exact u
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp u
    exact (l.not_gt (D.low y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)).elim
  let d (x : O) : ℕ := if x < a then (if h x < a then 0 else 1)
    else if R1 a x then 2 else 3
  have low (x) : d x ≤ 1 ↔ x < a := by
    by_cases l : x < a <;> simp only [d,l,↓reduceIte] <;> split <;> decide
  have zero (x) (hx : x ∈ S) (e : d x = 0) : h x = x := by
    have l := (low x).mp (e.le.trans (by decide : 0 ≤ 1))
    have i := inv _ hx l
    have j : h x < a := by by_contra n; simp [d,l,n] at e
    exact (D.fixed _ i.1 j).symm.trans i.2.2
  have mid (x) (e : d x = 1) : a ≤ h x := by
    have l := (low x).mp e.le
    exact le_of_not_gt fun n => by simp [d,l,n] at e
  have act (x) (l : a ≤ x) : d x ≤ 2 ↔ R1 a x := by
    by_cases u : R1 a x <;> simp [d,l.not_gt,u]
  have ord (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : d y ≤ 1) (l : x < y) : h x < h y := by
    have t := (low y).mp e
    obtain ⟨u,n,w⟩ := inv _ hx (l.trans t)
    obtain ⟨v,m,k⟩ := inv _ hy t
    exact (D.lt u n v m).mp (by rwa [w,k])
  have mono (x) (hx : x ∈ S) (y) (hy : y ∈ S) (l : x ≤ y) : d x ≤ d y := by
    rcases l.lt_or_eq with t|rfl
    swap
    · exact le_rfl
    rcases lt_or_ge y a with u|u
    · have o := ord _ hx _ hy ((low y).mpr u) t
      simp only [d,if_pos u,if_pos (t.trans u)]
      split_ifs <;> first | decide | order
    · rcases lt_or_ge x a with n|n
      · exact ((low _).mpr n).trans (by have := mt (low _).mp u.not_gt; omega)
      by_cases e : R1 a y
      · simp [d,n.not_gt,u.not_gt,e,R1_between e n l]
      · simp [d,n.not_gt,u.not_gt,e]; split <;> decide
  have one (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : R1 x y) : R1 (h x) (h y) := by
    rcases lt_or_ge y a with l|l
    · obtain ⟨u,n,w⟩ := inv _ hx ((R1_le e).trans_lt l)
      obtain ⟨v,m,k⟩ := inv _ hy l
      exact (D.one u n v m).mp (by rwa [w,k])
    rw [high _ l]
    rcases lt_or_ge x a with n|n
    · obtain ⟨u,w,v⟩ := inv _ hx n
      rcases lt_or_ge (h x) a with t|t
      · rw [← D.fixed _ u t,v]
        exact R1_trans (R1_between e n.le l) (R2_R1 r)
      · exact ((D.link _ u t w).mp (by rw [v]; exact R1_between e n.le l)).2
    · rw [high _ n]; exact R1_refl _
  have stop (x) (hx : x ∈ S) (y) (hy : y ∈ S) (u : d x = 1) (l : a ≤ y) :=
    D.cross _ (inv _ hx ((low x).mp u.le)).1 (mid x u)
      (inv _ hx ((low x).mp u.le)).2.1 y (old y hy l) l
  have two (x) (hx : x ∈ S) (y) (hy : y ∈ S) (n : d y ≤ 2) (e : R2 x y) : R2 (h x) (h y) := by
    rcases lt_or_ge y a with l|l
    · obtain ⟨u,n,w⟩ := inv _ hx ((R2_le e).trans_lt l)
      obtain ⟨v,m,k⟩ := inv _ hy l
      exact (D.two u n v m).mp (by rwa [w,k])
    rw [high _ l]
    rcases lt_or_ge x a with t|t
    · have dx := (low x).mpr t
      rcases (show d x = 0 ∨ d x = 1 by omega) with u|u
      · rw [zero _ hx u]
        exact R2_trans (R2_respects_R1 e t.le ((act y l).mp n)) r
      · exact ((stop x hx y hy u l).2 (by rwa [(inv _ hx t).2.2])).elim
    · rw [high _ t]; exact R2_refl _
  refine ⟨d,h,⟨RnShift313.firstPos ab (R2_R1 r),ab,r,mono,?_,?_,?_,ord,one,two,?_,?_,?_⟩,
    fix,fun x _ => low x,zero,fun x hx e => (inv _ hx ((low x).mp e)).2.1,by simp [d,R1_refl]⟩
  · intro x hx e
    rw [zero _ hx e]; exact (low x).mp (by omega)
  · exact fun x hx e => (inv _ hx ((low x).mp e.le)).2.1
  · exact fun x _ l => high x (le_of_not_gt fun t => by have := (low x).mpr t; omega)
  · intro x hx y hy u n e
    exact (stop x hx y hy u (le_of_not_gt fun t => by have := (low y).mpr t; omega)).2
      (by rwa [(inv x hx ((low x).mp u.le)).2.2])
  · intro x hx y hy u e
    rcases lt_or_ge y a with l|l
    · exact ((low y).mpr l).trans (by decide)
    · exact (act y l).mpr ((stop x hx y hy u l).1 (by rwa [(inv x hx ((low x).mp u.le)).2.2]))
  · intro ξ l
    refine ⟨id,⟨fun _ _ _ _ e => e,fun _ _ _ _ e => e,fun _ _ _ _ e => e⟩,
      fun x hx e => (zero x hx e).symm,fun x _ => (low x).mp,?_,?_⟩
    · exact fun x _ n => l.trans_le (le_of_not_gt fun t => by have := (low x).mpr t; omega)
    · intro x _ n y ay yx
      have ax := ay.trans yx
      exact R1_between ((act x ax).mp n.le) ay yx

/-- Generate the finite extension, shift the copied block, then realize
the resulting positive map exactly by restoring the old upper tail. -/
theorem Block.returnMap (D : Block .two U a b f) (ab : a < b) (r : R2 a b)
    (hu : IsominimalOrdinalSet U) (ha : a ∈ U) (hb : b ∈ U)
    (low : ∀ x ∈ G, x < a) (mem : ∀ x ∈ U, x < b → f x ∈ G) :
    ∃ u : O → O, (∀ x ∈ G, u x < b) ∧ (∀ x ∈ U, x < b → u (f x) = x) ∧ ExactOn G u := by
  obtain ⟨d,h,F,fix,zone,_,_,da⟩ := D.frame ab r
  let S := carrier U f b
  let W := S ∪ G
  have as' : a ∈ S := Finset.mem_union_left _ ha
  have sw : S ⊆ W := Finset.subset_union_left
  have gw : G ⊆ W := Finset.subset_union_right
  have gen : (Str.ofOrdinals S).Generates (Str.ofOrdinals W) := by
    apply D.minimal.generates sw
    intro x hx
    rcases Finset.mem_union.mp hx with l|l
    · exact ⟨x,l,le_rfl⟩
    · exact ⟨a,as',(low x l).le⟩
  obtain ⟨m,j⟩ := RnShift313.generatesShift gen d h F (fun _ => 0) (fun _ _ _ e => e)
  obtain ⟨t,H,old,_⟩ := F.extend gen.continuous gen.target_pattern gen.cofinallyValid j
  have da' : RnShift313.placed (Str.ofOrdinals S) d a = 2 :=
    (RnShift313.atOld as').trans da
  have ta : t a = b := H.high _ (sw as') da'.ge
  obtain ⟨v,c,lo,keep,_⟩ := H.below gen.target_pattern (sw as') da'.le
    (by rw [ta]; exact F.pos.trans ab)
  have sub : G ⊆ W.filter (· < a) := fun x hx => Finset.mem_filter.mpr ⟨gw hx,low x hx⟩
  have cov : (Str.ofOrdinals G).CoveringR v :=
    ⟨fun x hx y hy => c.1 _ (sub hx) _ (sub hy),
      fun x hx y hy => c.2.1 _ (sub hx) _ (sub hy),
      fun x hx y hy => c.2.2 _ (sub hx) _ (sub hy)⟩
  apply exact_return D ab hu hb low mem cov (fun x hx => (lo x (gw hx) (low x hx)).trans_eq ta)
  intro x hx l
  have e : f x ∈ S := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,l⟩))
  have dx := (zone _ e).mpr (D.low _ hx l)
  rw [keep _ (sw e) (D.low _ hx l) ((RnShift313.atOld e).le.trans dx),old _ e,fix x hx l]

/-- Wilken's entire finite extension test, evaluated with Carlson's relations. -/
theorem finite_return (hb : b < coreBound) (r : R2 a b)
    (F : Finset O) (hF : ∀ x ∈ F, x < b) :
    ∃ f : O → O, (∀ x ∈ F, f x < a) ∧ (∀ x ∈ F, x < a → f x = x) ∧ ExactOn F f ∧
      ∀ G : Finset O, (∀ x ∈ G, x < a) → (∀ x ∈ F, f x ∈ G) →
        ∃ u : O → O, (∀ x ∈ G, u x < b) ∧ (∀ x ∈ F, u (f x) = x) ∧ ExactOn G u := by
  rcases (R2_le r).lt_or_eq with ab|rfl
  swap
  · exact ⟨id,hF,fun _ _ _ => rfl,fun _ _ _ _ => ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩,
      fun _ l _ => ⟨id,l,fun _ _ => rfl,fun _ _ _ _ => ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩⟩⟩
  obtain ⟨U,hU,hu⟩ := support (insert a (insert b F)) (by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact ab.trans hb
    · exact hb
    · exact (hF x hx).trans hb)
  have sub : F ⊆ U := fun _ h => hU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have am : a ∈ U := hU (by simp)
  have bm : b ∈ U := hU (by simp)
  obtain ⟨f,D⟩ := downward (k := .two) hu am bm ab r
  refine ⟨f,fun x hx => D.low x (sub hx) (hF x hx),fun x hx => D.fixed x (sub hx),
    fun x hx y hy => D.exactOn x (Finset.mem_filter.mpr ⟨sub hx,hF x hx⟩)
      y (Finset.mem_filter.mpr ⟨sub hy,hF y hy⟩),?_⟩
  intro G hG _
  let V := G ∪ (U.filter (· < b)).image f
  have lo : ∀ x ∈ V, x < a := by
    intro x hx
    rcases Finset.mem_union.mp hx with l|l
    · exact hG x l
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp l
    exact D.low _ (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  obtain ⟨u,m,w,e⟩ := D.returnMap ab r hu am bm lo (fun _ hx l =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hx,l⟩)))
  have gs : G ⊆ V := Finset.subset_union_left
  exact ⟨u,fun x hx => m _ (gs hx),fun x hx => w _ (sub hx) (hF x hx),
    fun x hx y hy => e x (gs hx) y (gs hy)⟩

end LogicUnity.CrossRepo.RnCoreConverse313

end
