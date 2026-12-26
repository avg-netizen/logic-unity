-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightPureCof; 116 of 134 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import Alexander313.Carlson.CoveringExtension
import LogicUnity.CrossRepo.DotWilkenHeightPure

/-! # DotWilkenHeightPureCof

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeightPure:
`cofinal_to_up`, `up_to_cofinal`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeightPure

open Classical Ordinal Alexander313.Carlson

open DotAnswerCoreWall

variable {r s : BinaryRow} {X Y : Finset O} {a b : O}

private theorem sup_bound (h : 0 < a) (hx : ∀ x ∈ X, x < a) :
    X.sup id < a := (Finset.sup_lt_iff h).2 hx

private theorem cofinal_partition {ι : Type*} [Fintype ι] (ha : 0 < a)
    (A : ι → O → Prop) (h : ∀ u < a, ∃ i, A i u)
    (mono : ∀ i {u v}, u ≤ v → A i v → A i u) :
    ∃ i, ∀ u < a, A i u := by
  classical
  by_contra no
  push Not at no
  choose bound hb hn using no
  let t := Finset.univ.sup bound
  have ht : t < a := (Finset.sup_lt_iff ha).2 fun i _ => hb i
  obtain ⟨i,hi⟩ := h t ht
  exact hn i (mono i (Finset.le_sup (Finset.mem_univ i)) hi)

private theorem cover_enum (f : O → O) (c : Cover 1 r s X Y f) :
    CoversStructure r s (X ∪ Y.image f)
      (Str.mk (X ∪ Y) r s).indexedFirst (Str.mk (X ∪ Y) r s).indexedSecond := by
  obtain ⟨m,h,e⟩ := cover_one.mp c
  have cc : Str.IsCovering (Str.mk (X ∪ Y) r s) r s f :=
    ⟨m, fun x hx y hy => (h x hx y hy).1, fun x hx y hy => (h x hx y hy).2⟩
  have eq : X.image f = X := by
    ext z
    simp only [Finset.mem_image]
    exact ⟨fun ⟨x,hx,hz⟩ => by rw [← hz, e x hx]; exact hx,
      fun hz => ⟨z,hz,e z hz⟩⟩
  simpa only [Finset.image_union,eq] using cc.coversStructure_image

private theorem enum_cover {T : Finset O} (src : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (dst : ∀ x ∈ X, ∀ y ∈ T, x < y)
    (c : CoversStructure r s (X ∪ T)
      (Str.mk (X ∪ Y) r s).indexedFirst (Str.mk (X ∪ Y) r s).indexedSecond) :
    ∃ f, Cover 1 r s X Y f ∧ ∀ y ∈ Y, f y ∈ T := by
  obtain ⟨f,hf,hx,hy⟩ := Str.exists_covering_extension_of_coversStructure
    (A := Str.mk (X ∪ Y) r s) (h := id)
    (fun _ hz => Finset.mem_union_left _ hz)
    (fun x hx z hz hzX => src x hx z ((Finset.mem_union.mp hz).resolve_left hzX))
    (fun _ _ _ _ h => h) dst (by simpa only [Finset.image_id] using c)
  refine ⟨f,cover_one.mpr ⟨hf.1,fun x hx y hy => ⟨hf.2.1 x hx y hy,hf.2.2 x hx y hy⟩, hx⟩,?_⟩
  intro y hyY
  apply hy y (Finset.mem_union_right _ hyY)
  exact fun hyX => (src y hyX y hyY).false

theorem cofinal_to_up (h : CofinalCondition r s a b) (ab : a ≤ b) (ha : 0 < a) :
    Up 1 r s a b := by
  intro X Y xa ya _ _ src cof u ub
  let P := Str.mk (X ∪ Y) r s
  have abs : CofinalCopies r s X P.indexedFirst P.indexedSecond a := by
    intro v va
    obtain ⟨f,c,hf⟩ := cof v va
    refine ⟨Y.image f,?_,cover_enum f c⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hf y hy
  let v := max u (X.sup id)
  have vb : v < b := max_lt ub ((sup_bound ha xa).trans_le ab)
  obtain ⟨T,hT,cT⟩ := h X xa _ P.indexedFirst P.indexedSecond abs v vb
  have dst (x) (hx : x ∈ X) (y) (hy : y ∈ T) : x < y :=
    ((Finset.le_sup (f:=id) hx : x ≤ X.sup id).trans (le_max_right _ _)).trans_lt (hT y hy).1
  obtain ⟨f,c,hf⟩ := enum_cover src dst cT
  exact ⟨f,c,fun y hy => ⟨(le_max_left _ _).trans_lt (hT _ (hf y hy)).1,
    (hT _ (hf y hy)).2⟩⟩

private abbrev Tables (n : ℕ) := (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool)

private noncomputable def table (F : Finset O) (n : ℕ) (h : F.card = n) (r s : BinaryRow) :
    Tables n := (fun i j => decide (r (F.orderEmbOfFin h i) (F.orderEmbOfFin h j)),
      fun i j => decide (s (F.orderEmbOfFin h i) (F.orderEmbOfFin h j)))

theorem up_to_cofinal (ab : a ≤ b) (ha : 0 < a) (h : Up 1 r s a b) :
    CofinalCondition r s a b := by
  classical
  intro X xa n P Q hc
  let Good (T : Tables n) (v : O) := ∃ Y : Finset O,
    (∀ y ∈ Y, max v (X.sup id) < y ∧ y < a) ∧
    ∃ e : (X ∪ Y).card = n, table (X ∪ Y) n e r s = T ∧
      ∀ i j, (P i j → T.1 i j = true) ∧ (Q i j → T.2 i j = true)
  have all (v) (hv : v < a) : ∃ T, Good T v := by
    obtain ⟨Y,hy,e,hr⟩ := hc (max v (X.sup id)) (max_lt hv (sup_bound ha xa))
    refine ⟨table (X ∪ Y) n e r s, Y,hy,e,rfl,?_⟩
    intro i j
    exact ⟨fun p => by simpa [table] using (hr i j).1 p,
      fun q => by simpa [table] using (hr i j).2 q⟩
  obtain ⟨T,hT⟩ := cofinal_partition ha Good all
    (fun T u v uv ⟨Y,hy,e,he,hr⟩ => ⟨Y,fun y my =>
      ⟨(max_le_max uv le_rfl).trans_lt (hy y my).1,(hy y my).2⟩,e,he,hr⟩)
  obtain ⟨Y,hy,e,he,hpq⟩ := hT 0 ha
  have src (x) (hx : x ∈ X) (y) (my : y ∈ Y) : x < y :=
    ((Finset.le_sup (f:=id) hx : x ≤ X.sup id).trans (le_max_right _ _)).trans_lt (hy y my).1
  let A := Str.mk (X ∪ Y) r s
  have ti (i j : Fin n) :
      (r ((X ∪ Y).orderEmbOfFin e i) ((X ∪ Y).orderEmbOfFin e j) ↔ T.1 i j = true) ∧
      (s ((X ∪ Y).orderEmbOfFin e i) ((X ∪ Y).orderEmbOfFin e j) ↔ T.2 i j = true) := by
    subst T
    simp [table]
  have co : Cof 1 r s X Y a := by
    intro v va
    obtain ⟨Z,hz,ez,hez,_⟩ := hT v va
    have dst (x) (hx : x ∈ X) (z) (mz : z ∈ Z) : x < z :=
      ((Finset.le_sup (f:=id) hx : x ≤ X.sup id).trans (le_max_right _ _)).trans_lt (hz z mz).1
    have iz (i j : Fin n) : (T.1 i j = true ↔
        r ((X ∪ Z).orderEmbOfFin ez i) ((X ∪ Z).orderEmbOfFin ez j)) ∧
        (T.2 i j = true ↔ s ((X ∪ Z).orderEmbOfFin ez i) ((X ∪ Z).orderEmbOfFin ez j)) := by
      rw [← hez]
      simp [table]
    have cz : CoversStructure r s (X ∪ Z) A.indexedFirst A.indexedSecond := by
      subst n
      exact ⟨ez,fun i j => ⟨fun u => (iz i j).1.mp ((ti i j).1.mp u),
        fun u => (iz i j).2.mp ((ti i j).2.mp u)⟩⟩
    obtain ⟨f,cf,hf⟩ := enum_cover src dst cz
    exact ⟨f,cf,fun y my => ⟨(le_max_left _ _).trans_lt (hz _ (hf y my)).1,(hz _ (hf y my)).2⟩⟩
  intro v vb
  obtain ⟨f,cf,hf⟩ := h X Y xa (fun y my => (hy y my).2) (closed_one _) (closed_one _)
    src co v vb
  obtain ⟨ef,hrel⟩ := cover_enum f cf
  refine ⟨Y.image f,?_, ef.trans e,?_⟩
  · intro z hz
    obtain ⟨y,my,rfl⟩ := Finset.mem_image.mp hz
    exact hf y my
  · subst n
    exact fun i j => ⟨fun hp => (hrel i j).1 ((ti i j).1.mpr (hpq i j |>.1 hp)),
      fun hq => (hrel i j).2 ((ti i j).2.mpr (hpq i j |>.2 hq))⟩

end LogicUnity.CrossRepo.DotWilkenHeightPure
