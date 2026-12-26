-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreGenRef; 262 of 291 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadCoreGenList
import LogicUnity.CrossRepo.RoadFreeExtRefl

/-!
# From reflection in a set of ordinals to reflection of templates

If the relations on `H` reflect inside `H` (`Rl`, `Ul`), then the structure `strOf S H` reflects templates (`Ref1`, `Ref2`, `Up` of `RoadFree`).
-/

namespace LogicUnity.CrossRepo.RoadCoreGen

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore

open RoadFree (Pt Str Laws Tm Rea Ref1 Ref2 Refl2 Bel Cop ev il ir single_lt_single map_lt_on map_le_on pt_single single_le_cons lt_single map_ev par_finite par_mem)

variable {S : Rows} {H : Set O} {X Y Z : Finset O} {a b x y : O} {h φ : O → O} {l l' : List O} {m : Prop}

lemma strOf_pi (h : Pt {x | x ∈ H ∧ Ind x} l) : Pt IS l := h.mono fun _ h => h.2

/-- The finite closed set of a finite set of lists. -/
noncomputable def clsW (W : Finset (List O)) : Finset O := W.biUnion cls

lemma clsW_closed {W : Finset (List O)} (hW : ∀ w ∈ W, Pt IS w) : AddClosed (clsW W : Set O) := biUnion_closed fun w hw => cls_closed (hW w hw)

lemma mem_clsW {W : Finset (List O)} : x ∈ clsW W ↔ ∃ w ∈ W, x ∈ cls w := Finset.mem_biUnion

lemma split_at (Z : Finset O) (a : O) : Z.filter (· < a) ∪ Z.filter (a ≤ ·) = Z := by
  ext x; simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · exact fun h => (lt_or_ge x a).imp (fun l => ⟨h, l⟩) fun l => ⟨h, l⟩

/-- A covering of a closed set carries a realized template along. -/
lemma rea_of_acov (hS : presents (· ≤ 2) true S) (c : Cl H) {P : Tm O} {g : Fin P.n → O} (hg : Rea (strOf S H) P id g) (hZ : AddClosed (Z : Set O))
    (k : ACov S 0 Z h) (gZ : ∀ i, g i ∈ Z) (tZ : ∀ i t, (i, t) ∈ P.P1 → (t.map (ev id g)).sum ∈ Z) (pZ : ∀ p, P.Par p → p ∈ Z ∧ h p = p)
    (hH : ∀ x ∈ Z, h x ∈ H)
    (r1 : ∀ i t, (i, t) ∈ P.P1 → S 1 (h (g i)) (h (t.map (ev id g)).sum)) (r2 : ∀ i j, (i, j) ∈ P.P2 → S 2 (h (g i)) (h (g j)))
    (rx : ∀ x i, (x, i) ∈ P.Px → S 2 (h x) (h (g i))) : Rea (strOf S H) P id fun i => h (g i) := by
  have L := strOf_laws hS H
  have mem : ∀ i, h (g i) ∈ (strOf S H).E := fun i => ⟨hH _ (gZ i), k.ind _ (gZ i) (hg.mem i).2⟩
  refine ⟨fun i j ij => k.mono _ (gZ i) _ (gZ j) (hg.mono ij), mem, fun i t ht => ?_, fun i j ij => ?_, fun x i hx => ?_⟩
  · have q := hg.r1 i t ht
    have e : t.map (ev id fun i => h (g i)) = (t.map (ev id g)).map h :=
      (map_ev (fun x hx => (pZ x (.inr ⟨i, t, ht, hx⟩)).2) fun _ => rfl).symm
    have eZ : ∀ e ∈ t.map (ev id g), e ∈ Z ∧ Ind e := fun e he => by
      have := nf_mem hZ (tZ i t ht) e
      rw [nf_eq (strOf_pi q.2.1)] at this
      exact ⟨this he, (q.2.1.1 e he).2⟩
    have es : h (t.map (ev id g)).sum = ((t.map (ev id g)).map h).sum := by
      rw [acov_lift hZ k _ (tZ i t ht), lift, nf_eq (strOf_pi q.2.1)]
    have m : ∀ x ∈ {e | e ∈ Z ∧ Ind e}, ∀ y ∈ {e | e ∈ Z ∧ Ind e}, x < y → h x < h y := fun x hx y hy => k.mono x hx.1 y hy.1
    rw [e]
    refine ⟨mem i, Pt.map (E := {e | e ∈ Z ∧ Ind e}) ⟨eZ, q.2.1.2⟩ m fun x hx => ⟨hH x hx.1, k.ind x hx.1 hx.2⟩, ?_, ?_⟩
    · exact map_lt_on (l := [g i]) m (by simpa using ⟨gZ i, (hg.mem i).2⟩) eZ q.2.2.1
    · rw [← es]; exact r1 i t ht
  · exact ⟨mem i, mem j, k.mono _ (gZ i) _ (gZ j) (hg.r2 i j ij).2.2.1, r2 i j ij⟩
  · have p := pZ x (.inl ⟨i, hx⟩)
    have q := hg.rx x i hx
    have := rx x i hx
    have l := k.mono _ p.1 _ (gZ i) q.2.2.1
    rw [p.2] at this l
    exact ⟨q.1, mem i, l, this⟩

theorem ref_of_rl (hS : presents (· ≤ 2) true S) (c : Cl H) (q : Rl m S H a b) (ha : a ∈ H) (ia : Ind a) (ab : a < b) {lb : List O}
    (hlb : Pt (strOf S H).E lb) (eb : lb.sum = b) (P : Tm O) (hPa : ∀ x, P.Par x → x < a) (g : Fin P.n → O) (hg : Rea (strOf S H) P id g)
    (hgb : ∀ i, a ≤ g i ∧ [g i] < lb) (ht : ∀ i t, (i, t) ∈ P.P1 → t.map (ev id g) < lb) (F' : Finset O) (hF' : Bel (strOf S H) a F') :
    ∃ g', Cop (strOf S H) P a F' g' ∧ ∀ i, m → S 1 (g i) b → S 1 (g' i) a := by
  have L := strOf_laws hS H
  obtain ⟨F, hF⟩ := par_finite P
  let W : Finset (List O) := (F ∪ F').image (fun p => [p]) ∪ Finset.univ.image (fun i => [g i]) ∪ P.P1.image fun p => p.2.map (ev id g)
  have pF : ∀ p ∈ F ∪ F', p ∈ (strOf S H).E ∧ p < a := fun p hp => by
    rcases Finset.mem_union.1 hp with h | h
    · exact ⟨par_mem L hg ((hF p).1 h), hPa p ((hF p).1 h)⟩
    · exact hF' p h
  have w1 : ∀ p ∈ F ∪ F', [p] ∈ W := fun p hp => by
    simp only [W, Finset.mem_union, Finset.mem_image]; exact .inl (.inl ⟨p, by simpa using hp, rfl⟩)
  have w2 : ∀ i, [g i] ∈ W := fun i => by
    simp only [W, Finset.mem_union, Finset.mem_image]; exact .inl (.inr ⟨i, Finset.mem_univ _, rfl⟩)
  have w3 : ∀ i t, (i, t) ∈ P.P1 → t.map (ev id g) ∈ W := fun i t h => by
    simp only [W, Finset.mem_union, Finset.mem_image]; exact .inr ⟨(i, t), h, rfl⟩
  have hW : ∀ w ∈ W, Pt (strOf S H).E w ∧ w.sum < b := fun w hw => by
    simp only [W, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with (⟨p, hp, rfl⟩ | ⟨i, -, rfl⟩) | ⟨⟨i, t⟩, h, rfl⟩
    · have := pF p (by simpa using hp)
      exact ⟨pt_single.2 this.1, by simpa using this.2.trans ab⟩
    · refine ⟨pt_single.2 (hg.mem i), ?_⟩
      rw [← eb]; exact sum_lt_sum (strOf_pi (pt_single.2 (hg.mem i))) (strOf_pi hlb) (hgb i).2
    · have := (hg.r1 i t h).2.1
      refine ⟨this, ?_⟩
      rw [← eb]; exact sum_lt_sum (strOf_pi this) (strOf_pi hlb) (ht i t h)
  let Z := clsW W
  have hZ : AddClosed (Z : Set O) := clsW_closed fun w hw => strOf_pi (hW w hw).1
  have mZ : ∀ w ∈ W, w.sum ∈ Z := fun w hw => mem_clsW.2 ⟨w, hw, sum_mem_cls w⟩
  have zH : ∀ x ∈ Z, x ∈ H ∧ x < b := fun x hx => by
    obtain ⟨w, hw, h⟩ := mem_clsW.1 hx
    have := cls_nf (strOf_pi (hW w hw).1) x h
    refine ⟨?_, this.2.trans_lt (hW w hw).2⟩
    rw [c.eq_sums]; exact fun e he => (hW w hw).1.1 e (this.1 e he)
  obtain ⟨h, k, h1, h2⟩ := q (Z.filter (· < a)) (Z.filter (a ≤ ·)) (fun x hx => ⟨(zH x (Finset.mem_filter.1 hx).1).1, (Finset.mem_filter.1 hx).2⟩)
    (fun x hx => ⟨(zH x (Finset.mem_filter.1 hx).1).1, (Finset.mem_filter.1 hx).2, (zH x (Finset.mem_filter.1 hx).1).2⟩) (by rw [split_at]; exact hZ)
  rw [split_at] at k
  have pZ : ∀ p ∈ F ∪ F', p ∈ Z ∧ h p = p := fun p hp => by
    have := mZ _ (w1 p hp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at this
    exact ⟨this, h1 p (Finset.mem_filter.2 ⟨this, (pF p hp).2⟩)⟩
  have gZ : ∀ i, g i ∈ Z := fun i => by simpa using mZ _ (w2 i)
  have gY : ∀ i, g i ∈ Z.filter (a ≤ ·) := fun i => Finset.mem_filter.2 ⟨gZ i, (hgb i).1⟩
  have k0 : ACov S 0 Z h := ⟨k.mono, k.zero, k.add, k.ind, fun _ _ _ _ k k1 k2 => by omega⟩
  refine ⟨fun i => h (g i), ⟨rea_of_acov hS c hg hZ k0 gZ (fun i t h => mZ _ (w3 i t h))
    (fun p hp => pZ p (Finset.mem_union_left _ ((hF p).2 hp))) (fun x hx => ?_) (fun i t h => ?_) (fun i j h => ?_) fun x i h => ?_,
    fun i => ⟨(h2 _ (gY i)).2.2.1, fun p hp => (h2 _ (gY i)).2.1 p (Finset.mem_filter.2 ⟨(pZ p (Finset.mem_union_right _ hp)).1, (hF' p hp).2⟩)⟩⟩,
    fun i => (h2 _ (gY i)).2.2.2⟩
  · rcases lt_or_ge x a with l | l
    · rw [h1 x (Finset.mem_filter.2 ⟨hx, l⟩)]; exact (zH x hx).1
    · exact (h2 x (Finset.mem_filter.2 ⟨hx, l⟩)).1
  · exact k.row _ (gZ i) _ (mZ _ (w3 i t h)) 1 le_rfl one_le_two (hg.r1 i t h).2.2.2
  · exact k.row _ (gZ i) _ (gZ j) 2 one_le_two le_rfl (hg.r2 i j h).2.2.2
  · exact k.row _ (pZ x (Finset.mem_union_left _ ((hF x).2 (.inl ⟨i, h⟩)))).1 _ (gZ i) 2 one_le_two le_rfl (hg.rx x i h).2.2.2

/-- `Ul` for structures whose old points are points of `H` already. -/
def UlI (S : Rows) (H : Set O) (a b : O) : Prop := ∀ (Z₀ Z₁ : Finset O) (T : Rows), AddClosed ((Z₀ ∪ Z₁ : Finset O) : Set O) →
  (∀ x ∈ Z₀, ∀ y ∈ Z₁, ¬ T 1 x y) → (∀ z ∈ Z₀, z ∈ H ∧ z < a) → Cf S H Z₀ Z₁ T id a → Cf S H Z₀ Z₁ T id b

theorem up_of_ul (hS : presents (· ≤ 2) true S) (c : Cl H) (q : UlI S H a b) (ha : a ∈ H) (ia : Ind a) (ib : Ind b) (b0 : 0 < b) :
    RoadFree.Up (strOf S H) a b := by
  have L := strOf_laws hS H
  intro P hPa co G hG
  obtain ⟨F, hF⟩ := par_finite P
  obtain ⟨g₁, hg₁, -⟩ := co ∅ (by simp [Bel])
  have pF : ∀ p ∈ F, p ∈ (strOf S H).E ∧ p < a := fun p hp => ⟨par_mem L hg₁ ((hF p).1 hp), hPa p ((hF p).1 hp)⟩
  obtain ⟨g, hg, hgF⟩ := co F pF
  let W : Finset (List O) := F.image (fun p => [p]) ∪ Finset.univ.image (fun i => [g i]) ∪ P.P1.image fun p => p.2.map (ev id g)
  have w1 : ∀ p ∈ F, [p] ∈ W := fun p hp => by
    simp only [W, Finset.mem_union, Finset.mem_image]; exact .inl (.inl ⟨p, hp, rfl⟩)
  have w2 : ∀ i, [g i] ∈ W := fun i => by
    simp only [W, Finset.mem_union, Finset.mem_image]; exact .inl (.inr ⟨i, Finset.mem_univ _, rfl⟩)
  have w3 : ∀ i t, (i, t) ∈ P.P1 → t.map (ev id g) ∈ W := fun i t h => by
    simp only [W, Finset.mem_union, Finset.mem_image]; exact .inr ⟨(i, t), h, rfl⟩
  have hW : ∀ w ∈ W, Pt (strOf S H).E w ∧ ∀ e ∈ w, e ∈ F ∨ ∃ i, e = g i := fun w hw => by
    simp only [W, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with (⟨p, hp, rfl⟩ | ⟨i, -, rfl⟩) | ⟨⟨i, t⟩, h, rfl⟩
    · exact ⟨pt_single.2 (pF p hp).1, by simp [hp]⟩
    · exact ⟨pt_single.2 (hg.mem i), by simp⟩
    · refine ⟨(hg.r1 i t h).2.1, fun e he => ?_⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
      induction z using Lex.rec with | _ z =>
      rcases z with x | j
      · exact .inl ((hF x).2 (.inr ⟨i, t, h, hz⟩))
      · exact .inr ⟨j, rfl⟩
  let Z := clsW W
  have hZ : AddClosed (Z : Set O) := clsW_closed fun w hw => strOf_pi (hW w hw).1
  have mZ : ∀ w ∈ W, w.sum ∈ Z := fun w hw => mem_clsW.2 ⟨w, hw, sum_mem_cls w⟩
  have ent : ∀ x ∈ Z, ∀ e ∈ nf x, e ∈ (strOf S H).E ∧ (e ∈ F ∨ ∃ i, e = g i) := fun x hx e he => by
    obtain ⟨w, hw, h⟩ := mem_clsW.1 hx
    have := (cls_nf (strOf_pi (hW w hw).1) x h).1 e he
    exact ⟨(hW w hw).1.1 e this, (hW w hw).2 e this⟩
  have gnF : ∀ i, g i ∉ F := fun i h => ((hgF i).2 _ h).false
  let Q : O → Prop := fun x => ∀ e ∈ nf x, e ∈ F
  let T : Rows := fun k x y => (k = 1 ∧ ∃ i t, (i, t) ∈ P.P1 ∧ x = g i ∧ y = (t.map (ev id g)).sum) ∨
    (k = 2 ∧ ((∃ i j, (i, j) ∈ P.P2 ∧ x = g i ∧ y = g j) ∨ ∃ i, (x, i) ∈ P.Px ∧ y = g i))
  have eZ : Z.filter Q ∪ Z.filter (fun x => ¬ Q x) = Z := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · exact fun h => (Classical.em (Q x)).imp (fun l => ⟨h, l⟩) fun l => ⟨h, l⟩
  have gZ : ∀ i, g i ∈ Z := fun i => by simpa using mZ _ (w2 i)
  have pZ : ∀ p ∈ F, p ∈ Z := fun p hp => by simpa using mZ _ (w1 p hp)
  have gQ : ∀ i, ¬ Q (g i) := fun i h => gnF i (h _ (by rw [nf_ind (hg.mem i).2]; simp))
  have zH : ∀ x ∈ Z, x ∈ H := fun x hx => by rw [c.eq_sums]; exact fun e he => (ent x hx e he).1
  have low : Cf S H (Z.filter Q) (Z.filter fun x => ¬ Q x) T id a := by
    intro δ hδ δa
    have hD : Bel (strOf S H) a (F ∪ (nf δ).toFinset) := fun e he => by
      rcases Finset.mem_union.1 he with h | h
      · exact pF e h
      · have h := List.mem_toFinset.1 h
        exact ⟨⟨nf_mem c.closed hδ e h, (nf_pt δ).1 e h⟩, (nf_le h).trans_lt δa⟩
    obtain ⟨g', hg', hl⟩ := co _ hD
    have gF : ∀ i, ∀ p ∈ F, p < g' i := fun i p hp => (hl i).2 p (Finset.mem_union_left _ hp)
    have gδ : ∀ i, δ < g' i := fun i => by
      rw [← nf_sum δ]
      exact sum_lt_ind (hg'.mem i).2 _ fun e he => (hl i).2 e (Finset.mem_union_right _ (List.mem_toFinset.2 he))
    let φ : O → O := fun e => if q : ∃ i, e = g i then g' q.choose else e
    have φg : ∀ i, φ (g i) = g' i := fun i => by
      have q : ∃ j, g i = g j := ⟨i, rfl⟩
      simp only [φ, dif_pos q]; rw [hg.mono.injective q.choose_spec.symm]
    have φF : ∀ p ∈ F, φ p = p := fun p hp => by
      have q : ¬ ∃ j, p = g j := by rintro ⟨j, rfl⟩; exact gnF j hp
      simp only [φ, dif_neg q]
    have φa : ∀ e ∈ Z, Ind e → (φ e ∈ (strOf S H).E ∧ φ e < a) := fun e he hi => by
      rcases (ent e he e (by rw [nf_ind hi]; simp)).2 with h | ⟨i, rfl⟩
      · rw [φF e h]; exact pF e h
      · rw [φg]; exact ⟨hg'.mem i, (hl i).1⟩
    have good : Good₁ {e | e ∈ Z ∧ Ind e} φ := by
      refine ⟨fun e he => ⟨he.2, (φa e he.1 he.2).1.2⟩, fun e he d hd l => ?_⟩
      rcases (ent e he.1 e (by rw [nf_ind he.2]; simp)).2 with h | ⟨i, rfl⟩ <;>
        rcases (ent d hd.1 d (by rw [nf_ind hd.2]; simp)).2 with h' | ⟨j, rfl⟩
      · rw [φF e h, φF d h']; exact l
      · rw [φF e h, φg]; exact gF j e h
      · exact absurd l ((hgF i).2 d h').not_gt
      · rw [φg, φg]; exact hg'.mono (hg.mono.lt_iff_lt.1 l)
    have k := lift_acov (S := S) hZ good
    have mD : ∀ x ∈ Z, ∀ e ∈ nf x, e ∈ {e | e ∈ Z ∧ Ind e} := fun x hx e he => ⟨nf_mem hZ hx e he, (nf_pt x).1 e he⟩
    have lt : ∀ i t, (i, t) ∈ P.P1 → lift φ (t.map (ev id g)).sum = (t.map (ev id g')).sum := fun i t h => by
      have e : (t.map (ev id g)).map φ = t.map (ev id g') := map_ev (φ := id) (ψ := id) (fun x hx => φF x ((hF x).2 (.inr ⟨i, t, h, hx⟩))) φg
      rw [lift, nf_eq (strOf_pi (hg.r1 i t h).2.1), e]
    refine ⟨lift φ, ⟨by rw [eZ]; exact k, ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
    · rintro x hx y hy k' k1 k2 (⟨rfl, i, t, h, rfl, rfl⟩ | ⟨rfl, ⟨i, j, h, rfl, rfl⟩ | ⟨i, h, rfl⟩⟩)
      · rw [lift_ind (hg.mem i).2, φg, lt i t h]; exact (hg'.r1 i t h).2.2.2
      · rw [lift_ind (hg.mem i).2, lift_ind (hg.mem j).2, φg, φg]; exact (hg'.r2 i j h).2.2.2
      · have hx := (hF x).2 (.inl ⟨i, h⟩)
        rw [lift_ind (pF x hx).1.2, lift_ind (hg.mem i).2, φg, φF x hx]; exact (hg'.rx x i h).2.2.2
    · have := (Finset.mem_filter.1 hz).2
      show ((nf z).map φ).sum = z
      rw [List.map_congr_left (g := id) fun e he => φF e (this e he), List.map_id, nf_sum]
    · obtain ⟨zZ, hz⟩ := Finset.mem_filter.1 hz
      have hz : ¬ ∀ e ∈ nf z, e ∈ F := hz
      push Not at hz
      obtain ⟨e, he, eF⟩ := hz
      obtain ⟨i, rfl⟩ := (ent z zZ e he).2.resolve_left eF
      refine ⟨c.sum _ fun d hd => ?_, ?_, sum_lt_ind ia _ fun d hd => ?_⟩
      · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
        exact (φa d' (mD z zZ d' hd').1 (mD z zZ d' hd').2).1.1
      · exact (gδ i).trans_le (le_sum _ (List.mem_map.2 ⟨g i, he, φg i⟩))
      · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
        exact (φa d' (mD z zZ d' hd').1 (mD z zZ d' hd').2).2
  have hcop := q _ _ T (by rw [eZ]; exact hZ) (by
      rintro x hx y - (⟨-, i, t, h, rfl, rfl⟩ | ⟨h, -⟩)
      · exact gQ i (Finset.mem_filter.1 hx).2
      · omega) (fun z hz => by
      obtain ⟨zZ, hz⟩ := Finset.mem_filter.1 hz
      refine ⟨zH z zZ, ?_⟩
      show z < a
      rw [← nf_sum z]; exact sum_lt_ind ia _ fun e he => (pF e (hz e he)).2) low
  -- a point of H above G
  obtain ⟨δ, hδ, δb, δG⟩ : ∃ δ ∈ H, δ < b ∧ ∀ e ∈ G, e ≤ δ := by
    rcases G.eq_empty_or_nonempty with rfl | ne
    · exact ⟨0, c.zero, b0, by simp⟩
    · obtain ⟨d, hd, mx⟩ := Finset.exists_max_image G (fun x : O => x) ne
      exact ⟨d, (hG d hd).1.1, (hG d hd).2, mx⟩
  obtain ⟨h, ⟨k, kr⟩, h1, h2⟩ := hcop δ hδ δb
  rw [eZ] at k kr
  have gY : ∀ i, g i ∈ Z.filter fun x => ¬ Q x := fun i => Finset.mem_filter.2 ⟨gZ i, gQ i⟩
  have pQ : ∀ p ∈ F, h p = p := fun p hp => h1 p (Finset.mem_filter.2 ⟨pZ p hp, fun e he => by
    rw [nf_ind (pF p hp).1.2] at he; rw [List.mem_singleton.1 he]; exact hp⟩)
  refine ⟨fun i => h (g i), rea_of_acov hS c hg hZ k gZ (fun i t h => mZ _ (w3 i t h)) (fun p hp => ⟨pZ p ((hF p).2 hp), pQ p ((hF p).2 hp)⟩)
    (fun x hx => ?_) (fun i t h => ?_) (fun i j h => ?_) (fun x i h => ?_), fun i => ⟨(h2 _ (gY i)).2.2, fun p hp => (δG p hp).trans_lt (h2 _ (gY i)).2.1⟩⟩
  · by_cases hq : Q x
    · rw [h1 x (Finset.mem_filter.2 ⟨hx, hq⟩)]; exact zH x hx
    · exact (h2 x (Finset.mem_filter.2 ⟨hx, hq⟩)).1
  · exact kr _ (gZ i) _ (mZ _ (w3 i t h)) 1 le_rfl one_le_two (.inl ⟨rfl, i, t, h, rfl, rfl⟩)
  · exact kr _ (gZ i) _ (gZ j) 2 one_le_two le_rfl (.inr ⟨rfl, .inl ⟨i, j, h, rfl, rfl⟩⟩)
  · exact kr _ (pZ x ((hF x).2 (.inl ⟨i, h⟩))) _ (gZ i) 2 one_le_two le_rfl (.inr ⟨rfl, .inr ⟨i, h, rfl⟩⟩)

/-- **A reflecting set of ordinals is a structure in which templates reflect.** -/
theorem ref_of (hS : presents (· ≤ 2) true S) (c : Cl H) (r1 : ∀ a ∈ H, ∀ b ∈ H, a < b → S 1 a b → Rl False S H a b)
    (r2 : ∀ a ∈ H, ∀ b ∈ H, a < b → S 2 a b → Rl True S H a b ∧ UlI S H a b) :
    (∀ a l, (strOf S H).R1 a l → Ref1 (strOf S H) a l) ∧ ∀ a b, (strOf S H).R2 a b → Refl2 (strOf S H) a b := by
  constructor
  · rintro a l ⟨h1, h2, h3, h4⟩ P hPa f hf hfb ht G hG
    have hl : l.sum ∈ H := c.sum l fun e he => (h2.1 e he).1
    have ab := (single_lt_sum h1.2 (strOf_pi h2)).1 h3
    obtain ⟨g', h, -⟩ := ref_of_rl hS c (r1 a h1.1 _ hl ab h4) h1.1 h1.2 ab h2 rfl P hPa f hf hfb ht G hG
    exact ⟨g', h⟩
  · rintro a b ⟨h1, h2, h3, h4⟩
    have q := r2 a h1.1 b h2.1 h3 h4
    refine ⟨fun P hPa f hf hfb G hG => ?_, up_of_ul hS c q.2 h1.1 h1.2 h2.2 (zero_le.trans_lt h3)⟩
    have pb : Pt (strOf S H).E [b] := pt_single.2 h2
    have ht : ∀ i t, (i, t) ∈ P.P1 → t.map (ev id f) < [b] := by
      intro i t ht
      have q1 := (hf.r1 i t ht).2.1
      refine (sum_lt_iff (strOf_pi q1) (strOf_pi pb)).1 ?_
      simp only [List.sum_cons, List.sum_nil, add_zero]
      refine sum_lt_ind h2.2 _ fun e he => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
      induction z using Lex.rec with | _ z =>
      rcases z with x | j
      · exact (hPa x (.inr ⟨i, t, ht, hz⟩)).trans h3
      · exact (hfb j).2
    obtain ⟨g', h, r⟩ := ref_of_rl hS c q.1 h1.1 h1.2 h3 pb (by simp) P hPa f hf (fun i => ⟨(hfb i).1, single_lt_single.2 (hfb i).2⟩)
      ht G hG
    refine ⟨g', h, fun i s => ⟨h.1.mem i, pt_single.2 h1, single_lt_single.2 (h.2 i).1, ?_⟩⟩
    have := s.2.2.2
    simp only [List.sum_cons, List.sum_nil, add_zero] at this ⊢
    exact r i trivial this

theorem Gen.ref (hS : presents (· ≤ 2) true S) (g : Gen S H) :
    (∀ a l, (strOf S H).R1 a l → Ref1 (strOf S H) a l) ∧ ∀ a b, (strOf S H).R2 a b → Refl2 (strOf S H) a b :=
  ref_of hS g.toCl (fun a ha b hb ab => (g.one a ha b hb ab).1) fun a ha b hb ab s =>
    ((g.two a ha b hb ab).1 s).imp id fun q Z₀ Z₁ T => q Z₀ Z₁ T id

end LogicUnity.CrossRepo.RoadCoreGen
