-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreTwoPlainProg; 286 of 350 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadCoreTwoPlainRef

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The program gives a generation

`put_step`: carrying out a possible instruction is a step by a rule. `can_of`: each allowed step is an instruction. `prog_gen`: if each instruction returns in the list, the
stages of the program form a generation.
-/

namespace LogicUnity.CoreTwo

open Set LogicUnity.CrossRepo.RoadFree

set_option autoImplicit false

/-! ## The names of the copies -/

section names

variable {d : ℚ}

theorem it_lt {y : ℚ} (h : y < d) : ∀ n, (fun y => (y + d) / 2)^[n] y < d
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have := it_lt h n
    show (_ + d) / 2 < d
    linarith

theorem it_mono {y : ℚ} (h : y < d) : StrictMono fun n => (fun y => (y + d) / 2)^[n] y := strictMono_nat_of_lt_succ fun n => by
  rw [Function.iterate_succ_apply']
  have := it_lt h n
  show _ < (_ + d) / 2
  linarith

theorem idx_lt {G : List ℚ} (hG : G.Pairwise (· < ·)) {g h : ℚ} (hg : g ∈ G) (hh : h ∈ G) (l : g < h) : G.idxOf g < G.idxOf h := by
  have ig := List.idxOf_lt_length_iff.2 hg
  have ih := List.idxOf_lt_length_iff.2 hh
  have eg : G[G.idxOf g] = g := List.getElem_idxOf ig
  have eh : G[G.idxOf h] = h := List.getElem_idxOf ih
  rcases lt_trichotomy (G.idxOf g) (G.idxOf h) with a | a | a
  · exact a
  · exact absurd ((List.idxOf_inj hg).1 a) l.ne
  · have := List.pairwise_iff_getElem.1 hG _ _ ih ig a
    rw [eg, eh] at this
    exact absurd l this.not_gt

theorem low_lt (D : Data) (d : ℚ) : D.low d < d := by
  have : ∀ l : List ℚ, (∀ x ∈ l, x < d) → l.foldr max (d - 1) < d := by
    intro l
    induction l with
    | nil => intro _; show d - 1 < d; linarith
    | cons a l ih => intro h; exact max_lt (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
  exact this _ fun x hx => by simpa using (List.mem_filter.1 hx).2

theorem le_low (D : Data) {d x : ℚ} (hx : x ∈ D.pts) (h : x < d) : x ≤ D.low d := by
  have : ∀ l : List ℚ, ∀ x ∈ l, x ≤ l.foldr max (d - 1) := by
    intro l
    induction l with
    | nil => intro x hx; simp at hx
    | cons a l ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih x hx).trans (le_max_right _ _)
  exact this _ x (List.mem_filter.2 ⟨hx, by simpa using h⟩)

end names

/-! ## A possible instruction is a step -/

/-- The marked points. -/
def Data.mu (D : Data) (i : Instr) : Set ℚ := {g | i.rule = 1 ∧ g ∈ i.G ∧ D.R1 g [i.a]}

/-- The pairs in `g1` belong to <₁. -/
def Data.Wf (D : Data) : Prop := ∀ p ∈ D.g1, D.R1 p.1 p.2

section put

variable {D : Data} {i : Instr}

theorem fits_of (h : D.Fits i) : Fits D.toStage i.G.toFinset i.F.toFinset i.T.toFinset := by
  refine ⟨fun g hg => h.1 g (List.mem_toFinset.1 hg), fun g hg => h.2.1 g (List.mem_toFinset.1 hg), fun t ht => ?_⟩
  have := h.2.2.1 t (List.mem_toFinset.1 ht)
  exact ⟨fun x hx => (this.1 x hx).imp List.mem_toFinset.2 List.mem_toFinset.2, this.2⟩

theorem via_of {F : List ℚ} {x g : ℚ} : D.toStage.Via F.toFinset x g ↔ D.Via F x g := by
  simp [Stage.Via, Data.Via, Data.toStage]

theorem allowed_of (hs : Oks (toSg D.toStage)) (h : D.Rule i) : Allowed D.toStage i.d i.G.toFinset i.F.toFinset i.T.toFinset (D.mu i) := by
  obtain ⟨r, d, G, F, T, b, a⟩ := i
  match r, h with
  | 0, h =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e : D.mu ⟨0, d, G, F, T, b, a⟩ = ∅ := by ext x; simp [Data.mu]
    rw [e]
    exact Allowed.down₁ b h1 (fun g hg => h2 g (List.mem_toFinset.1 hg)) (fun g hg => h3 g (List.mem_toFinset.1 hg)) (fun g hg => h4 g (List.mem_toFinset.1 hg))
  | 1, h =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e : D.mu ⟨1, d, G, F, T, b, a⟩ = {g | g ∈ G.toFinset ∧ D.toStage.r1 g [a]} := by
      ext x; simp [Data.mu, Data.toStage]
    rw [e]
    refine Allowed.down₂ a h1 (fun g hg => h2 g (List.mem_toFinset.1 hg)) (fun g hg => h3 g (List.mem_toFinset.1 hg)) (fun x g hg hx hy => ?_)
    exact via_of.2 (h4 x (hs.laws.s2 hx).1 g (List.mem_toFinset.1 hg) ⟨hx, hy⟩)
  | 2, h =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have e : D.mu ⟨2, d, G, F, T, b, a⟩ = ∅ := by ext x; simp [Data.mu]
    rw [e]
    exact Allowed.up₂ {x | x ∈ b} a ⟨b, h1, rfl⟩ h2 h3 (fun g hg => h4 g (List.mem_toFinset.1 hg)) (fun g hg => h5 g (List.mem_toFinset.1 hg))
  | n + 3, h => exact h.elim

/-- **The new data are a copy.** -/
theorem copy_of (hs : Oks (toSg D.toStage)) (hw : D.Wf) (h : D.Can i) :
    Copy D.toStage (D.put i).toStage i.d i.G.toFinset i.F.toFinset i.T.toFinset (D.mu i) (D.place i) := by
  obtain ⟨hf, hr⟩ := h
  obtain ⟨hd, hb⟩ := allowed_below hs (allowed_of hs hr)
  have cG : ∀ g ∈ i.G, D.place i g = (fun y => (y + i.d) / 2)^[i.G.idxOf g + 1] (D.low i.d) := fun g hg => by rw [Data.place, if_pos hg]
  have fix : ∀ x ∈ i.F, D.place i x = x := fun x hx => by
    rw [Data.place, if_neg fun h => lt_irrefl _ ((hb x (List.mem_toFinset.2 hx)).2 x (List.mem_toFinset.2 h))]
  refine ⟨fun x hx => fix x (List.mem_toFinset.1 hx), fun g hg h hh l => ?_, fun g hg => ?_, ?_, ?_, fun x y => ?_, fun x l => ?_⟩
  · rw [List.mem_toFinset] at hg hh
    rw [cG g hg, cG h hh]
    exact it_mono (low_lt D i.d) (Nat.succ_lt_succ (idx_lt hf.2.2.2 hg hh l))
  · rw [List.mem_toFinset] at hg
    rw [cG g hg]
    exact ⟨it_lt (low_lt D i.d) _, fun x hx hxd => (le_low D hx hxd).trans_lt (it_mono (low_lt D i.d) (Nat.succ_pos _))⟩
  · ext x
    simp [Data.toStage, Data.put]
  · ext M
    simp only [Data.toStage, Data.put, List.mem_cons, exists_eq_or_imp, mem_setOf_eq, mem_insert_iff]
  · show (x, y) ∈ (D.put i).g2 ↔ (x, y) ∈ D.g2 ∨ _
    simp only [Data.put, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq, or_assoc]
    refine or_congr_right (or_congr ?_ ?_)
    · constructor
      · rintro ⟨g, hg, z, ⟨-, hz⟩, rfl, rfl⟩
        exact ⟨g, List.mem_toFinset.2 hg, rfl, via_of.2 hz⟩
      · rintro ⟨g, hg, rfl, hz⟩
        refine ⟨g, List.mem_toFinset.1 hg, x, ⟨?_, via_of.1 hz⟩, rfl, rfl⟩
        obtain ⟨z, hz, rfl | h, -⟩ := hz
        · exact hf.2.1 _ (List.mem_toFinset.1 hz)
        · exact (hs.laws.s2 h).1
    · constructor
      · rintro ⟨g, hg, z, ⟨hz, h⟩, rfl, rfl⟩
        exact ⟨g, List.mem_toFinset.2 hg, z, List.mem_toFinset.2 hz, rfl, rfl, h⟩
      · rintro ⟨g, hg, z, hz, rfl, rfl, h⟩
        exact ⟨g, List.mem_toFinset.1 hg, z, ⟨List.mem_toFinset.1 hz, h⟩, rfl, rfl⟩
  · show ((∀ y ∈ l, y ∈ (D.put i).pts) ∧ l.Pairwise (· ≥ ·) ∧ [x] < l ∧ ∃ p ∈ (D.put i).g1, p.1 = x ∧ l ≤ p.2) ↔
      ((∀ y ∈ l, y ∈ (D.put i).pts) ∧ l.Pairwise (· ≥ ·)) ∧ [x] < l ∧ ∃ u, l ≤ u ∧ (D.R1 x u ∨ _)
    rw [and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    simp only [Data.put, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_cons, or_assoc]
    constructor
    · rintro ⟨p, hp | ⟨g, hg, t, ⟨ht, h1⟩, rfl⟩ | ⟨g, ⟨hg, h1, h2⟩, h3⟩, rfl, hl⟩
      · exact ⟨p.2, hl, Or.inl (hw p hp)⟩
      · refine ⟨_, hl, Or.inr ⟨g, List.mem_toFinset.2 hg, rfl, Or.inl ⟨t, ?_, h1, rfl⟩⟩⟩
        exact ht.imp List.mem_toFinset.2 fun ⟨a, ha, e⟩ => ⟨a, List.mem_toFinset.2 ha, e.symm⟩
      · rcases h3 with rfl | ⟨q, ⟨hq, e⟩, rfl⟩
        · exact ⟨_, hl, Or.inr ⟨g, List.mem_toFinset.2 hg, rfl, Or.inr ⟨⟨h1, hg, h2⟩, Or.inl rfl⟩⟩⟩
        · exact ⟨_, hl, Or.inr ⟨g, List.mem_toFinset.2 hg, rfl, Or.inr ⟨⟨h1, hg, h2⟩, Or.inr (e ▸ hw q hq)⟩⟩⟩
    · rintro ⟨u, hu, ⟨-, -, -, p, hp, e, h1⟩ | ⟨g, hg, rfl, ⟨t, ht, h1, rfl⟩ | ⟨⟨h1, hg', h2⟩, rfl | ⟨-, -, -, p, hp, e, h3⟩⟩⟩⟩
      · exact ⟨p, Or.inl hp, e, hu.trans h1⟩
      · refine ⟨_, Or.inr (Or.inl ⟨g, List.mem_toFinset.1 hg, t, ⟨?_, h1⟩, rfl⟩), rfl, hu⟩
        exact ht.imp List.mem_toFinset.1 fun ⟨a, ha, e⟩ => ⟨a, List.mem_toFinset.1 ha, e.symm⟩
      · exact ⟨_, Or.inr (Or.inr ⟨g, ⟨hg', h1, h2⟩, Or.inl rfl⟩), rfl, hu⟩
      · exact ⟨_, Or.inr (Or.inr ⟨g, ⟨hg', h1, h2⟩, Or.inr ⟨p, ⟨hp, e⟩, rfl⟩⟩), rfl, hu.trans h3⟩

theorem put_step (hs : Oks (toSg D.toStage)) (hw : D.Wf) (h : D.Can i) :
    Step D.toStage (D.put i).toStage i.d i.G.toFinset i.F.toFinset i.T.toFinset (D.mu i) := ⟨fits_of h.1, allowed_of hs h.2, _, copy_of hs hw h⟩

theorem put_wf (hs : Oks (toSg D.toStage)) (hw : D.Wf) (h : D.Can i) : (D.put i).Wf := by
  have hc := copy_of hs hw h
  obtain ⟨hf, hr⟩ := h
  obtain ⟨hd, hb⟩ := allowed_below hs (allowed_of hs hr)
  have old : ∀ x ∈ D.pts, x ∈ (D.put i).pts := fun x hx => List.mem_append.2 (Or.inl hx)
  have new : ∀ g ∈ i.G, D.place i g ∈ (D.put i).pts := fun g hg => List.mem_append.2 (Or.inr (List.mem_map_of_mem hg))
  have pl : ∀ g ∈ i.G, D.place i g < i.d := fun g hg => (hc.place g (List.mem_toFinset.2 hg)).1
  let X : Set ℚ := {x | x ∈ i.F ∨ x ∈ i.G}
  have cm : ∀ x ∈ X, ∀ y ∈ X, x < y → D.place i x < D.place i y := by
    rintro x (hx | hx) y (hy | hy) l
    · rw [hc.fix x (List.mem_toFinset.2 hx), hc.fix y (List.mem_toFinset.2 hy)]; exact l
    · rw [hc.fix x (List.mem_toFinset.2 hx)]; exact (hc.place y (List.mem_toFinset.2 hy)).2 x (hf.2.1 x hx) (hb x (List.mem_toFinset.2 hx)).1
    · exact absurd l (not_lt.2 ((hb y (List.mem_toFinset.2 hy)).2 x (List.mem_toFinset.2 hx)).le)
    · exact hc.mono x (List.mem_toFinset.2 hx) y (List.mem_toFinset.2 hy) l
  have cE : ∀ x ∈ X, D.place i x ∈ {x | x ∈ (D.put i).pts} := by
    rintro x (hx | hx)
    · rw [hc.fix x (List.mem_toFinset.2 hx)]; exact old x (hf.2.1 x hx)
    · exact new x hx
  intro p hp
  suffices (∀ y ∈ p.2, y ∈ (D.put i).pts) ∧ p.2.Pairwise (· ≥ ·) ∧ [p.1] < p.2 from ⟨this.1, this.2.1, this.2.2, p, hp, rfl, le_rfl⟩
  simp only [Data.put, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_cons, or_assoc] at hp
  rcases hp with hp | ⟨g, hg, t, ⟨ht, h1⟩, rfl⟩ | ⟨g, ⟨hg, h1, h2⟩, rfl | ⟨q, ⟨hq, e⟩, rfl⟩⟩
  · have := hw p hp
    exact ⟨fun y hy => old y (this.1 y hy), this.2.1, this.2.2.1⟩
  · have hX : ∀ x ∈ t, x ∈ X := by
      rcases ht with ht | ⟨a, ha, rfl⟩
      · exact (hf.2.2.1 t ht).1
      · intro x hx; rw [List.mem_singleton.1 hx]; exact Or.inr ha
    have := Pt.map (E := X) ⟨hX, h1.2.1⟩ cm cE
    exact ⟨this.1, this.2, map_lt_on (l := [g]) (s := X) cm (fun y hy => by rw [List.mem_singleton.1 hy]; exact Or.inr hg) hX h1.2.2.1⟩
  · exact ⟨fun y hy => by rw [List.mem_singleton.1 hy]; exact old _ hd, List.pairwise_singleton _ _, single_lt_single.2 (pl g hg)⟩
  · have := hw q hq
    exact ⟨fun y hy => old y (this.1 y hy), this.2.1, (single_lt_single.2 (pl g hg)).trans (e ▸ this.2.2.1)⟩

/-! ## An allowed step is an instruction -/

theorem fits_can {G F : Finset ℚ} {T : Finset (List ℚ)} (hf : Fits D.toStage G F T) {r d b a} : D.Fits ⟨r, d, G.sort (· ≤ ·), F.toList, T.toList, b, a⟩ :=
  ⟨fun g hg => hf.1 g ((Finset.mem_sort _).1 hg), fun g hg => hf.2.1 g (Finset.mem_toList.1 hg), fun t ht =>
    ⟨fun x hx => ((hf.2.2 t (Finset.mem_toList.1 ht)).1 x hx).imp Finset.mem_toList.2 (Finset.mem_sort _).2, (hf.2.2 t (Finset.mem_toList.1 ht)).2⟩,
    (Finset.sortedLT_sort G).pairwise⟩

theorem can_of {d : ℚ} {G F : Finset ℚ} {T : Finset (List ℚ)} {μ : Set ℚ} (hf : Fits D.toStage G F T) (ha : Allowed D.toStage d G F T μ) :
    ∃ i : Instr, D.Can i ∧ i.d = d ∧ i.G.toFinset = G ∧ i.F.toFinset = F ∧ i.T.toFinset = T ∧ D.mu i = μ := by
  have e1 : (G.sort (· ≤ ·)).toFinset = G := Finset.sort_toFinset G _
  have e2 : F.toList.toFinset = F := Finset.toList_toFinset F
  have e3 : T.toList.toFinset = T := Finset.toList_toFinset T
  cases ha with
  | down₁ b h1 h2 h3 h4 =>
    exact ⟨⟨0, d, G.sort (· ≤ ·), F.toList, T.toList, b, 0⟩, ⟨fits_can hf, h1, fun g hg => h2 g ((Finset.mem_sort _).1 hg), fun g hg => h3 g (Finset.mem_toList.1 hg),
      fun g hg => h4 g (Finset.mem_toList.1 hg)⟩, rfl, e1, e2, e3, by ext x; simp [Data.mu]⟩
  | down₂ b h1 h2 h3 h4 =>
    refine ⟨⟨1, d, G.sort (· ≤ ·), F.toList, T.toList, [], b⟩, ⟨fits_can hf, h1, fun g hg => h2 g ((Finset.mem_sort _).1 hg), fun g hg => h3 g (Finset.mem_toList.1 hg),
      fun x _ g hg h => ?_⟩, rfl, e1, e2, e3, by ext x; simp [Data.mu, Data.toStage]⟩
    have := h4 x g ((Finset.mem_sort _).1 hg) h.1 h.2
    exact via_of.1 (by rw [e2]; exact this)
  | up₂ M a h1 h2 h3 h4 h5 =>
    obtain ⟨m, hm, rfl⟩ := h1
    exact ⟨⟨2, d, G.sort (· ≤ ·), F.toList, T.toList, m, a⟩, ⟨fits_can hf, hm, h2, h3, fun g hg => h4 g ((Finset.mem_sort _).1 hg), fun g hg => h5 g (Finset.mem_toList.1 hg)⟩,
      rfl, e1, e2, e3, by ext x; simp [Data.mu]⟩

/-- What is possible stays possible. -/
theorem can_mono {D' : Data} (hs : Oks (toSg D.toStage)) (h1 : ∀ x ∈ D.pts, x ∈ D'.pts) (h2 : ∀ x ∈ D.pts, ∀ l, IsSum {x | x ∈ D.pts} l → (D'.R1 x l ↔ D.R1 x l))
    (h3 : ∀ x, ∀ y ∈ D.pts, ((x, y) ∈ D'.g2 ↔ (x, y) ∈ D.g2)) (h4 : ∀ M ∈ D.old, M ∈ D'.old) (h : D.Can i) : D'.Can i ∧ D'.mu i = D.mu i := by
  obtain ⟨hf, hr⟩ := h
  have L := hs.laws
  have hvia : ∀ x, ∀ g ∈ i.G, D.Via i.F x g → D'.Via i.F x g := fun x g hg ⟨y, hy, e, h⟩ =>
    ⟨y, hy, e.imp id (h3 x y (hf.2.1 y hy)).2, (h3 y g (hf.1 g hg)).2 h⟩
  refine ⟨⟨⟨fun g hg => h1 g (hf.1 g hg), fun g hg => h1 g (hf.2.1 g hg), hf.2.2⟩, ?_⟩, ?_⟩
  · obtain ⟨r, d, G, F, T, b, a⟩ := i
    match r, hr with
    | 0, hr => exact ⟨(h2 _ (L.s1 hr.1).1 _ (L.s1 hr.1).2.1).2 hr.1, hr.2⟩
    | 1, hr =>
      refine ⟨(h3 _ _ (L.s2 hr.1).2.1).2 hr.1, hr.2.1, hr.2.2.1, fun x _ g hg h => ?_⟩
      have h5 := (h3 x d (L.s2 hr.1).1).1 h.1
      exact hvia x g hg (hr.2.2.2 x (L.s2 h5).1 g hg ⟨h5, (h3 x g (hf.1 g hg)).1 h.2⟩)
    | 2, hr => exact ⟨h4 _ hr.1, hr.2.1, (h3 _ _ (L.s2 hr.2.2.1).2.1).2 hr.2.2.1, hr.2.2.2⟩
    | n + 3, hr => exact hr.elim
  · ext x
    refine and_congr_right fun e => and_congr_right fun hx => h2 x (hf.1 x hx) [i.a] ⟨?_, List.pairwise_singleton _ _⟩
    intro y hy
    rw [List.mem_singleton.1 hy]
    obtain ⟨r, d, G, F, T, b, a⟩ := i
    obtain rfl : r = 1 := e
    exact (L.s2 hr.1).2.1

end put

/-! ## The stages of the program -/

theorem chain_stage (k : ℕ) : (Data.chain k).toStage = start k := by
  have hp : ∀ x : ℚ, x ∈ (Data.chain k).pts ↔ ∃ i < k, x = (i : ℚ) := fun x => by simp [Data.chain, eq_comm]
  have hE : {x | x ∈ (Data.chain k).pts} = {x | ∃ i < k, x = (i : ℚ)} := Set.ext hp
  have h2 : ∀ x y : ℚ, (x, y) ∈ (Data.chain k).g2 ↔ ∃ i j : ℕ, i < j ∧ j < k ∧ x = i ∧ y = j := fun x y => by
    simp only [Data.chain, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨fun ⟨j, hj, i, hi, e1, e2⟩ => ⟨i, j, hi, hj, e1.symm, e2.symm⟩, fun ⟨i, j, hi, hj, e1, e2⟩ => ⟨j, hj, i, hi, e1.symm, e2.symm⟩⟩
  unfold Data.toStage start
  congr 1
  · funext x l
    refine propext ⟨fun ⟨h1, h2', h3, p, hp', e, h4⟩ => ?_, fun ⟨h1, h3, i, j, hi, hj, e, h4⟩ => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
      obtain ⟨i, j, hi, hj, e1, e2⟩ := (h2 q.1 q.2).1 hq
      exact ⟨⟨fun y hy => (hp y).1 (h1 y hy), h2'⟩, h3, i, j, hi, hj, by rw [← e, ← e1], by rw [← e2]; exact h4⟩
    · exact ⟨fun y hy => (hp y).2 (h1.1 y hy), h1.2, h3, (x, [(j : ℚ)]), List.mem_map.2 ⟨(x, (j : ℚ)), (h2 _ _).2 ⟨i, j, hi, hj, e, rfl⟩, rfl⟩, rfl, h4⟩
  · funext x y; exact propext (h2 x y)
  · ext M
    simp only [mem_setOf_eq, mem_singleton_iff]
    rw [← hE]
    exact ⟨fun ⟨m, hm, e⟩ => by rw [e, List.mem_singleton.1 hm]; rfl, fun e => ⟨_, List.mem_singleton.2 rfl, e⟩⟩

theorem chain_wf (k : ℕ) : (Data.chain k).Wf := by
  intro p hp
  have hp0 := hp
  simp only [Data.chain, List.mem_map, List.mem_flatMap, List.mem_range] at hp
  obtain ⟨q, ⟨j, hj, i, hi, rfl⟩, rfl⟩ := hp
  refine ⟨fun y hy => ?_, List.pairwise_singleton _ _, single_lt_single.2 ((Nat.cast_lt (α := ℚ)).2 hi), _, hp0, rfl, le_rfl⟩
  rw [List.mem_singleton.1 hy]
  exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩

section prog

variable (k : ℕ) (e : ℕ → Instr)

theorem prog_ok : ∀ n, Oks (toSg (prog k e n).toStage) ∧ (prog k e n).Wf
  | 0 => ⟨by
      show Oks (toSg (Data.chain k).toStage)
      rw [chain_stage]
      exact ⟨start_laws k, start_fin k, fun M hM => by rw [show M = (toSg (start k)).K.E from hM]; exact hs_self _⟩, chain_wf k⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := prog_ok n
    rw [prog]
    split_ifs with h
    · obtain ⟨d, P, ν, w, h3⟩ := step_nx h1 (put_step h1 h2 h)
      exact ⟨nx_ok h1 h3, put_wf h1 h2 h⟩
    · exact ⟨h1, h2⟩

theorem prog_step (n : ℕ) : (prog k e (n + 1)).toStage = (prog k e n).toStage ∨
    ∃ d G F T μ, Step (prog k e n).toStage (prog k e (n + 1)).toStage d G F T μ := by
  obtain ⟨h1, h2⟩ := prog_ok k e n
  rw [prog]
  split_ifs with h
  · exact Or.inr ⟨_, _, _, _, _, put_step h1 h2 h⟩
  · exact Or.inl rfl

theorem prog_old {m n : ℕ} (h : m ≤ n) : ∀ M ∈ (prog k e m).old, M ∈ (prog k e n).old := by
  induction n, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ n _ ih =>
    intro M hM
    rw [prog]
    split_ifs
    · exact List.mem_cons_of_mem _ (ih M hM)
    · exact ih M hM

/-- **The program gives a generation.** -/
theorem prog_gen (he : ∀ i n, ∃ m ≥ n, e m = i) : Generation k fun n => (prog k e n).toStage := by
  refine ⟨chain_stage k, prog_step k e, fun n d G F T μ hf ha => ?_⟩
  obtain ⟨i, h1, rfl, rfl, rfl, rfl, rfl⟩ := can_of hf ha
  obtain ⟨m, hm, rfl⟩ := he i n
  have hq := sq_mono (sq_of (s := fun n => (prog k e n).toStage) (chain_stage k) (prog_step k e)) hm
  obtain ⟨h2, h3⟩ := can_mono (D' := prog k e m) (prog_ok k e n).1 hq.1 hq.2.1 hq.2.2 (prog_old k e hm) h1
  refine ⟨m, hm, ?_⟩
  obtain ⟨h4, h5⟩ := prog_ok k e m
  have h6 := put_step h4 h5 h2
  rw [h3] at h6
  show Step _ (prog k e (m + 1)).toStage _ _ _ _ _
  rw [prog, if_pos h2]
  exact h6

end prog

/-- Instructions as tuples. -/
def instrEquiv : Instr ≃ ℕ × ℚ × List ℚ × List ℚ × List (List ℚ) × List ℚ × ℚ where
  toFun i := ⟨i.rule, i.d, i.G, i.F, i.T, i.b, i.a⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem list_ex : ∃ e : ℕ → Instr, ∀ i n, ∃ m ≥ n, e m = i := by
  letI : Encodable Instr := Encodable.ofEquiv _ instrEquiv
  refine ⟨fun n => (Encodable.decode (α := Instr) n.unpair.1).getD ⟨0, 0, [], [], [], [], 0⟩, fun i n => ⟨Nat.pair (Encodable.encode i) n, Nat.right_le_pair _ n, by simp⟩⟩

theorem programGenerates : ProgramGenerates := ⟨fun k e he => prog_gen k e he, list_ex⟩

end LogicUnity.CoreTwo
