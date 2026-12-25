import LogicUnity.CrossRepo.RoadIblpWays

/-! Ladders, and Lemma 7 of `iblp-trial/HAND.md`, the part on X: after both completions of all its rows
a ladder is again a ladder (`Ladder.final`), and no way passes between the pivot of a row of it and the
next point (`Ladder.final_full`).  So its pivots are all points of the way in question (`Ladder.catch`). -/
namespace LogicUnity.CrossRepo.RoadIblpRungs

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays

/-- `Done`, written with the places of the bare diagram B; the source rows begin at place n -/
structure Comp (nat : Diagram → DRow → Finset ℕ) (n : ℕ) (B Z : Diagram) (ψ : ℕ → ℕ) (U : ℕ → Finset ℕ)
    (rec : ℕ → ℕ → Finset ℕ) : Prop where
  pos : 0 < n
  mono : StrictMono ψ
  fix : ∀ v ≤ n, ψ v = v
  succ : ∀ v, n ≤ v → v ≤ B.length → ψ (v + 1) = ψ v + (U v).card + 1
  len : Z.length + 1 = ψ (B.length + 1)
  room : n ≤ B.length + 1
  old : ∀ v, v < n → row Z v = row B v
  rows : ∀ v, n ≤ v → v ≤ B.length → ∀ j ≤ (U v).card,
    row Z (ψ v + j) = member (ψ v) (markC (mapR ψ (row B v)) (rec v)) (U v) j
  nat : ∀ v, n ≤ v → v ≤ B.length → U v = nat Z (markC (mapR ψ (row B v)) (rec v))
  fits : ∀ v, n ≤ v → v ≤ B.length → (mapR ψ (row B v)).marks = ∅ ∨ Fits (mapR ψ (row B v)) (rec v)
  own : ∀ v w, n ≤ w → w < v → v ≤ B.length → Row.source (mapR ψ (row B v)) (ψ w) < ψ w →
    Row.pivot (row Z (ψ w)) ≤ Row.source (mapR ψ (row B v)) (ψ w) → rec v (ψ w) = U w

theorem comp_of_done {nat} {X : Diagram} {src Z ψ T rec} (ne : X ≠ []) (d : Done nat X src Z ψ T rec) :
    Comp nat (X.length + 1) (X ++ src) Z ψ (fun v => T (v - (X.length + 1))) (fun v => rec (v - (X.length + 1))) := by
  have key : ∀ v, X.length + 1 ≤ v → v ≤ (X ++ src).length → ∃ k < src.length, v = X.length + 1 + k ∧
      row (X ++ src) v = src.getD k ⟨∅, 0, ∅⟩ ∧ v - (X.length + 1) = k := by
    intro v a b
    rw [List.length_append] at b
    refine ⟨v - (X.length + 1), by omega, by omega, ?_, rfl⟩
    rw [← row_append_right, show X.length + 1 + (v - (X.length + 1)) = v by omega]
  refine ⟨by omega, d.mono, d.fix, ?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro v a b
    obtain ⟨k, hk, rfl, _, e⟩ := key v a b
    simp only [e]; exact d.succ k hk
  · rw [d.len, List.length_append]; congr 1; omega
  · intro v h
    rw [row_prefix d.pre ne (by omega), row_prefix (List.prefix_append X src) ne (by omega)]
  · intro v a b j hj
    obtain ⟨k, hk, rfl, e1, e⟩ := key v a b
    simp only [e] at hj ⊢; rw [e1]; exact d.rows k hk j hj
  · intro v a b
    obtain ⟨k, hk, rfl, e1, e⟩ := key v a b
    simp only [e]; rw [e1]; exact d.nat k hk
  · intro v a b
    obtain ⟨k, hk, rfl, e1, e⟩ := key v a b
    simp only [e]; rw [e1]; exact d.fits k hk
  · intro v w a l b
    obtain ⟨k, hk, rfl, e1, e⟩ := key v (by omega) b
    obtain ⟨i, hi, rfl, _, e'⟩ := key w a (by omega)
    simp only [e, e']; rw [e1]; exact d.own k hk i (by omega)

section
variable {nat : Diagram → DRow → Finset ℕ} {n : ℕ} {B Z : Diagram} {ψ : ℕ → ℕ} {U : ℕ → Finset ℕ}
  {rec : ℕ → ℕ → Finset ℕ}

theorem Comp.lt (C : Comp nat n B Z ψ U rec) {v w : ℕ} (a : n ≤ v) (b : v ≤ B.length) (l : v < w) :
    ψ v + (U v).card < ψ w := by
  have := C.succ v a b
  have := C.mono.monotone (show v + 1 ≤ w from l); omega

theorem Comp.inZ (C : Comp nat n B Z ψ U rec) {v j : ℕ} (a : n ≤ v) (b : v ≤ B.length) (hj : j ≤ (U v).card) :
    0 < ψ v + j ∧ ψ v + j ≤ Z.length := by
  have := C.lt a b (Nat.lt_succ_self v)
  have := C.mono.monotone (show v + 1 ≤ B.length + 1 by omega)
  have := C.len; have := C.mono.monotone a; have := C.fix n le_rfl; have := C.pos
  simp only [Nat.succ_eq_add_one] at *; omega

/-- the completed row of place v -/
abbrev Comp.base (_ : Comp nat n B Z ψ U rec) (v : ℕ) : DRow := markC (mapR ψ (row B v)) (rec v)

theorem Comp.rows' (C : Comp nat n B Z ψ U rec) (v : ℕ) (a : n ≤ v) (b : v ≤ B.length) (j : ℕ) (h : j ≤ (U v).card) :
    row Z (ψ v + j) = member (ψ v) (C.base v) (U v) j := C.rows v a b j h

theorem Comp.fits' (C : Comp nat n B Z ψ U rec) {v : ℕ} (a : n ≤ v) (b : v ≤ B.length)
    (sh : Form (row B v) v) (two : 2 ≤ (row B v).step) (nl : (row B v).pts.card ≤ 2 * (row B v).step) : Fits (mapR ψ (row B v)) (rec v) := by
  rcases C.fits v a b with e | f
  · refine ⟨sh.pos, ?_, fun b hb => absurd (e ▸ hb) (notMem_empty _)⟩
    rw [mapR_card C.mono]; exact nl
  · exact f

/-- everything about the family at place v, for a row of step at least 2 -/
theorem Comp.site (C : Comp nat n B Z ψ U rec) (tz : Tops Z) {v : ℕ} (a : n ≤ v) (b : v ≤ B.length)
    (sh : Form (row B v) v) (two : 2 ≤ (row B v).step) (nl : (row B v).pts.card ≤ 2 * (row B v).step) (hn : U v = native Z (C.base v)) :
    Site (ψ v) (C.base v) (U v) (ψ (Row.pivot (row B v))) (ψ (Row.lim (row B v))) ∧
    (∀ y, y ∈ U v ↔ ψ (Row.pivot (row B v)) < y ∧ y < ψ (Row.lim (row B v)) ∧ OnWay Z (ψ (Row.lim (row B v))) y) := by
  have f := C.fits' a b sh two nl
  have shr := mapR_shape C.mono sh
  have hp : ψ (Row.pivot (row B v)) ∈ (mapR ψ (row B v)).pts ∧
      cnt (mapR ψ (row B v)).pts (ψ (Row.pivot (row B v))) = (mapR ψ (row B v)).step :=
    ⟨mem_image_of_mem _ sh.pivot.1, (cnt_image C.mono _ _).trans sh.pivot.2⟩
  have ha : ψ (Row.lim (row B v)) ∈ (mapR ψ (row B v)).pts ∧
      cnt (mapR ψ (row B v)).pts (ψ (Row.lim (row B v))) = (mapR ψ (row B v)).step - 1 :=
    ⟨mem_image_of_mem _ sh.lim.1, (cnt_image C.mono _ _).trans sh.lim.2⟩
  have e := markC_site f shr.top hp ha
  have st : (C.base v).step = (row B v).step + ∑ b ∈ (mapR ψ (row B v)).marks, (rec v b).card := rfl
  have cd := card_markC f
  rw [mapR_card C.mono] at cd
  have shs : Form (C.base v) (ψ v) := by
    refine ⟨markC_top f shr.top, by omega, ?_⟩
    have := sh.len; change (C.base v).step < (markC _ _).pts.card; omega
  have nls : (C.base v).pts.card ≤ 2 * (C.base v).step := by change (markC _ _).pts.card ≤ _; omega
  have ep : Row.pivot (C.base v) = ψ (Row.pivot (row B v)) := nth_eq (mem_union_left _ hp.1) e.1
  have ea : Row.lim (C.base v) = ψ (Row.lim (row B v)) := nth_eq (mem_union_left _ ha.1) e.2
  have mem : ∀ y, y ∈ U v ↔ Row.pivot (C.base v) < y ∧ y < Row.lim (C.base v) ∧ OnWay Z (Row.lim (C.base v)) y := fun y => by
    rw [hn]
    exact mem_native tz shs (by omega) nls (by have := (C.inZ a b (Nat.zero_le _)).2; omega) y
  rw [ep, ea] at mem
  refine ⟨(ladder_row f two shr.top hp ha fun x hx => ?_).1, mem⟩
  have := (mem x).mp hx; exact ⟨this.1, this.2.1⟩

/-- pivot of member i -/
theorem _root_.LogicUnity.CrossRepo.RoadIblpNative.Site.pivotEq {N : ℕ} {s : DRow} {T : Finset ℕ} {p a : ℕ} (h : Site N s T p a) {i t : ℕ} (hi : i ≤ T.card)
    (ht : (i = 0 ∧ t = p) ∨ ∃ j, i = j + 1 ∧ t ∈ T ∧ (T.filter (· < t)).card = j) :
    Row.pivot (member N s T i) = t := by
  have P := h.member_pivot hi ht
  refine nth_eq P.1 ?_
  rw [P.2.2, cnt_top (h.member_top i).2]; omega

theorem _root_.LogicUnity.CrossRepo.RoadIblpNative.Site.exists_pivot {N : ℕ} {s : DRow} {T : Finset ℕ} {p a : ℕ} (_ : Site N s T p a) {i : ℕ} (hi : i ≤ T.card) :
    ∃ t, (i = 0 ∧ t = p) ∨ ∃ j, i = j + 1 ∧ t ∈ T ∧ (T.filter (· < t)).card = j := by
  rcases i with _ | j
  · exact ⟨p, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨t, ht, e⟩ := exists_place T (k := j) (by omega); exact ⟨t, .inr ⟨j, rfl, ht, e⟩⟩
end

structure Ladder (X : Diagram) (Q : ℕ → ℕ → Prop) (m e a lo hi : ℕ) (S : Finset ℕ) : Prop where
  lo_mem : lo ∈ S
  bd : ∀ R ∈ S, lo ≤ R ∧ R < hi
  first : ∀ R ∈ S, First (row X R) m
  old : ∀ R ∈ S, ∀ x y, Q x y → Pair (row X R) x y
  own : ∀ G ∈ S, ∀ R ∈ S, G ≤ R → Pair (row X R) (Row.pivot (row X G)) G
  star : ∀ G ∈ S, ∀ R ∈ S, G < R → G ∈ (row X R).marks
  start : Row.pivot (row X lo) = e
  two : ∀ R ∈ S, 2 ≤ (row X R).step
  next : ∀ R ∈ S,
    (Row.lim (row X R) = a ∧ (row X R).pts.card = 2 * (row X R).step ∧ ∀ R' ∈ S, R' ≤ R) ∨
    ((row X R).pts.card + 1 = 2 * (row X R).step ∧ ∃ R' ∈ S, R < R' ∧ (∀ G ∈ S, G ≤ R ∨ R' ≤ G) ∧
      Row.pivot (row X R') = Row.lim (row X R))

section
variable {n : ℕ} {B Z : Diagram} {ψ : ℕ → ℕ} {U : ℕ → Finset ℕ} {rec : ℕ → ℕ → Finset ℕ}
  {Q : ℕ → ℕ → Prop} {m e a lo hi : ℕ} {S : Finset ℕ}

/-- the rows of the completed ladder -/
def spread (ψ : ℕ → ℕ) (U : ℕ → Finset ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion fun R => Icc (ψ R) (ψ R + (U R).card)

theorem mem_spread {x : ℕ} : x ∈ spread ψ U S ↔ ∃ R ∈ S, ∃ i ≤ (U R).card, x = ψ R + i := by
  simp only [spread, mem_biUnion, mem_Icc]
  constructor
  · rintro ⟨R, hR, h1, h2⟩; exact ⟨R, hR, x - ψ R, by omega, by omega⟩
  · rintro ⟨R, hR, i, hi, rfl⟩; exact ⟨R, hR, by omega, by omega⟩

variable (C : Comp native n B Z ψ U rec) (tz : Tops Z) (shB : ∀ v, 0 < v → v ≤ B.length → Shape (row B v) v)
  (L : Ladder B Q m e a lo hi S) (nl : n ≤ lo) (hh : hi ≤ B.length + 1)
include C tz shB L nl hh

theorem Ladder.data {R : ℕ} (hR : R ∈ S) :
    n ≤ R ∧ R ≤ B.length ∧ Shape (row B R) R ∧ Site (ψ R) (C.base R) (U R) (ψ (Row.pivot (row B R))) (ψ (Row.lim (row B R))) ∧
    (∀ y, y ∈ U R ↔ ψ (Row.pivot (row B R)) < y ∧ y < ψ (Row.lim (row B R)) ∧ OnWay Z (ψ (Row.lim (row B R))) y) ∧
    Fits (mapR ψ (row B R)) (rec R) := by
  have h1 := L.bd R hR
  have a : n ≤ R := by omega
  have b : R ≤ B.length := by omega
  have := C.pos
  have sh := shB R (by omega) b
  have s := C.site tz a b sh.toForm (L.two R hR) (sh.notLong (L.two R hR)) (C.nat R a b)
  exact ⟨a, b, sh, s.1, s.2, C.fits' a b sh.toForm (L.two R hR) (sh.notLong (L.two R hR))⟩

/-- **Lemma 7, the ladder of X after the completions.** -/
theorem Ladder.final : Ladder Z (fun x y => ∃ x' y', Q x' y' ∧ x = ψ x' ∧ y = ψ y')
    (ψ m) (ψ e) (ψ a) (ψ lo) (ψ hi) (spread ψ U S) := by
  have D := fun {R} (hR : R ∈ S) => L.data C tz shB nl hh hR
  have order : ∀ G ∈ S, ∀ R ∈ S, ∀ g ≤ (U G).card, ∀ i ≤ (U R).card, ψ G + g ≤ ψ R + i → G < R ∨ (G = R ∧ g ≤ i) := by
    intro G hG R hR g hg i hi l
    rcases lt_trichotomy G R with k | k | k
    · exact .inl k
    · subst k; exact .inr ⟨rfl, by omega⟩
    · have := C.lt (D hR).1 (D hR).2.1 k; omega
  have own : ∀ G ∈ S, ∀ R ∈ S, ∀ g ≤ (U G).card, ∀ i ≤ (U R).card, ψ G + g ≤ ψ R + i →
      Pair (row Z (ψ R + i)) (Row.pivot (row Z (ψ G + g))) (ψ G + g) ∧
      (ψ G + g < ψ R + i → ψ G + g ∈ (row Z (ψ R + i)).marks) := by
    intro G hG R hR g hg i hi l
    obtain ⟨a1, b1, sh1, s1, _, f1⟩ := D hG
    obtain ⟨a2, b2, sh2, s2, _, f2⟩ := D hR
    obtain ⟨t, ht⟩ := s1.exists_pivot hg
    rw [C.rows' G a1 b1 g hg, C.rows' R a2 b2 i hi, s1.pivotEq hg ht]
    rcases order G hG R hR g hg i hi l with k | ⟨rfl, k⟩
    · have ps := mapR_pair C.mono (L.own G hG R hR k.le)
      have st : ψ G ∈ (mapR ψ (row B R)).marks := mem_image_of_mem _ (L.star G hG R hR k)
      have pz : Row.pivot (row Z (ψ G)) = ψ (Row.pivot (row B G)) := by
        rw [show ψ G = ψ G + 0 from rfl, C.rows' G a1 b1 0 (Nat.zero_le _)]
        exact s1.pivotEq (Nat.zero_le _) (.inl ⟨rfl, rfl⟩)
      have so : Row.source (mapR ψ (row B R)) (ψ G) = ψ (Row.pivot (row B G)) :=
        nth_eq ps.1 ps.2.2
      have re : rec R (ψ G) = U G := by
        refine C.own R G a1 k b2 ?_ ?_
        · rw [so]; exact ps.lt f2.pos
        · rw [so, pz]
      rcases ht with ⟨rfl, rfl⟩ | ⟨j, rfl, ht, pl⟩
      · exact ⟨s2.old_pair hi (markC_pair f2 ps), fun _ => mem_union_left _ (mem_union_left _ st)⟩
      · refine ⟨s2.old_pair hi (markC_new_pair f2 st ps (re ▸ ht) (by rw [re]; exact pl)), fun _ => ?_⟩
        refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨_, st, ?_⟩))
        rw [mem_Ioc, re]; omega
    · refine ⟨?_, fun l => mem_union_right _ (mem_Ico.mpr (by omega))⟩
      rcases ht with ⟨rfl, rfl⟩ | ⟨j, rfl, ht, pl⟩
      · exact s2.old_pair hi ⟨s2.piv.1, s2.top.1, by rw [Nat.add_zero, cnt_top s2.top.2, s2.piv.2]; simp⟩
      · exact s2.new_pair hi ht pl (by omega)
  refine ⟨mem_spread.mpr ⟨lo, L.lo_mem, 0, Nat.zero_le _, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨R, hR, i, hi', rfl⟩ := mem_spread.mp hx
    have := L.bd R hR
    have := C.mono.monotone this.1
    have := C.lt (D hR).1 (D hR).2.1 (L.bd R hR).2
    omega
  · intro x hx
    obtain ⟨R, hR, i, hi', rfl⟩ := mem_spread.mp hx
    obtain ⟨a2, b2, sh2, s2, _, f2⟩ := D hR
    rw [C.rows' R a2 b2 i hi']
    exact Site.member_first s2 (markC_first f2 (mapR_first C.mono (L.first R hR))) i
  · intro x hx u w huw
    obtain ⟨R, hR, i, hi', rfl⟩ := mem_spread.mp hx
    obtain ⟨u', w', q, rfl, rfl⟩ := huw
    obtain ⟨a2, b2, sh2, s2, _, f2⟩ := D hR
    rw [C.rows' R a2 b2 i hi']
    exact s2.old_pair hi' (markC_pair f2 (mapR_pair C.mono (L.old R hR _ _ q)))
  · intro x hx y hy l
    obtain ⟨G, hG, g, hg, rfl⟩ := mem_spread.mp hx
    obtain ⟨R, hR, i, hi', rfl⟩ := mem_spread.mp hy
    exact (own G hG R hR g hg i hi' l).1
  · intro x hx y hy l
    obtain ⟨G, hG, g, hg, rfl⟩ := mem_spread.mp hx
    obtain ⟨R, hR, i, hi', rfl⟩ := mem_spread.mp hy
    exact (own G hG R hR g hg i hi' l.le).2 l
  · obtain ⟨a1, b1, _, s1, _, _⟩ := D L.lo_mem
    rw [show ψ lo = ψ lo + 0 from rfl, C.rows' lo a1 b1 0 (Nat.zero_le _), s1.pivotEq (Nat.zero_le _) (.inl ⟨rfl, rfl⟩), L.start]
  · intro x hx
    obtain ⟨R, hR, i, hi', rfl⟩ := mem_spread.mp hx
    obtain ⟨a2, b2, _, s2, _, _⟩ := D hR
    rw [C.rows' R a2 b2 i hi']
    have := s2.step
    change 2 ≤ (if _ then (C.base R).step else (C.base R).step + 1) + i
    split
    · exact this.trans (Nat.le_add_right _ _)
    · exact (this.trans (Nat.le_succ _)).trans (Nat.le_add_right _ _)
  · intro x hx
    obtain ⟨R, hR, i, hi', rfl⟩ := mem_spread.mp hx
    obtain ⟨a2, b2, sh2, s2, _, f2⟩ := D hR
    have cd := card_markC f2
    rw [mapR_card C.mono] at cd
    have st : (C.base R).step = (row B R).step + ∑ b ∈ (mapR ψ (row B R)).marks, (rec R b).card := rfl
    change (C.base R).pts.card = _ at cd
    have cm := s2.card_member hi'
    obtain ⟨t, ht⟩ := s2.exists_pivot hi'
    rw [C.rows' R a2 b2 i hi']
    by_cases last : i = (U R).card
    · have nx := s2.member_next hi' ht (.inl ⟨last, rfl⟩)
      have el : Row.lim (member (ψ R) (C.base R) (U R) i) = ψ (Row.lim (row B R)) := nth_eq nx.1 nx.2
      rw [if_neg (by tauto)] at cm
      rw [el]
      rcases L.next R hR with ⟨h1, h2, h3⟩ | ⟨h1, R', hR', h2, h3, h4⟩
      · refine .inl ⟨by rw [h1], by omega, fun y hy => ?_⟩
        obtain ⟨G, hG, g, hg, rfl⟩ := mem_spread.mp hy
        rcases Nat.eq_or_lt_of_le (h3 G hG) with k | k
        · subst k; omega
        · have := C.lt (D hG).1 (D hG).2.1 k; omega
      · refine .inr ⟨by omega, ψ R', mem_spread.mpr ⟨R', hR', 0, Nat.zero_le _, rfl⟩, ?_, ?_, ?_⟩
        · have := C.lt a2 b2 h2; omega
        · intro y hy
          obtain ⟨G, hG, g, hg, rfl⟩ := mem_spread.mp hy
          rcases h3 G hG with k | k
          · left
            rcases Nat.eq_or_lt_of_le k with k | k
            · subst k; omega
            · have := C.lt (D hG).1 (D hG).2.1 k; omega
          · right; have := C.mono.monotone k; omega
        · obtain ⟨a3, b3, _, s3, _, _⟩ := D hR'
          rw [show ψ R' = ψ R' + 0 from rfl, C.rows' R' a3 b3 0 (Nat.zero_le _),
            s3.pivotEq (Nat.zero_le _) (.inl ⟨rfl, rfl⟩), h4]
    · obtain ⟨u, hu, pl⟩ := exists_place (U R) (k := i) (by omega)
      have nx := s2.member_next hi' ht (.inr ⟨hu, pl⟩)
      have el : Row.lim (member (ψ R) (C.base R) (U R) i) = u := nth_eq nx.1 nx.2
      rw [el]
      refine .inr ⟨?_, ψ R + (i + 1), mem_spread.mpr ⟨R, hR, i + 1, by omega, rfl⟩, by omega, ?_, ?_⟩
      · have := s2.notLong
        have := L.next R hR
        have : (row B R).pts.card = 2 * (row B R).step ∨ (row B R).pts.card + 1 = 2 * (row B R).step := by
          rcases this with h | h
          · exact .inl h.2.1
          · exact .inr h.1
        split at cm <;> omega
      · intro y hy
        obtain ⟨G, hG, g, hg, rfl⟩ := mem_spread.mp hy
        rcases lt_trichotomy G R with k | k | k
        · left; have := C.lt (D hG).1 (D hG).2.1 k; omega
        · subst k; omega
        · right; have := C.lt a2 b2 k; omega
      · rw [C.rows' R a2 b2 (i + 1) (by omega)]
        exact s2.pivotEq (by omega) (.inr ⟨i, rfl, hu, pl⟩)

/-- no way passes between the pivot and the next point -/
theorem Ladder.final_full : ∀ R ∈ spread ψ U S, ∀ w, OnWay Z (Row.lim (row Z R)) w → w < Row.lim (row Z R) →
    w ≤ Row.pivot (row Z R) := by
  intro x hx w hw l
  obtain ⟨R, hR, i, hi', rfl⟩ := mem_spread.mp hx
  obtain ⟨a2, b2, sh2, s2, mU, f2⟩ := L.data C tz shB nl hh hR
  obtain ⟨t, ht⟩ := s2.exists_pivot hi'
  rw [C.rows' R a2 b2 i hi'] at hw l ⊢
  rw [s2.pivotEq hi' ht]
  by_contra k
  have pt : ψ (Row.pivot (row B R)) ≤ t := by
    rcases ht with ⟨_, e⟩ | ⟨j, _, h, _⟩
    · omega
    · exact (s2.mid t h).1.le
  by_cases last : i = (U R).card
  · have nx := s2.member_next hi' ht (.inl ⟨last, rfl⟩)
    rw [show Row.lim (member (ψ R) (C.base R) (U R) i) = _ from nth_eq nx.1 nx.2] at hw l
    have hwU := (mU w).mpr ⟨by omega, l, hw⟩
    have h2 : ((U R).filter (· < w)).card < (U R).card := by
      refine card_lt_card ⟨filter_subset _ _, fun q => ?_⟩
      have := q hwU; rw [mem_filter] at this; omega
    rcases ht with ⟨e0, _⟩ | ⟨j, ej, mt, plt⟩
    · omega
    · have h1 := place_lt mt (show t < w by omega); omega
  · obtain ⟨u, hu, pl⟩ := exists_place (U R) (k := i) (by omega)
    have nx := s2.member_next hi' ht (.inr ⟨hu, pl⟩)
    rw [show Row.lim (member (ψ R) (C.base R) (U R) i) = u from nth_eq nx.1 nx.2] at hw l
    have hu' := (mU u).mp hu
    have hwU := (mU w).mpr ⟨by omega, by omega, hu'.2.2.trans hw⟩
    have h1 := place_lt hwU l
    rcases ht with ⟨e0, _⟩ | ⟨j, ej, mt, plt⟩
    · omega
    · have := place_lt mt (show t < w by omega); omega
end

/-- **The pivots of a full ladder are all points of the way of a from e on.** -/
theorem Ladder.catch {Z : Diagram} {Q : ℕ → ℕ → Prop} {m e a lo hi : ℕ} {S : Finset ℕ} (tz : Tops Z)
    (shZ : ∀ v, 0 < v → v ≤ Z.length → Shape (row Z v) v) (wz : Ways Z) (L : Ladder Z Q m e a lo hi S)
    (lp : 0 < lo) (hh : hi ≤ Z.length + 1)
    (full : ∀ R ∈ S, ∀ w, OnWay Z (Row.lim (row Z R)) w → w < Row.lim (row Z R) → w ≤ Row.pivot (row Z R)) :
    ∀ w, OnWay Z a w → w < a → e ≤ w → ∃ R ∈ S, Row.pivot (row Z R) = w := by
  have down : ∀ k, ∀ R ∈ S, R ≤ k → ∀ w, OnWay Z (Row.lim (row Z R)) w → w < Row.lim (row Z R) → e ≤ w →
      ∃ R ∈ S, Row.pivot (row Z R) = w := by
    intro k
    induction k with
    | zero => intro R hR l; have := (L.bd R hR).1; omega
    | succ k ih =>
      intro R hR l w hw lw ew
      rcases Nat.eq_or_lt_of_le (full R hR w hw lw) with q | q
      · exact ⟨R, hR, q.symm⟩
      have bR := L.bd R hR
      have sR := shZ R (by omega) (by omega)
      have ne : lo ≠ R := by rintro rfl; have := L.start; omega
      -- the row before R
      have hF : (S.filter (· < R)).Nonempty := ⟨lo, mem_filter.mpr ⟨L.lo_mem, by omega⟩⟩
      set P := (S.filter (· < R)).max' hF with hP
      have mP := mem_filter.mp (max'_mem _ hF)
      rw [← hP] at mP
      have top : ∀ G ∈ S, G < R → G ≤ P := fun G hG l => le_max' _ _ (mem_filter.mpr ⟨hG, l⟩)
      have step : Row.pivot (row Z R) = Row.lim (row Z P) := by
        rcases L.next P mP.1 with ⟨_, _, h⟩ | ⟨_, R', hR', h1, h2, h3⟩
        · have := h R hR; omega
        · have c1 : R' ≤ R := by have := h2 R hR; omega
          have c2 : R ≤ R' := by
            by_contra b; have := top R' hR' (by omega); omega
          rw [← h3, le_antisymm c1 c2]
      have both : OnWay Z (Row.lim (row Z R)) (Row.pivot (row Z R)) :=
        (wz R (by omega) (by omega) _ sR.pivot.1).between tz (wz R (by omega) (by omega) _ sR.lim.1) sR.pivot_lim.le
      have hw' := hw.between tz both q.le
      rw [step] at hw' q
      exact ih P mP.1 (by omega) w hw' q ew
  intro w hw lw ew
  -- the last row
  have hF : S.Nonempty := ⟨lo, L.lo_mem⟩
  rcases L.next (S.max' hF) (max'_mem _ _) with ⟨h, _, _⟩ | ⟨_, R', hR', h, _⟩
  · exact down _ _ (max'_mem _ hF) le_rfl w (by rwa [h]) (by rwa [h]) ew
  · have := le_max' S R' hR'; omega

/-- pivots grow along a ladder -/
theorem Ladder.pivot_lt {Z : Diagram} {Q : ℕ → ℕ → Prop} {m e a lo hi : ℕ} {S : Finset ℕ}
    (L : Ladder Z Q m e a lo hi S) {G R : ℕ} (hG : G ∈ S) (hR : R ∈ S) :
    G < R ↔ Row.pivot (row Z G) < Row.pivot (row Z R) := by
  have key : ∀ G ∈ S, ∀ R ∈ S, G < R → Row.pivot (row Z G) < Row.pivot (row Z R) := by
    intro G hG R hR l
    have p := L.own G hG R hR l.le
    have q := L.own R hR R hR le_rfl
    refine lt_of_cnt (A := (row Z R).pts) ?_
    have := cnt_lt l q.2.1
    rw [p.2.2, q.2.2]; omega
  refine ⟨key G hG R hR, fun h => ?_⟩
  rcases lt_trichotomy G R with k | k | k
  · exact k
  · subst k; omega
  · have := key R hR G hG k; omega

end LogicUnity.CrossRepo.RoadIblpRungs
