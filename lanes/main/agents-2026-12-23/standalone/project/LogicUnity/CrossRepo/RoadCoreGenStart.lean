-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreGenStart; 338 of 397 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadCarlsonElem
import LogicUnity.CrossRepo.RoadCoreGenRef
import LogicUnity.CrossRepo.RoadFreeExtMain
import LogicUnity.CrossRepo.RoadWallsAddPatOccurs

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The start for the assembly

* `univ_ref`: templates reflect in the structure of all ordinals.
* `tgt`: what a set of ordinals has to satisfy so that the free extension of a template can be mapped into it.
* `free_ref`: templates reflect in the free extension.
* `basis`: in a stage, finitely many targets of relation 1 are enough.
* `pat`: a finite set of points of a structure with the laws is realized by a least set of ordinals.
-/

namespace LogicUnity.CrossRepo.RoadCoreGen

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore

open RoadCarlson (acov_zero image_closed covers_iff)

open RoadFree (emp emp_mod emp_sta Pt Str Laws Tm Rea Ref1 Ref2 Refl2 Bel Clo Cov Cv Gd Sta Tgt Fair free run run_ok free_inv free_ref1 free_ref2 free_up io iq io_or_iq w0 st0 ev il ir single_lt_single map_lt_on map_le_on map_lt_iff pt_single single_le_cons lt_single map_ev)

variable {S : Rows} {H : Set O} {a b : O}

/-! ### All ordinals -/

lemma cl_univ : Cl (Set.univ : Set O) :=
  ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ h0 hi => let ⟨p, q, l1, l2, e⟩ := split h0 hi; ⟨p, trivial, q, trivial, l1, l2, e⟩⟩

lemma rl_univ (hS : presents (· ≤ 2) true S) {m : Prop} (s1 : S 1 a b) (s2 : m → S 2 a b) : Rl m S Set.univ a b := by
  intro X Y hX hY hc
  obtain ⟨h, c, i, q⟩ := (RoadCarlson.rf_of_row hS s1 s2).2 X Y (fun x hx => (hX x hx).2) (fun y hy => (hY y hy).2) hc
  exact ⟨h, c, i, fun y hy => ⟨trivial, q y hy⟩⟩

lemma ul_univ (hS : presents (· ≤ 2) true S) (s2 : S 2 a b) (ab : a < b) : UlI S Set.univ a b := by
  intro Z₀ Z₁ T hc hT hZ low
  have lt : ∀ x ∈ Z₀, ∀ y ∈ Z₁, x < y := fun x hx y hy => by
    obtain ⟨h, ⟨c, -⟩, h1, h2⟩ := low x trivial (hZ x hx).2
    by_contra no
    have l := (h2 y hy).2.1
    rw [show x = h x from (h1 x hx).symm] at l
    rcases (not_lt.1 no).eq_or_lt with e | l'
    · rw [e] at l; exact l.false
    · exact l.not_gt (c.mono _ (Finset.mem_union_right _ hy) _ (Finset.mem_union_left _ hx) l')
  have co : RoadCarlson.Cof S Z₀ (Z₀ ∪ Z₁) T a := by
    intro δ hδ
    obtain ⟨h, ⟨c, r⟩, h1, h2⟩ := low δ trivial hδ
    have e : (Z₀ ∪ Z₁).image h = Z₀ ∪ Z₁.image h := by
      rw [Finset.image_union]; congr 1
      ext x; rw [Finset.mem_image]
      exact ⟨fun ⟨y, hy, e⟩ => by rw [← e, h1 y hy]; exact hy, fun hx => ⟨x, hx, h1 x hx⟩⟩
    refine ⟨Z₁.image h, fun y hy => ?_, (covers_iff hc).2 ⟨h, c, e, r⟩⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact (h2 z hz).2
  intro δ _ δb
  obtain ⟨η, hη, hηδ, hηZ⟩ : ∃ η < b, δ ≤ η ∧ ∀ z ∈ Z₀, z ≤ η := by
    rcases Z₀.eq_empty_or_nonempty with rfl | ne
    · exact ⟨δ, δb, le_rfl, by simp⟩
    · obtain ⟨u, hu, mx⟩ := Finset.exists_max_image Z₀ (fun x : O => x) ne
      exact ⟨max δ u, max_lt δb ((hZ u hu).2.trans ab), le_max_left _ _, fun z hz => (mx z hz).trans (le_max_right _ _)⟩
  obtain ⟨Y, hY, hcY⟩ := RoadCarlson.up_of_row hS s2 Z₀ _ T (fun x hx => (hZ x hx).2) hc co η hη
  obtain ⟨h, c, e, r⟩ := (covers_iff hc).1 hcY
  have fx := RoadCarlson.fix c.mono e lt fun x hx y hy => (hηZ x hx).trans_lt (hY y hy).1
  refine ⟨h, ⟨c, r⟩, fx, fun z hz => ⟨trivial, ?_⟩⟩
  have : h z ∈ Z₀ ∪ Y := e ▸ Finset.mem_image_of_mem h (Finset.mem_union_right _ hz)
  rcases Finset.mem_union.1 this with q | q
  · have := c.mono _ (Finset.mem_union_left _ q) _ (Finset.mem_union_right _ hz) (lt _ q _ hz)
    rw [fx _ q] at this; exact absurd this (lt_irrefl _)
  · exact ⟨hηδ.trans_lt (hY _ q).1, (hY _ q).2⟩

theorem univ_ref (hS : presents (· ≤ 2) true S) : (∀ a l, (strOf S Set.univ).R1 a l → Ref1 (strOf S Set.univ) a l) ∧
    ∀ a b, (strOf S Set.univ).R2 a b → Refl2 (strOf S Set.univ) a b :=
  ref_of hS cl_univ (fun _ _ _ _ _ s => rl_univ hS s False.elim) fun _ _ _ _ ab s =>
    ⟨rl_univ hS (presented_row_down hS (by norm_num) (by norm_num) one_le_two s) fun _ => s, ul_univ hS s ab⟩

/-! ### The empty structure -/

lemma gd₀ : Gd emp := emp_mod.gd

variable {Q : Tm O} {e : ℕ → RoadFree.Tri O}

lemma sta₀ (hQ : Clo emp Q) : Sta emp Q := emp_sta hQ

theorem tgt (hS : presents (· ≤ 2) true S) (r : (∀ a l, (strOf S H).R1 a l → Ref1 (strOf S H) a l) ∧
    ∀ a b, (strOf S H).R2 a b → Refl2 (strOf S H) a b) : Tgt emp (strOf S H) ∅ Set.univ :=
  ⟨strOf_laws hS H, isLowerSet_univ, fun _ h => h.elim, fun _ _ _ h => h.elim, False.elim, False.elim, by simp, fun _ _ _ _ h => h.elim,
    fun _ _ h => r.1 _ _ h, fun _ h => r.2 _ _ h⟩

lemma run_new {n : ℕ} (hQ : Clo emp Q) {x} (hx : x ∈ (run emp Q e n).K.E) : ∃ q ∈ (run emp Q e n).Z, x = iq q := by
  have I := (run_ok gd₀ (sta₀ hQ) e n).inv
  rcases io_or_iq x with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · exact (I.eo.1 hx).elim
  · exact ⟨z, I.eq.1 hx, rfl⟩

theorem free_ref (hQ : Clo emp Q) (he : Fair emp e) : (∀ x l, (free emp Q e).R1 x l → Ref1 (free emp Q e) x l) ∧
    ∀ x y, (free emp Q e).R2 x y → Refl2 (free emp Q e) x y := by
  have I := free_inv (e := e) gd₀ (sta₀ hQ)
  have nw : ∀ x ∈ (free emp Q e).E, ∃ q, x = iq q := fun x ⟨n, hx⟩ => (run_new hQ hx).imp fun _ h => h.2
  constructor
  · intro x l h
    obtain ⟨q, rfl⟩ := nw x (I.laws.s1 h).1
    exact free_ref1 gd₀ (sta₀ hQ) he h
  · intro x y h
    obtain ⟨q, rfl⟩ := nw x (I.laws.s2 h).1
    obtain ⟨p, rfl⟩ := nw y (I.laws.s2 h).2.1
    exact ⟨free_ref2 gd₀ (sta₀ hQ) he h, free_up gd₀ (sta₀ hQ) he h⟩

/-- The new points at the start realize the template. -/
theorem start_rea (hQ : Clo emp Q) : Rea (free emp Q e) Q io w0 := by
  have hE : ∀ i, w0 i ∈ (st0 emp Q).E := fun i => .inr ⟨i, rfl⟩
  have par : ∀ {x}, Q.Par x → False := fun {x} h => hQ.par x h
  have hev : ∀ x ∈ RoadFree.Ov (n := Q.n) (∅ : Set O), ∀ y ∈ RoadFree.Ov (n := Q.n) (∅ : Set O), x < y → ev io w0 x < ev io w0 y :=
    RoadFree.ev_mono RoadFree.w0_mono (fun x h => h.elim) fun x h => h.elim
  refine ⟨RoadFree.w0_mono, fun i => ⟨0, hE i⟩, fun i t h => ⟨0, ?_⟩, fun i j h => ⟨0, .inr (.inr ⟨i, j, rfl, rfl, h⟩)⟩,
    fun x i h => (par (.inl ⟨i, h⟩)).elim⟩
  have ov : ∀ z ∈ t, z ∈ RoadFree.Ov (n := Q.n) (∅ : Set O) := by
    rintro z hz x rfl; exact par (.inr ⟨i, t, h, hz⟩)
  have c := hQ.c1 h
  refine ⟨Pt.map (E := RoadFree.Ov (n := Q.n) (∅ : Set O)) ⟨ov, c.1⟩ hev fun z hz => ?_, ?_, .inr ⟨i, t, rfl, h, le_rfl⟩⟩
  · induction z using Lex.rec with | _ z =>
    rcases z with x | j
    · exact (hz x rfl).elim
    · exact hE j
  · exact map_lt_on (l := [ir i]) hev (by simp [RoadFree.Ov]) ov c.2

/-! ### Finitely many targets -/

theorem basis (hQ : Clo emp Q) : ∀ n, ∃ B : Finset (List (O ⊕ₗ ℚ)), ∀ x l, (run emp Q e n).K.R1 x l → ∃ t ∈ B, l ≤ t ∧ (run emp Q e n).K.R1 x t
  | 0 => by
    refine ⟨Q.P1.image fun p => p.2.map (ev io w0), ?_⟩
    rintro x l ⟨h1, h2, ⟨x', -, h⟩ | ⟨i, t, rfl, h, h3⟩⟩
    · exact (h.elim (fun h => h) fun ⟨_, _, h⟩ => h).elim
    · obtain ⟨m, hm⟩ := (start_rea (e := e) hQ).r1 i t h
      have s := (free_inv (e := e) gd₀ (sta₀ hQ)).laws.s1 ⟨m, hm⟩
      refine ⟨_, Finset.mem_image.2 ⟨(i, t), h, rfl⟩, h3, ⟨fun z hz => ?_, s.2.1.2⟩, h2.trans_le h3, .inr ⟨i, t, rfl, h, le_rfl⟩⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      induction u using Lex.rec with | _ u =>
      rcases u with y | j
      · exact (hQ.par y (.inr ⟨i, t, h, hu⟩)).elim
      · exact .inr ⟨j, rfl⟩
  | n + 1 => by
    obtain ⟨B, hB⟩ := basis hQ n
    have ok := run_ok gd₀ (sta₀ hQ) e n
    show ∃ B, ∀ x l, (RoadFree.act emp (run emp Q e n) (e n)).K.R1 x l → ∃ t ∈ B, l ≤ t ∧ (RoadFree.act emp (run emp Q e n) (e n)).K.R1 x t
    unfold RoadFree.act
    split_ifs with mv
    swap
    · exact ⟨B, hB⟩
    obtain ⟨cl, ft⟩ := RoadFree.move_ok gd₀ ok mv
    generalize e n = τ at *
    obtain ⟨d, P, μ⟩ := τ
    have ps := ok.inv.pos d P.n
    have K := ok.inv.laws
    have K' := (RoadFree.ins_inv ok.inv cl ft).laws
    dsimp only at *
    refine ⟨B ∪ {[iq d]} ∪ P.P1.image fun p => p.2.map (ev id (RoadFree.wp (run emp Q e n).Z d P.n)), ?_⟩
    have old : ∀ {t}, Pt (run emp Q e n).K.E t → Pt (RoadFree.ins (run emp Q e n).K (iq d) P μ (RoadFree.wp (run emp Q e n).Z d P.n)).E t :=
      fun h => h.mono Set.subset_union_left
    rintro x l ⟨h1, h2, ⟨hx, t, h, h3⟩ | ⟨i, rfl, ⟨t, h, h3⟩ | ⟨hi, h3 | ⟨t, h, h3⟩⟩⟩⟩
    · obtain ⟨t', m, l1, r⟩ := hB _ _ h
      exact ⟨t', by simp [m], h3.trans l1, old (K.s1 r).2.1, (K.s1 r).2.2, .inl ⟨hx, t', r, le_rfl⟩⟩
    · refine ⟨_, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, t), h, rfl⟩), h3, ?_, h2.trans_le h3, .inr ⟨i, rfl, .inl ⟨t, h, le_rfl⟩⟩⟩
      have c := cl.c1 h
      refine Pt.map (E := RoadFree.Ov (n := P.n) {x | P.Par x}) ⟨?_, c.1⟩ (RoadFree.ev_mono ps.mono (fun _ _ _ _ h => h) fun y hy => ?_) fun z hz => ?_
      · rintro z hz y rfl; exact .inr ⟨i, t, h, hz⟩
      · exact ps.gt y (cl.par y hy) (ft.lt y hy)
      · induction z using Lex.rec with | _ z =>
        rcases z with y | j
        · exact .inl (cl.par y (hz y rfl))
        · exact .inr ⟨j, rfl⟩
    · exact ⟨[iq d], by simp, h3, old (pt_single.2 ft.hd), h2.trans_le h3, .inr ⟨i, rfl, .inr ⟨hi, .inl le_rfl⟩⟩⟩
    · obtain ⟨t', m, l1, r⟩ := hB _ _ h
      exact ⟨t', by simp [m], h3.trans l1, old (K.s1 r).2.1, h2.trans_le (h3.trans l1), .inr ⟨i, rfl, .inr ⟨hi, .inr ⟨t', r, le_rfl⟩⟩⟩⟩

variable {B : Type*} [LinearOrder B] {K : Str B}

/-! ### A finite set of points, realized by a least set -/

/-- Closed under terms and tails. -/
structure Lc (K : Str B) (W : Finset (List B)) : Prop where
  pt : ∀ l ∈ W, Pt K.E l
  one : ∀ l ∈ W, ∀ x ∈ l, [x] ∈ W
  tl : ∀ x l, x :: l ∈ W → l ∈ W

/-- The closure of a set of lists. -/
noncomputable def lc (W : Finset (List B)) : Finset (List B) := W.biUnion fun l => l.tails.toFinset ∪ l.toFinset.image fun x => [x]

lemma sub_lc (W : Finset (List B)) : W ⊆ lc W := fun l hl =>
  Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_union_left _ (List.mem_toFinset.2 ((List.mem_tails _ _).2 (List.suffix_refl l)))⟩

lemma lc_lc {W : Finset (List B)} (h : ∀ l ∈ W, Pt K.E l) : Lc K (lc W) := by
  have m : ∀ l, l ∈ lc W ↔ ∃ w ∈ W, l <:+ w ∨ ∃ x ∈ w, [x] = l := fun l => by simp [lc]
  refine ⟨fun l hl => ?_, fun l hl x hx => ?_, fun x l hl => ?_⟩
  · obtain ⟨w, hw, q | ⟨x, hx, rfl⟩⟩ := (m l).1 hl
    · exact ⟨fun e he => (h w hw).1 e (q.subset he), (h w hw).2.sublist q.sublist⟩
    · exact pt_single.2 ((h w hw).1 x hx)
  · obtain ⟨w, hw, q | ⟨y, hy, rfl⟩⟩ := (m l).1 hl
    · exact (m _).2 ⟨w, hw, .inr ⟨x, q.subset hx, rfl⟩⟩
    · rw [List.mem_singleton.1 hx]; exact (m _).2 ⟨w, hw, .inr ⟨y, hy, rfl⟩⟩
  · obtain ⟨w, hw, q | ⟨y, hy, e⟩⟩ := (m _).1 hl
    · exact (m _).2 ⟨w, hw, .inl ((List.suffix_cons x l).trans q)⟩
    · obtain rfl : l = [] := by simpa using (List.cons.inj e).2.symm
      exact (m _).2 ⟨w, hw, .inl (List.nil_suffix)⟩

/-- `ψ` keeps what holds in `W`. -/
structure Kp (S : Rows) (K : Str B) (W : Finset (List B)) (ψ : B → O) : Prop where
  mono : ∀ x y, [x] ∈ W → [y] ∈ W → x < y → ψ x < ψ y
  ind : ∀ x, [x] ∈ W → Ind (ψ x)
  r1 : ∀ x, [x] ∈ W → ∀ l ∈ W, K.R1 x l → S 1 (ψ x) (l.map ψ).sum
  r2 : ∀ x y, [x] ∈ W → [y] ∈ W → K.R2 x y → S 2 (ψ x) (ψ y)

lemma tail_lt' : ∀ {a : B} {l : List B}, Pt K.E (a :: l) → l < a :: l
  | _, [], _ => List.nil_lt_cons _ _
  | a, b :: l, h => by
    have p := List.pairwise_cons.1 h.2
    rcases (show b ≤ a from p.1 b (by simp)).lt_or_eq with q | rfl
    · exact List.cons_lt_cons_iff.2 (.inl q)
    · exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, tail_lt' ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), p.2⟩⟩)

theorem pat (hS : presents (· ≤ 2) true S) (L : Laws K) {W : Finset (List B)} (hW : Lc K W) : ∃ ψ : B → O, Kp S K W ψ ∧
    (∀ x, [x] ∈ W → ∀ l ∈ W, [x] < l → S 1 (ψ x) (l.map ψ).sum → K.R1 x l) ∧ (∀ x y, [x] ∈ W → [y] ∈ W → x < y → S 2 (ψ x) (ψ y) → K.R2 x y) ∧
    MinSet S 2 (W.image fun l => (l.map ψ).sum) ∧ ∀ χ, Kp S K W χ → ∀ x, [x] ∈ W → ψ x ≤ χ x := by
  let η : Fin W.card → List B := W.orderEmbOfFin rfl
  have ηm : StrictMono η := (W.orderEmbOfFin rfl).strictMono
  have ηW : ∀ i, η i ∈ W := fun i => Finset.orderEmbOfFin_mem _ rfl i
  have ηs : ∀ l ∈ W, ∃ i, η i = l := fun l hl => by
    have : l ∈ Set.range (W.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hl
    exact this
  rcases Nat.eq_zero_or_pos W.card with h0 | h0
  · obtain rfl := Finset.card_eq_zero.1 h0
    exact ⟨fun _ => 0, ⟨by simp, by simp, by simp, by simp⟩, by simp, by simp, ⟨by simp [AddClosed], cov_id _, by simp⟩, by simp⟩
  haveI : Nonempty (Fin W.card) := ⟨⟨0, h0⟩⟩
  let ix : List B → Fin W.card := fun l => if h : ∃ i, η i = l then h.choose else Classical.arbitrary _
  have ηi : ∀ l ∈ W, η (ix l) = l := fun l hl => by
    have h := ηs l hl; simp only [ix, dif_pos h]; exact h.choose_spec
  have iη : ∀ i, ix (η i) = i := fun i => ηm.injective (ηi _ (ηW i))
  have il' : ∀ l ∈ W, ∀ l' ∈ W, (ix l < ix l' ↔ l < l') := fun l hl l' hl' => by rw [← ηm.lt_iff_lt, ηi l hl, ηi l' hl']
  let tm : Fin W.card → List (Fin W.card) := fun i => (η i).map fun x => ix [x]
  have e1 : ∀ i, ∀ x ∈ η i, [x] ∈ W := fun i => hW.one _ (ηW i)
  have mn : ∀ x ∈ {x | [x] ∈ W}, ∀ y ∈ {x | [x] ∈ W}, x < y → ix [x] < ix [y] := fun x hx y hy l => (il' _ hx _ hy).2 (single_lt_single.2 l)
  have tm1 : ∀ x, [x] ∈ W → tm (ix [x]) = [ix [x]] := fun x hx => by simp only [tm, ηi _ hx]; simp
  let P : ℕ → Fin W.card → Fin W.card → Prop := fun k i j => i = j ∨ ∃ x, η i = [x] ∧ ((k = 1 ∧ K.R1 x (η j)) ∨ (k = 2 ∧ ∃ y, η j = [y] ∧ K.R2 x y))
  have P1 : ∀ {i j}, P 1 i j → i = j ∨ ∃ x, η i = [x] ∧ K.R1 x (η j) := by
    rintro i j (h | ⟨x, h, ⟨-, h'⟩ | ⟨h', -⟩⟩)
    · exact .inl h
    · exact .inr ⟨x, h, h'⟩
    · omega
  have P2 : ∀ {i j}, P 2 i j → i = j ∨ ∃ x y, η i = [x] ∧ η j = [y] ∧ K.R2 x y := by
    rintro i j (h | ⟨x, h, ⟨h', -⟩ | ⟨-, y, h1, h2⟩⟩)
    · exact .inl h
    · omega
    · exact .inr ⟨x, y, h, h1, h2⟩
  have Ple : ∀ {i j}, P 1 i j → i ≤ j := fun {i j} h => by
    rcases P1 h with rfl | ⟨x, h1, h2⟩
    · exact le_rfl
    · have := (L.s1 h2).2.2; rw [← h1] at this; exact (ηm.lt_iff_lt.1 this).le
  have q12 : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → k = 1 ∨ k = 2 := fun k _ _ => by omega
  have tms : ∀ i x, η i = [x] → tm i = [i] := fun i x h => by
    have := tm1 x (h ▸ ηW i); rwa [← h, iη] at this
  have pt : RoadWallsAddPat.Pattern 2 tm P := by
    refine ⟨⟨fun i s hs => ?_, fun i => ?_, fun i j l => ?_, fun i h2 => ?_⟩, fun _ _ _ => .inl rfl, ?_, ?_, Ple, ?_, ?_, ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs; exact tm1 x (e1 i x hx)
    · exact (Pt.map (E := {x | [x] ∈ W}) (E' := Set.univ) ⟨e1 i, (hW.pt _ (ηW i)).2⟩ mn fun _ _ => trivial).2
    · exact map_lt_on mn (e1 i) (e1 j) (ηm l)
    · rcases h : η i with _ | ⟨x, _ | ⟨y, l⟩⟩
      · simp [tm, h] at h2
      · simp [tm, h] at h2
      have hi := h ▸ ηW i
      have hx : [x] ∈ W := e1 i x (by simp [h])
      have hl : y :: l ∈ W := hW.tl _ _ hi
      have p := hW.pt _ hi
      refine ⟨ix [x], ix (y :: l), ?_, ?_, ?_⟩
      · rw [← iη i, h, il' _ hx _ hi]; exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, List.nil_lt_cons _ _⟩)
      · rw [← iη i, h, il' _ hl _ hi]; exact tail_lt' p
      · rw [tm1 x hx]
        have : ∀ u ∈ tm (ix (y :: l)), u ≤ ix [x] := fun u hu => by
          simp only [tm, ηi _ hl] at hu
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
          have zx : z ≤ x := (List.pairwise_cons.1 p.2).1 z hz
          have hz' := hW.one _ hl z hz
          rcases zx.lt_or_eq with q | rfl
          · exact (mn z hz' x hx q).le
          · exact le_rfl
        rw [List.filter_cons_of_pos (by simpa using this)]
        simp [tm, h, ηi _ hl]
    · intro k k1 k2 x y z h1 h2
      rcases q12 k k1 k2 with rfl | rfl
      · rcases P1 h1 with rfl | ⟨a, a1, a2⟩
        · exact h2
        rcases P1 h2 with rfl | ⟨b, b1, b2⟩
        · exact h1
        rw [b1] at a2
        exact .inr ⟨a, a1, .inl ⟨rfl, L.tr1 a2 b2⟩⟩
      · rcases P2 h1 with rfl | ⟨a, b, a1, a2, a3⟩
        · exact h2
        rcases P2 h2 with rfl | ⟨b', c, b1, b2, b3⟩
        · exact h1
        rw [a2] at b1; obtain rfl : b = b' := by simpa using b1
        exact .inr ⟨a, a1, .inr ⟨rfl, c, b2, L.tr2 a3 b3⟩⟩
    · intro k k1 k2 x y h
      obtain rfl : k = 1 := by omega
      rcases P2 h with rfl | ⟨a, b, a1, a2, a3⟩
      · exact .inl rfl
      · exact .inr ⟨a, a1, .inl ⟨rfl, by rw [a2]; exact L.sub a3⟩⟩
    · intro x y z xy yz h
      rcases P1 h with rfl | ⟨a, a1, a2⟩
      · exact .inl (le_antisymm xy yz)
      rcases xy.eq_or_lt with rfl | xy
      · exact .inl rfl
      · exact .inr ⟨a, a1, .inl ⟨rfl, L.btw a2 (hW.pt _ (ηW y)) (a1 ▸ ηm xy) (ηm.monotone yz)⟩⟩
    · intro k k1 k2 x y z xy h1 h2
      obtain rfl : k = 1 := by omega
      rcases xy.eq_or_lt with rfl | xy
      · exact .inl rfl
      rcases P2 h1 with rfl | ⟨a, c, a1, a2, a3⟩
      · exact absurd (Ple h2) (not_le.2 xy)
      rcases P1 h2 with rfl | ⟨b, b1, b2⟩
      · exact h1
      rw [a2] at b2
      have : [a] < [b] := by rw [← a1, ← b1]; exact ηm xy
      exact .inr ⟨a, a1, .inr ⟨rfl, b, b1, L.mix a3 b2 (single_lt_single.1 this)⟩⟩
    · intro x y h l
      rcases P1 h with rfl | ⟨a, a1, -⟩
      · exact absurd l (lt_irrefl _)
      · exact tms x a a1
    · intro x y h l
      rcases P2 h with rfl | ⟨a, b, -, a2, -⟩
      · exact absurd l (lt_irrefl _)
      · exact tms y b a2
  obtain ⟨f, F, ex, -, mi⟩ := RoadWallsAddPat.occurs hS le_rfl (by norm_num) pt
  have fs : ∀ l ∈ W, (l.map fun x => f (ix [x])).sum = f (ix l) := fun l hl => by
    have := F.sum (ix l)
    simp only [tm, ηi l hl, List.map_map] at this; exact this
  have fi : ∀ x, [x] ∈ W → Ind (f (ix [x])) := fun x hx => F.ind (ix [x]) _ (by rw [tm1 x hx]; simp)
  have im : (W.image fun l => (l.map fun x => f (ix [x])).sum) = Finset.univ.image f := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨ix l, (fs l hl).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨η i, ηW i, by rw [fs _ (ηW i), iη]⟩
  have least : ∀ χ, Kp S K W χ → ∀ l ∈ W, f (ix l) ≤ (l.map χ).sum := by
    intro χ h l hl
    have ptI : ∀ i, Pt IS ((η i).map χ) := fun i => Pt.map (E := {x | [x] ∈ W}) ⟨e1 i, (hW.pt _ (ηW i)).2⟩ (fun x hx y hy => h.mono x y hx hy) h.ind
    have := mi (fun i => ((η i).map χ).sum) ⟨fun i j l => sum_lt_sum (ptI i) (ptI j) (map_lt_on (fun x hx y hy => h.mono x y hx hy) (e1 i) (e1 j) (ηm l)),
      fun i hi => ?_, fun i => ?_, fun i j k k1 k2 r => ?_⟩ (ix l)
    · rwa [ηi l hl] at this
    · have hl' : (η i).length = 1 := by have := congrArg List.length hi; simpa [tm] using this
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hl'
      rw [hx]; simpa using h.ind x (hx ▸ ηW i)
    · simp only [tm, List.map_map]
      refine congrArg _ (List.map_congr_left fun x hx => ?_)
      simp [Function.comp_apply, ηi _ (e1 i x hx)]
    · rcases q12 k k1 k2 with rfl | rfl
      · rcases P1 r with rfl | ⟨x, h1, h2⟩
        · exact RnHardWall.rows_refl_of_allowed hS k1 k2 _
        · simp only [h1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact h.r1 x (h1 ▸ ηW i) _ (ηW j) h2
      · rcases P2 r with rfl | ⟨x, y, h1, h2, h3⟩
        · exact RnHardWall.rows_refl_of_allowed hS k1 k2 _
        · simp only [h1, h2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact h.r2 x y (h1 ▸ ηW i) (h2 ▸ ηW j) h3
  have kp : Kp S K W fun x => f (ix [x]) := by
    refine ⟨fun x y hx hy l => F.inc (mn x hx y hy l), fi, fun x hx l hl r => ?_, fun x y hx hy r => ?_⟩
    · rw [fs l hl]
      exact (ex _ _ 1 le_rfl one_le_two).2 (.inr ⟨x, ηi _ hx, .inl ⟨rfl, by rwa [ηi _ hl]⟩⟩)
    · exact (ex _ _ 2 one_le_two le_rfl).2 (.inr ⟨x, ηi _ hx, .inr ⟨rfl, y, ηi _ hy, r⟩⟩)
  refine ⟨fun x => f (ix [x]), kp, fun x hx l hl xl s => ?_, fun x y hx hy l s => ?_, ?_, fun χ h x hx => ?_⟩
  · rw [fs l hl] at s
    rcases P1 ((ex _ _ 1 le_rfl one_le_two).1 s) with h | ⟨y, h1, h2⟩
    · exact absurd h ((il' _ hx _ hl).2 xl).ne
    · rw [ηi _ hx] at h1; obtain rfl : x = y := by simpa using h1
      rwa [ηi _ hl] at h2
  · rcases P2 ((ex _ _ 2 one_le_two le_rfl).1 s) with h | ⟨a, b, h1, h2, h3⟩
    · exact absurd h (mn x hx y hy l).ne
    · rw [ηi _ hx] at h1; rw [ηi _ hy] at h2
      obtain rfl : x = a := by simpa using h1
      obtain rfl : y = b := by simpa using h2
      exact h3
  · have cl : AddClosed ((W.image fun l => (l.map fun x => f (ix [x])).sum : Finset O) : Set O) := by rw [im]; exact F.cl
    refine ⟨cl, cov_id _, fun g c _ v hv => ?_⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hv
    have mem : ∀ l ∈ W, (l.map fun x => f (ix [x])).sum ∈ W.image fun l => (l.map fun x => f (ix [x])).sum := fun l hl => Finset.mem_image_of_mem _ hl
    have mem1 : ∀ x, [x] ∈ W → f (ix [x]) ∈ W.image fun l => (l.map fun x => f (ix [x])).sum := fun x hx => by simpa using mem _ hx
    have gs : ∀ l ∈ W, g ((l.map fun x => f (ix [x])).sum) = (l.map fun x => g (f (ix [x]))).sum := fun l hl => by
      have p : Pt IS (l.map fun x => f (ix [x])) := Pt.map (E := {x | [x] ∈ W}) ⟨hW.one l hl, (hW.pt l hl).2⟩ (fun x hx y hy => kp.mono x y hx hy) kp.ind
      rw [acov_lift cl c _ (mem l hl), RoadCoreGen.lift, nf_eq p, List.map_map]; rfl
    show _ ≤ g _
    rw [gs l hl, fs l hl]
    refine least _ ⟨fun x y hx hy l => c.mono _ (mem1 x hx) _ (mem1 y hy) (kp.mono x y hx hy l), fun x hx => c.ind _ (mem1 x hx) (fi x hx), fun x hx l hl r => ?_,
      fun x y hx hy r => c.row _ (mem1 x hx) _ (mem1 y hy) 2 one_le_two le_rfl (kp.r2 x y hx hy r)⟩ l hl
    rw [← gs l hl]; exact c.row _ (mem1 x hx) _ (mem l hl) 1 le_rfl one_le_two (kp.r1 x hx l hl r)
  · simpa using least χ h [x] hx

end LogicUnity.CrossRepo.RoadCoreGen
