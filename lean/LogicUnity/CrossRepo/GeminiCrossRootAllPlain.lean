import LogicUnity.CrossRepo.RoadCrossRootSamePlain

/-!
# CROSS-ROOT: full recursive elimination of `ptr`, `nst`, and `hi` (`AllPlain`)

`RoadCrossRootSamePlain` (`plain_row`) rewrites only the outermost word of a row, leaving
`Wd.ptr`, `Wd.nst`, and `Wd.hi` untouched inside bases, inscribed steps (`Sp.ins`), letters
(`Wd.put`), and `Tr.big` witnesses.

Here we:
1. Prove exact `Desc` uniqueness (`desc_eq_of_rank_eq`, `desc_eq_of_rows_eq`): two valid
   descriptions of the same rank are equal, so two described trees with the same `rows` have
   the exact same `desc`.
2. Define full recursive plainness `TrAllPlain`, `SpAllPlain`, `WdAllPlain` (no `ptr`,
   `nst`, or `hi` anywhere in the tree at any nesting depth) and upgrade `plain_top` /
   `plain_row` to preserve `AllPlain` throughout (`allPlain_top`, `allPlain_amount`,
   `allPlain_row_from_sub`).
3. Prove full recursive elimination (`allPlain_of_plainable`) for every described `TrPlainable`
   tree — covering all leaves, sources, stubs, `big` rows, closed or shut `row`s with `FineW`,
   and open plain `row`s — preserving both exact `rows` and exact `desc`.
4. Prove that the `TrAllPlain` class is closed under arbitrary `FineW` closed/shut rows over
   `TrPlainable` bases (`allPlain_row`), and verify a concrete nested example.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootAllPlain

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## 1. Exact uniqueness of `Desc` -/

/-- Two valid descriptions with the same rank are identical. -/
theorem desc_eq_of_rank_eq {D E : Desc} (hD : D.Ok) (hE : E.Ok) (hr : D.rank = E.rank) :
    D = E := by
  have injEps := epsilon_jump.normal.strictMono.injective
  cases D with
  | low f =>
    cases E with
    | low g =>
      have hfg : f.repr = g.repr := injEps hr
      have hc := NONote.cmp_compares f g
      cases h : NONote.cmp f g with
      | lt =>
        rw [h] at hc
        have hlt : f.repr < g.repr := hc
        exact absurd (hfg ▸ hlt) (lt_irrefl _)
      | eq =>
        rw [h] at hc
        exact congrArg Desc.low hc
      | gt =>
        rw [h] at hc
        have hgt : g.repr < f.repr := hc
        exact absurd (hfg ▸ hgt) (lt_irrefl _)
    | idx d =>
      have hlt : (Desc.low f).rank < (Desc.idx d).rank := by
        have h := cmpG_spec hD hE
        simpa [cmpG] using h
      exact absurd (hr ▸ hlt) (lt_irrefl _)
  | idx c =>
    cases E with
    | low g =>
      have hgt : (Desc.low g).rank < (Desc.idx c).rank := by
        have h := cmpG_spec hD hE
        simpa [cmpG] using h
      exact absurd (hr ▸ hgt) (lt_irrefl _)
    | idx d =>
      have hcd : cnfVal εF c = cnfVal εF d := injEps hr
      exact congrArg Desc.idx (good_unique hD.1 hE.1 hcd)

/-- Two described trees with the same raw tape have the exact same description. -/
theorem desc_eq_of_rows_eq {t t' : Tr} {D E : Desc}
    (hr : t.rows = t'.rows) (hD : t.desc = some D) (hE : t'.desc = some E) :
    D = E :=
  desc_eq_of_rank_eq (t.reads hD).ok (t'.reads hE).ok (plain_rank hr hD hE)

/-! ## 2. Full recursive plainness (`AllPlain`) and sub-plainness (`SubAllPlain`) -/

mutual
/-- Every word anywhere inside the tree (base, steps, letters, witnesses, words) is plain. -/
def TrAllPlain : Tr → Prop
  | .leaf _ _ => True
  | .src _ => True
  | .stub U => TrAllPlain U
  | .row _ U s w => TrAllPlain U ∧ SpAllPlain s ∧ WdAllPlain w
  | .big _ U X s w => TrAllPlain U ∧ TrAllPlain X ∧ SpAllPlain s ∧ WdAllPlain w

/-- Every tree inside an inscribed step is `TrAllPlain`. -/
def SpAllPlain : Sp → Prop
  | .eps => True
  | .ins _ p q => TrAllPlain p ∧ TrAllPlain q

/-- The word has no `ptr`, `nst`, or `hi`, and every embedded step and tree is `AllPlain`. -/
def WdAllPlain : Wd → Prop
  | .one s => SpAllPlain s
  | .put s X => SpAllPlain s ∧ TrAllPlain X
  | .sm s _ _ => SpAllPlain s
  | .cat a b => WdAllPlain a ∧ WdAllPlain b
  | .cap s a => SpAllPlain s ∧ WdAllPlain a
  | .inn s a => SpAllPlain s ∧ WdAllPlain a
  | .ovr s a _ _ => SpAllPlain s ∧ WdAllPlain a
  | .mk s w _ _ => SpAllPlain s ∧ WdAllPlain w
  | .ptr _ _ _ => False
  | .nst _ _ _ _ => False
  | .hi _ _ _ => False
end

theorem wdAllPlain_plain : ∀ (e : Wd), WdAllPlain e → e.Plain
  | .one _, _ => trivial
  | .put _ _, _ => trivial
  | .sm _ _ _, _ => trivial
  | .cat a b, h => ⟨wdAllPlain_plain a h.1, wdAllPlain_plain b h.2⟩
  | .cap _ a, h => wdAllPlain_plain a h.2
  | .inn _ a, h => wdAllPlain_plain a h.2
  | .ovr _ a _ _, h => wdAllPlain_plain a h.2
  | .mk _ w _ _, h => wdAllPlain_plain w h.2
  | .ptr _ _ _, h => absurd h id
  | .nst _ _ _ _, h => absurd h id
  | .hi _ _ _, h => absurd h id

/-- Every leaf step and letter tree inside `w` is `AllPlain` (marks on closings are not constrained). -/
def WdSubAllPlain : Wd → Prop
  | .one s => SpAllPlain s
  | .put s X => SpAllPlain s ∧ TrAllPlain X
  | .sm s _ _ => SpAllPlain s
  | .cat a b => WdSubAllPlain a ∧ WdSubAllPlain b
  | .cap _ a => WdSubAllPlain a
  | .inn _ a => WdSubAllPlain a
  | .ptr _ a b => WdSubAllPlain a ∧ WdSubAllPlain b
  | .ovr _ a _ _ => WdSubAllPlain a
  | .nst _ a b c => (WdSubAllPlain a ∧ WdSubAllPlain b) ∧ WdSubAllPlain c
  | .hi _ w _ => WdSubAllPlain w
  | .mk _ w _ _ => WdSubAllPlain w

theorem spAllPlain_trees {s : Sp} (h : SpAllPlain s) : ∀ X ∈ s.trees, TrAllPlain X := by
  cases s with
  | eps => intro X m; cases m
  | ins i p q =>
    intro X m
    simp only [Sp.trees, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact h.1
    · exact h.2

theorem wdSubAllPlain_trees : ∀ (e : Wd), WdSubAllPlain e → ∀ X ∈ e.trees, TrAllPlain X
  | .one _, h, X, m => spAllPlain_trees h X m
  | .put _ _, h, X, m => by
    simp only [Wd.trees, List.mem_cons] at m
    rcases m with rfl | m
    · exact h.2
    · exact spAllPlain_trees h.1 X m
  | .sm _ _ _, h, X, m => spAllPlain_trees h X m
  | .cat a b, h, X, m => by
    simp only [Wd.trees, List.mem_append] at m
    rcases m with m | m
    · exact wdSubAllPlain_trees a h.1 X m
    · exact wdSubAllPlain_trees b h.2 X m
  | .cap _ a, h, X, m => wdSubAllPlain_trees a h X m
  | .inn _ a, h, X, m => wdSubAllPlain_trees a h X m
  | .ptr _ a b, h, X, m => by
    simp only [Wd.trees, List.mem_append] at m
    rcases m with m | m
    · exact wdSubAllPlain_trees a h.1 X m
    · exact wdSubAllPlain_trees b h.2 X m
  | .ovr _ a _ _, h, X, m => wdSubAllPlain_trees a h X m
  | .nst _ a b c, h, X, m => by
    simp only [Wd.trees, List.mem_append] at m
    rcases m with (m | m) | m
    · exact wdSubAllPlain_trees a h.1.1 X m
    · exact wdSubAllPlain_trees b h.1.2 X m
    · exact wdSubAllPlain_trees c h.2 X m
  | .hi _ w _, h, X, m => wdSubAllPlain_trees w h X m
  | .mk _ w _ _, h, X, m => wdSubAllPlain_trees w h X m

theorem hiW_subAllPlain (s : Sp) : ∀ (m : ℕ) (w : Wd), WdSubAllPlain w → WdSubAllPlain (hiW s m w)
  | 0, w, h => by cases w <;> exact h
  | m + 1, w, h => by
    cases w with
    | cat _ b => exact ⟨h.1, hiW_subAllPlain s m b h.2⟩
    | _ => exact h

theorem norm_subAllPlain : ∀ (e : Wd), WdSubAllPlain e → WdSubAllPlain e.norm
  | .cat a b, h => by rw [Wd.norm]; exact ⟨norm_subAllPlain a h.1, norm_subAllPlain b h.2⟩
  | .cap _ a, h => by rw [Wd.norm]; exact norm_subAllPlain a h
  | .inn _ a, h => by rw [Wd.norm]; exact norm_subAllPlain a h
  | .ptr _ a b, h => by rw [Wd.norm]; exact ⟨norm_subAllPlain a h.1, norm_subAllPlain b h.2⟩
  | .ovr _ a _ _, h => by rw [Wd.norm]; exact norm_subAllPlain a h
  | .nst s a b c, h => by
    rw [Wd.norm]
    exact hiW_subAllPlain s 1 _ ⟨norm_subAllPlain a h.1.1, norm_subAllPlain b h.1.2, norm_subAllPlain c h.2⟩
  | .hi s w N, h => by
    rw [Wd.norm]; split
    · exact hiW_subAllPlain s (N + 1) _ (norm_subAllPlain w h)
    · exact norm_subAllPlain w h
  | .mk _ w _ _, h => by
    rw [Wd.norm]; split
    · exact norm_subAllPlain w h
    · exact norm_subAllPlain w h
  | .one _, h => h
  | .put _ _, h => h
  | .sm _ _ _, h => h

/-! ## 3. Upgrading `plain_top` and `plain_row` to `AllPlain` -/

theorem cat_allPlain {D : Desc} {a b a' b' : Wd} {s s1 : Sp} {k k1 : SKey} {c c1 : Cnf}
    (t : Top D a a' s k c) (t1 : Top D b b' s1 k1 c1) (hs : SpAllPlain s) (hs1 : SpAllPlain s1) :
    ∃ s2 k2 c2, Top D (.cat a b) (.cat a' b') s2 k2 c2 ∧ SpAllPlain s2 := by
  have g := (s.jumps t.key).1
  have g1 := (s1.jumps t1.key).1
  have den : Wd.den (.cat a' b') = Wd.den (.cat a b) := by rw [Wd.den, Wd.den, t.den, t1.den]
  have has : ∀ X, Wd.has X (.cat a' b') = Wd.has X (.cat a b) := fun X => by
    rw [Wd.has, Wd.has, t.has, t1.has]
  rcases slt_total g g1 with l | rfl | l
  · refine ⟨s1, k1, c1, ⟨den, has, t1.key, t1.small, ?_, t1.sum, fun k' g' l' => ?_, rfl,
      fun q => by cases q⟩, hs1⟩
    · rw [Wd.inc, t.low k1 g1 l, Option.bind_some, t1.inc, Option.map_some, add_nil_left]
    · rw [Wd.inc, t.low k' g' (l.trans l'), Option.bind_some, t1.low k' g' l']; rfl
  · refine ⟨s, k, cnfAdd c c1, ⟨den, has, t.key, t.small, ?_, t.sum.add t1.sum, fun k' g' l' => ?_,
      rfl, fun q => by cases q⟩, hs⟩
    · rw [Wd.inc, t.inc, Option.bind_some, t1.inc]; rfl
    · rw [Wd.inc, t.low k' g' l', Option.bind_some, t1.low k' g' l']; rfl
  · refine ⟨s, k, c, ⟨den, has, t.key, t.small, ?_, t.sum, fun k' g' l' => ?_, rfl,
      fun q => by cases q⟩, hs⟩
    · rw [Wd.inc, t.inc, Option.bind_some, t1.low k g l]; rfl
    · rw [Wd.inc, t.low k' g' l', Option.bind_some, t1.low k' g' (l.trans l')]; rfl

mutual
/-- Every plain word of small steps with `WdSubAllPlain` leaves has a `WdAllPlain` sum in a
`SpAllPlain` largest step. -/
theorem allPlain_top {D : Desc} : ∀ (e : Wd), e.Small D → e.Plain → WdSubAllPlain e →
    ∃ e' s k c, Top D e e' s k c ∧ WdAllPlain e' ∧ SpAllPlain s
  | .one s, h, _, hsub => by
    obtain ⟨k, hk, sk, l, f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.one s, s, k, _, ⟨rfl, fun _ => rfl, hk, sk, ?_, ⟨l, f, Bool.false_ne_true⟩,
      fun k' g' lt => ?_, rfl, fun q => by cases q⟩, hsub, hsub⟩
    · rw [Wd.inc, hk, Option.bind_some, absorbS_same g]
    · rw [Wd.inc, hk, Option.bind_some, absorbS_low g' g sk l lt]
  | .put s X, h, _, hsub => by
    obtain ⟨w, hw, k, hk, sk, l, f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.put s X, s, k, _, ⟨rfl, fun _ => rfl, hk, sk, ?_, ⟨l, f, Bool.false_ne_true⟩,
      fun k' g' lt => ?_, rfl, fun q => by cases q⟩, hsub, hsub.1⟩
    · rw [Wd.inc, hk, Option.bind_some, hw, Option.bind_some, absorbS_same g]
    · rw [Wd.inc, hk, Option.bind_some, hw, Option.bind_some, absorbS_low g' g sk l lt]
  | .sm s X n, h, _, hsub => by
    obtain ⟨t, ht, k, hk, sk, l, f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.sm s X n, s, k, _, ⟨rfl, fun _ => rfl, hk, sk, ?_, ⟨l, f, Bool.false_ne_true⟩,
      fun k' g' lt => ?_, rfl, fun q => by cases q⟩, hsub, hsub⟩
    · rw [Wd.inc, hk, Option.bind_some, ht, Option.bind_some, absorbS_same g]
    · rw [Wd.inc, hk, Option.bind_some, ht, Option.bind_some, absorbS_low g' g sk l lt]
  | .cap s0 a, h, pl, hsub => by
    rw [Wd.Small] at h
    obtain ⟨a', s, k, c, t, qa, qs⟩ := allPlain_top a h pl hsub
    exact ⟨_, _, _, _, t.cap s0, ⟨qs, qa⟩, qs⟩
  | .inn s0 a, h, pl, hsub => by
    rw [Wd.Small] at h
    obtain ⟨a', s, k, c, t, qa, qs⟩ := allPlain_top a h pl hsub
    exact ⟨_, _, _, _, t.inn s0, ⟨qs, qa⟩, qs⟩
  | .ovr s0 a X n, h, pl, hsub => by
    rw [Wd.Small] at h
    obtain ⟨⟨f, hf, f0⟩, h⟩ := h
    obtain ⟨a', s, k, c, t, qa, qs⟩ := allPlain_top a h pl hsub
    exact ⟨_, _, _, _, t.ovr s0 hf f0, ⟨qs, qa⟩, qs⟩
  | .cat a b, h, pl, hsub => by
    rw [Wd.Small] at h
    obtain ⟨a', s, k, c, t, qa, qs⟩ := allPlain_top a h.1 pl.1 hsub.1
    obtain ⟨b', s1, k1, c1, t1, qb, qs1⟩ := allPlain_top b h.2 pl.2 hsub.2
    obtain ⟨s2, k2, c2, t2, qs2⟩ := cat_allPlain t t1 qs qs1
    exact ⟨_, s2, k2, c2, t2, ⟨qa, qb⟩, qs2⟩
  | .mk s0 w p v, h, pl, hsub => by
    rw [Wd.Small] at h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨w', s, k, c, t, hd, hp, qw, qs⟩ := allPlain_same w p hm h.2 pl hsub
    exact ⟨_, _, _, _, t.cut s0 v hm hd hp, ⟨qs, qw⟩, qs⟩
  | .ptr _ _ _, _, pl, _ => absurd pl id
  | .nst _ _ _ _, _, pl, _ => absurd pl id
  | .hi _ _ _, _, pl, _ => absurd pl id

theorem allPlain_same {D : Desc} : ∀ (e : Wd) (p : List Dir) {t : ℕ × ℕ},
    e.dS p = some t → e.Small D → e.Plain → WdSubAllPlain e →
    ∃ e' s k c, Top D e e' s k c ∧ e'.dS p = some t ∧ (∀ j, e'.mkpos p j = e.mkpos p j) ∧
      WdAllPlain e' ∧ SpAllPlain s
  | .cat a b, .l :: p, t, hm, h, pl, hsub => by
    rw [Wd.Small] at h
    rw [Wd.dS] at hm
    obtain ⟨a', s, k, c, t, hd, hp, qa, qs⟩ := allPlain_same a p hm h.1 pl.1 hsub.1
    obtain ⟨b', s1, k1, c1, t1, qb, qs1⟩ := allPlain_top b h.2 pl.2 hsub.2
    obtain ⟨s2, k2, c2, t2, qs2⟩ := cat_allPlain t t1 qs qs1
    exact ⟨_, s2, k2, c2, t2, by rw [Wd.dS]; exact hd,
      fun j => by rw [Wd.mkpos, Wd.mkpos, hp], ⟨qa, qb⟩, qs2⟩
  | .cap s0 a, .c :: p, u, hm, h, pl, hsub => by
    rw [Wd.Small] at h
    rcases Wd.dS_cap.mp hm with ⟨hm, z⟩ | hm
    · obtain ⟨a', s, k, c, t, hd, hp, qa, qs⟩ := allPlain_mark a p true hm h pl hsub
      exact ⟨_, s, k, _, t.cap s0, Wd.dS_cap.mpr (.inl ⟨hd, z⟩),
        fun j => by rw [Wd.mkpos, Wd.mkpos, hp], ⟨qs, qa⟩, qs⟩
    · obtain ⟨a', s, k, c, t, hd, hp, qa, qs⟩ := allPlain_same a p hm h pl hsub
      exact ⟨_, s, k, _, t.cap s0, Wd.dS_cap.mpr (.inr hd),
        fun j => by rw [Wd.mkpos, Wd.mkpos, hp], ⟨qs, qa⟩, qs⟩
  | .mk s0 w p v, [.s], u, hq, h, pl, hsub => by
    rw [Wd.Small] at h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨w', s, k, c, t, hd, hp, qw, qs⟩ := allPlain_same w p hm h.2 pl hsub
    exact ⟨_, s, k, _, t.cut s0 v hm hd hp, by rw [Wd.dS, hd]; rw [Wd.dS, hm] at hq; exact hq,
      fun j => by rw [Wd.mkpos, Wd.mkpos, hp], ⟨qs, qw⟩, qs⟩
  | .one _, _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .put _ _, _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .sm _ _ _, _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .inn _ _, _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .ptr _ _ _, _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .ovr _ _ _ _, _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .nst _ _ _ _, _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .hi _ _ _, _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .cat _ _, [], _, h, _, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .r :: _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .c :: _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .s :: _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .cap _ _, [], _, h, _, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .l :: _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .r :: _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .s :: _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, [], _, h, _, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .l :: _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .r :: _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .c :: _, _, h, _, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .s :: _ :: _, _, h, _, _, _ => by simp [Wd.dS] at h

theorem allPlain_mark {D : Desc} : ∀ (e : Wd) (p : List Dir) (o : Bool) {m : ℕ},
    e.dep p o = some m → e.Small D → e.Plain → WdSubAllPlain e →
    ∃ e' s k c, Top D e e' s k c ∧ e'.dep p o = some m ∧ (∀ j, e'.mkpos p j = e.mkpos p j) ∧
      WdAllPlain e' ∧ SpAllPlain s
  | .cat a b, [], o, m, hm, h, pl, hsub => by
    rw [Wd.Small] at h
    obtain ⟨a', s, k, c, t, qa, qs⟩ := allPlain_top a h.1 pl.1 hsub.1
    obtain ⟨b', s1, k1, c1, t1, qb, qs1⟩ := allPlain_top b h.2 pl.2 hsub.2
    obtain ⟨s2, k2, c2, t2, qs2⟩ := cat_allPlain t t1 qs qs1
    exact ⟨_, s2, k2, c2, t2, by rw [Wd.dep] at hm ⊢; exact hm,
      fun j => by rw [Wd.mkpos, Wd.mkpos, t.den], ⟨qa, qb⟩, qs2⟩
  | .cat a b, .l :: p, o, m, hm, h, pl, hsub => by
    rw [Wd.Small] at h
    rw [Wd.dep] at hm
    obtain ⟨a', s, k, c, t, hd, hp, qa, qs⟩ := allPlain_mark a p o hm h.1 pl.1 hsub.1
    obtain ⟨b', s1, k1, c1, t1, qb, qs1⟩ := allPlain_top b h.2 pl.2 hsub.2
    obtain ⟨s2, k2, c2, t2, qs2⟩ := cat_allPlain t t1 qs qs1
    exact ⟨_, s2, k2, c2, t2, by rw [Wd.dep]; exact hd,
      fun j => by rw [Wd.mkpos, Wd.mkpos, hp], ⟨qa, qb⟩, qs2⟩
  | .cat a b, .r :: p, o, m, hm, h, pl, hsub => by
    rw [Wd.Small] at h
    rw [Wd.dep] at hm
    obtain ⟨a', s, k, c, t, qa, qs⟩ := allPlain_top a h.1 pl.1 hsub.1
    obtain ⟨b', s1, k1, c1, t1, hd, hp, qb, qs1⟩ := allPlain_mark b p false hm h.2 pl.2 hsub.2
    obtain ⟨s2, k2, c2, t2, qs2⟩ := cat_allPlain t t1 qs qs1
    exact ⟨_, s2, k2, c2, t2, by rw [Wd.dep]; exact hd,
      fun j => by rw [Wd.mkpos, Wd.mkpos, hp, t.den], ⟨qa, qb⟩, qs2⟩
  | .cap s0 a, .c :: p, o, m, hm, h, pl, hsub => by
    rw [Wd.Small] at h
    rw [Wd.dep] at hm
    obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨a', s, k, c, t, hd', hp, qa, qs⟩ := allPlain_mark a p true hd h pl hsub
    exact ⟨_, s, k, _, t.cap s0, by rw [Wd.dep, hd']; exact congrArg some e,
      fun j => by rw [Wd.mkpos, Wd.mkpos, hp], ⟨qs, qa⟩, qs⟩
  | .cat _ _, .c :: _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .cat _ _, .s :: _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .cap _ _, [], _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .cap _ _, .l :: _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .cap _ _, .r :: _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .cap _ _, .s :: _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .one _, _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .put _ _, _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .sm _ _ _, _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .inn _ _, _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .ptr _ _ _, _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .ovr _ _ _ _, _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .nst _ _ _ _, _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .hi _ _ _, _, _, _, h, _, _, _ => by simp [Wd.dep] at h
  | .mk _ _ _ _, _, _, _, h, _, _, _ => by simp [Wd.dep] at h
end

/-- `AllPlain` upgrade of `plain_amount`: both the rewritten word and its largest step are `AllPlain`. -/
theorem allPlain_amount {D : Desc} {e : Wd} (h : e.FineW) (hsub : WdSubAllPlain e) (b : Bounds D e.trees) :
    ∃ (e' : Wd) (s : Sp) (k : SKey) (c : Cnf),
      WdAllPlain e' ∧ SpAllPlain s ∧ e'.den = e.den ∧ s.key = some k ∧
        e'.inc D k = some c ∧ c.isEmpty ≠ true := by
  obtain ⟨e', s, k, c, t, qe, qs⟩ := allPlain_top e.norm
    (fine_small _ (norm_ok e h).fine (by rw [norm_trees]; exact b))
    (norm_plain e) (norm_subAllPlain e hsub)
  exact ⟨e', s, k, c, qe, qs, t.den.trans (funext (norm_ok e h).den), t.key, t.inc, t.sum.ne⟩

/-- `AllPlain` upgrade of `plain_row` when the base is `TrAllPlain` and leaf steps/letters of `e` are `WdSubAllPlain`. -/
theorem allPlain_row_from_sub {B : Tr} {D : Desc} {o : Op}
    (hBp : TrAllPlain B) (hB : B.desc = some D) (e : Wd)
    (ho : o ≠ .opn ∨ e.shut = true) (h : e.FineW) (hsub : WdSubAllPlain e) :
    ∃ (t : Tr) (s : Sp) (e' : Wd),
      (t = .row o B s e' ∨ ∃ X, t = .big o B X s e') ∧
      TrAllPlain t ∧ t.rows = opRows o B.rows (e.den (slot B.rows)) ∧ t.desc.isSome = true := by
  have ho' : o ≠ .opn ∨ e.norm.shut = true := ho.imp id (norm_shut e h)
  have de := funext (norm_ok e h).den
  rw [← de]
  have rB := B.reads hB
  obtain ⟨N, okN, le, b, q⟩ := max_exists rB.ok e.norm.trees
  have subN : WdSubAllPlain e.norm := norm_subAllPlain e hsub
  obtain ⟨e', s, k, c, t, qe, qs⟩ := allPlain_top e.norm
    (fine_small _ (norm_ok e h).fine b) (norm_plain e) subN
  rcases q with rfl | ⟨X, mX, w, hw, rfl⟩
  · refine ⟨.row o B s e', s, e', .inl rfl, ⟨hBp, qs, qe⟩, by rw [Tr.rows, t.den], ?_⟩
    rw [Tr.desc, hB, Option.bind_some, t.key, Option.bind_some, t.inc, Option.bind_some,
      if_neg (fun q => ho'.elim (fun h => h q.1) fun h => by
        rw [(t.one h).1] at q; exact Bool.noConfusion q.2)]
    exact fin_some t.small t.sum (ho'.imp id fun h => (t.one h).2)
  · have hXp : TrAllPlain X := wdSubAllPlain_trees e.norm subN X mX
    refine ⟨.big o B X s e', s, e', .inr ⟨X, rfl⟩, ⟨hBp, hXp, qs, qe⟩, by rw [Tr.rows, t.den], ?_⟩
    have ld : (cmpG D (pureD w) != .gt) = true := by
      have q := cmpG_spec rB.ok okN
      cases e : cmpG D (pureD w) with
      | lt => rfl
      | eq => rfl
      | gt => rw [e] at q; exact absurd (show (pureD w).rank < D.rank from q) (not_lt.mpr le)
    rw [Tr.desc, hB, Option.bind_some, hw, Option.bind_some, t.key, Option.bind_some, t.inc,
      Option.bind_some, if_pos ⟨ho'.imp id fun h => ⟨t.shut.trans h, (t.one h).1⟩, by
        rw [t.has]; exact Wd.trees_has e.norm mX, ld⟩]
    exact fin_some t.small t.sum (ho'.imp id fun h => (t.one h).2)

/-! ## 4. Full recursive elimination across `Tr`, `Sp`, and `Wd` -/

/-- Structural equivalence of two words with identical denotation, cuts, and width. -/
structure SameShape (w w' : Wd) : Prop where
  den : w'.den = w.den
  parts : w'.parts = w.parts
  tl : w'.tl = w.tl
  wide : w'.wide = w.wide
  shut : w'.shut = w.shut
  dep : ∀ p o, w'.dep p o = w.dep p o
  dS : ∀ p, w'.dS p = w.dS p
  mkpos : ∀ p j, w'.mkpos p j = w.mkpos p j

/-- Strong structural equivalence also preserving `inc`, `fin`, and `has`. -/
structure SameWord (w w' : Wd) : Prop extends SameShape w w' where
  inc : ∀ D k, w'.inc D k = w.inc D k
  fin : ∀ k, w'.fin k = w.fin k
  has : ∀ X, w'.has X = w.has X

mutual
/-- A tree whose every row is either closed/shut with `FineW` (reducible via `plain_row`) or
already has a plain word whose embedded steps and letters are recursively `Plainable`. -/
def TrPlainable : Tr → Prop
  | .leaf _ _ => True
  | .src _ => True
  | .stub U => TrPlainable U
  | .row o U s w => TrPlainable U ∧
      (((o ≠ .opn ∨ w.shut = true) ∧ w.FineW ∧ WdSubPlainable w) ∨
       (SpPlainable s ∧ w.Plain ∧ WdTreePlainable w))
  | .big _ U X s w => TrPlainable U ∧ TrPlainable X ∧
      ((w.FineW ∧ WdSubPlainable w) ∨ (SpPlainable s ∧ w.Plain ∧ WdTreePlainable w))

def SpPlainable : Sp → Prop
  | .eps => True
  | .ins _ p q => TrPlainable p ∧ TrPlainable q

/-- Leaf steps and letter trees of `w` are `Plainable` (marks on closings are ignored). -/
def WdSubPlainable : Wd → Prop
  | .one s => SpPlainable s
  | .put s X => SpPlainable s ∧ TrPlainable X
  | .sm s _ _ => SpPlainable s
  | .cat a b => WdSubPlainable a ∧ WdSubPlainable b
  | .cap _ a => WdSubPlainable a
  | .inn _ a => WdSubPlainable a
  | .ptr _ a b => WdSubPlainable a ∧ WdSubPlainable b
  | .ovr _ a _ _ => WdSubPlainable a
  | .nst _ a b c => (WdSubPlainable a ∧ WdSubPlainable b) ∧ WdSubPlainable c
  | .hi _ w _ => WdSubPlainable w
  | .mk _ w _ _ => WdSubPlainable w

/-- Every step (including closing marks) and every letter tree in `w` is `Plainable`. -/
def WdTreePlainable : Wd → Prop
  | .one s => SpPlainable s
  | .put s X => SpPlainable s ∧ TrPlainable X
  | .sm s _ _ => SpPlainable s
  | .cat a b => WdTreePlainable a ∧ WdTreePlainable b
  | .cap s a => SpPlainable s ∧ WdTreePlainable a
  | .inn s a => SpPlainable s ∧ WdTreePlainable a
  | .ptr s a b => SpPlainable s ∧ WdTreePlainable a ∧ WdTreePlainable b
  | .ovr s a _ _ => SpPlainable s ∧ WdTreePlainable a
  | .nst s a b c => SpPlainable s ∧ (WdTreePlainable a ∧ WdTreePlainable b) ∧ WdTreePlainable c
  | .hi s w _ => SpPlainable s ∧ WdTreePlainable w
  | .mk s w _ _ => SpPlainable s ∧ WdTreePlainable w
end

mutual
theorem trAllPlain_plainable : ∀ (t : Tr), TrAllPlain t → TrPlainable t
  | .leaf _ _, _ => trivial
  | .src _, _ => trivial
  | .stub U, h => trAllPlain_plainable U h
  | .row _ U s w, ⟨hU, hs, hw⟩ =>
    ⟨trAllPlain_plainable U hU, .inr ⟨spAllPlain_plainable s hs, wdAllPlain_plain w hw, wdAllPlain_treePlainable w hw⟩⟩
  | .big _ U X s w, ⟨hU, hX, hs, hw⟩ =>
    ⟨trAllPlain_plainable U hU, trAllPlain_plainable X hX,
      .inr ⟨spAllPlain_plainable s hs, wdAllPlain_plain w hw, wdAllPlain_treePlainable w hw⟩⟩

theorem spAllPlain_plainable : ∀ (s : Sp), SpAllPlain s → SpPlainable s
  | .eps, _ => trivial
  | .ins _ p q, ⟨hp, hq⟩ => ⟨trAllPlain_plainable p hp, trAllPlain_plainable q hq⟩

theorem wdAllPlain_treePlainable : ∀ (w : Wd), WdAllPlain w → WdTreePlainable w
  | .one s, hs => spAllPlain_plainable s hs
  | .put s X, ⟨hs, hX⟩ => ⟨spAllPlain_plainable s hs, trAllPlain_plainable X hX⟩
  | .sm s _ _, hs => spAllPlain_plainable s hs
  | .cat a b, ⟨ha, hb⟩ => ⟨wdAllPlain_treePlainable a ha, wdAllPlain_treePlainable b hb⟩
  | .cap s a, ⟨hs, ha⟩ => ⟨spAllPlain_plainable s hs, wdAllPlain_treePlainable a ha⟩
  | .inn s a, ⟨hs, ha⟩ => ⟨spAllPlain_plainable s hs, wdAllPlain_treePlainable a ha⟩
  | .ovr s a _ _, ⟨hs, ha⟩ => ⟨spAllPlain_plainable s hs, wdAllPlain_treePlainable a ha⟩
  | .mk s w _ _, ⟨hs, hw⟩ => ⟨spAllPlain_plainable s hs, wdAllPlain_treePlainable w hw⟩
  | .ptr _ _ _, h => absurd h id
  | .nst _ _ _ _, h => absurd h id
  | .hi _ _ _, h => absurd h id
end

theorem wdTreePlainable_sub : ∀ (w : Wd), WdTreePlainable w → WdSubPlainable w
  | .one _, h => h
  | .put _ _, h => h
  | .sm _ _ _, h => h
  | .cat a b, ⟨ha, hb⟩ => ⟨wdTreePlainable_sub a ha, wdTreePlainable_sub b hb⟩
  | .cap _ a, ⟨_, ha⟩ => wdTreePlainable_sub a ha
  | .inn _ a, ⟨_, ha⟩ => wdTreePlainable_sub a ha
  | .ptr _ a b, ⟨_, ha, hb⟩ => ⟨wdTreePlainable_sub a ha, wdTreePlainable_sub b hb⟩
  | .ovr _ a _ _, ⟨_, ha⟩ => wdTreePlainable_sub a ha
  | .nst _ a b c, ⟨_, ⟨ha, hb⟩, hc⟩ => ⟨⟨wdTreePlainable_sub a ha, wdTreePlainable_sub b hb⟩, wdTreePlainable_sub c hc⟩
  | .hi _ w _, ⟨_, hw⟩ => wdTreePlainable_sub w hw
  | .mk _ w _ _, ⟨_, hw⟩ => wdTreePlainable_sub w hw

theorem wdAllPlain_subPlainable {w : Wd} (h : WdAllPlain w) : WdSubPlainable w :=
  wdTreePlainable_sub w (wdAllPlain_treePlainable w h)

mutual
/-- **Full recursive plain-class elimination**: every described `TrPlainable` tree has a `TrAllPlain`
tree (no `ptr`, `nst`, or `hi` anywhere at any nesting depth) with the exact same `rows` and
the exact same `desc`. -/
theorem allPlain_of_plainable : ∀ (t : Tr) {D : Desc}, TrPlainable t → t.desc = some D →
    ∃ t' : Tr, TrAllPlain t' ∧ t'.rows = t.rows ∧ t'.desc = some D
  | .leaf U n, _, _, hD => ⟨.leaf U n, trivial, rfl, hD⟩
  | .src p, _, _, hD => ⟨.src p, trivial, rfl, hD⟩
  | .stub U, D, hP, hD => by
    rw [Tr.desc] at hD
    obtain ⟨DU, hDU, rfl⟩ := Option.map_eq_some_iff.mp hD
    obtain ⟨U', hUp, hUr, hUd⟩ := allPlain_of_plainable U hP hDU
    exact ⟨.stub U', hUp, by rw [Tr.rows, Tr.rows, hUr], by rw [Tr.desc, hUd]; rfl⟩
  | .row o U s w, D, ⟨hUP, hCase⟩, hD => by
    have hD' := hD
    rw [Tr.desc] at hD'
    obtain ⟨DU, hDU, hD'⟩ := Option.bind_eq_some_iff.mp hD'
    obtain ⟨k, hk, hD'⟩ := Option.bind_eq_some_iff.mp hD'
    obtain ⟨c, hc, hD'⟩ := Option.bind_eq_some_iff.mp hD'
    obtain ⟨U', hUp, hUr, hUd⟩ := allPlain_of_plainable U hUP hDU
    rcases hCase with ⟨ho, hfw, hsub⟩ | ⟨hsP, hpl, htp⟩
    · obtain ⟨w', hwsub, hwfw, hsh⟩ := subAllPlain_of_fineW w hfw hsub
      have ho' : o ≠ .opn ∨ w'.shut = true := ho.imp id (fun h => hsh.shut.trans h)
      obtain ⟨t', _, _, _, htp', htr, htd⟩ := allPlain_row_from_sub hUp hUd w' ho' hwfw hwsub
      obtain ⟨D', hD''⟩ := Option.isSome_iff_exists.mp htd
      have hrows : t'.rows = (Tr.row o U s w).rows := by
        rw [htr, Tr.rows, hUr, hsh.den]
      have heq : D' = D := desc_eq_of_rows_eq hrows hD'' hD
      exact ⟨t', htp', hrows, heq ▸ hD''⟩
    · obtain ⟨s', hsp, hsst, hsk, _⟩ := allPlain_sp_of_plainable s hsP hk
      obtain ⟨w', hwp, hsw⟩ := allPlain_wd_of_plain w hpl htp hc
      refine ⟨.row o U' s' w', ⟨hUp, hsp, hwp⟩,
        by rw [Tr.rows, Tr.rows, hUr, hsw.den], ?_⟩
      rw [Tr.desc, hUd, Option.bind_some, hsk, hk, Option.bind_some,
        hsw.inc, hc, Option.bind_some, hsw.fin]
      exact hD'
  | .big o U X s w, D, ⟨hUP, hXP, hCase⟩, hD => by
    have hD' := hD
    rw [Tr.desc] at hD'
    obtain ⟨DU, hDU, hD'⟩ := Option.bind_eq_some_iff.mp hD'
    obtain ⟨x, hx, hD'⟩ := Option.bind_eq_some_iff.mp hD'
    obtain ⟨DX, hDX, hx'⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨k, hk, hD'⟩ := Option.bind_eq_some_iff.mp hD'
    obtain ⟨c, hc, hD'⟩ := Option.bind_eq_some_iff.mp hD'
    obtain ⟨U', hUp, hUr, hUd⟩ := allPlain_of_plainable U hUP hDU
    obtain ⟨X', hXp, hXr, hXd⟩ := allPlain_of_plainable X hXP hDX
    rcases hCase with ⟨hfw, hsub⟩ | ⟨hsP, hpl, htp⟩
    · split at hD'
      next hcond =>
        have ho : o ≠ .opn ∨ w.shut = true := hcond.1.imp id (fun h => h.1)
        obtain ⟨w', hwsub, hwfw, hsh⟩ := subAllPlain_of_fineW w hfw hsub
        have ho' : o ≠ .opn ∨ w'.shut = true := ho.imp id (fun h => hsh.shut.trans h)
        obtain ⟨t', _, _, _, htp', htr, htd⟩ := allPlain_row_from_sub hUp hUd w' ho' hwfw hwsub
        obtain ⟨D', hD''⟩ := Option.isSome_iff_exists.mp htd
        have hrows : t'.rows = (Tr.big o U X s w).rows := by
          rw [htr, Tr.rows, hUr, hsh.den]
        have heq : D' = D := desc_eq_of_rows_eq hrows hD'' hD
        exact ⟨t', htp', hrows, heq ▸ hD''⟩
      next => cases hD'
    · obtain ⟨s', hsp, hsst, hsk, _⟩ := allPlain_sp_of_plainable s hsP hk
      obtain ⟨w', hwp, hsw⟩ := allPlain_wd_of_plain w hpl htp hc
      refine ⟨.big o U' X' s' w', ⟨hUp, hXp, hsp, hwp⟩,
        by rw [Tr.rows, Tr.rows, hUr, hsw.den], ?_⟩
      rw [Tr.desc, hUd, Option.bind_some, hXd, Option.bind_some, hx', Option.bind_some,
        hsk, hk, Option.bind_some, hsw.inc, hc, Option.bind_some, hsw.shut, hsw.fin, hXr, hsw.has]
      exact hD'

/-- Recursive `SpAllPlain` rewriting for inscribed steps `Sp`. -/
theorem allPlain_sp_of_plainable : ∀ (s : Sp) {k : SKey}, SpPlainable s → s.key = some k →
    ∃ s' : Sp, SpAllPlain s' ∧ s'.step = s.step ∧ s'.key = s.key ∧ ∀ X, s'.has X = s.has X
  | .eps, _, _, _ => ⟨.eps, trivial, rfl, rfl, fun _ => rfl⟩
  | .ins i p q, _, ⟨hpP, hqP⟩, hk => by
    rw [Sp.key] at hk
    obtain ⟨u, hu, hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨Dp, hDp, hu'⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨v, hv, hk⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨Dq, hDq, hv'⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨p', hpp, hpr, hpd⟩ := allPlain_of_plainable p hpP hDp
    obtain ⟨q', hqp, hqr, hqd⟩ := allPlain_of_plainable q hqP hDq
    refine ⟨.ins i p' q', ⟨hpp, hqp⟩,
      by rw [Sp.step, Sp.step, hpr, hqr],
      by rw [Sp.key, Sp.key, hpd, hqd, hDp, hDq],
      fun X => by simp only [Sp.has, hpr, hqr]⟩

/-- Recursive rewriting of all leaf steps and letter trees inside a `FineW` word. -/
theorem subAllPlain_of_fineW : ∀ (w : Wd), w.FineW → WdSubPlainable w →
    ∃ w' : Wd, WdSubAllPlain w' ∧ w'.FineW ∧ SameShape w w'
  | .one s, hfw, hsP => by
    obtain ⟨k, hk, hf, hq⟩ := hfw
    obtain ⟨s', hsp, hsst, hsk, _⟩ := allPlain_sp_of_plainable s hsP hk
    refine ⟨.one s', hsp, ⟨k, hsk.trans hk, hf, hq⟩,
      ⟨by rw [Wd.den, Wd.den, hsst], rfl, rfl, rfl, rfl,
        fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  | .put s X, ⟨expr, hexpr, hfa⟩, ⟨hsP, hXP⟩ => by
    obtain ⟨k, hk, hf, hq⟩ := hfa
    obtain ⟨DX, hDX, hexpr'⟩ := Option.bind_eq_some_iff.mp hexpr
    obtain ⟨s', hsp, hsst, hsk, _⟩ := allPlain_sp_of_plainable s hsP hk
    obtain ⟨X', hXp, hXr, hXd⟩ := allPlain_of_plainable X hXP hDX
    refine ⟨.put s' X', ⟨hsp, hXp⟩,
      ⟨expr, by rw [hXd, Option.bind_some, hexpr'], ⟨k, hsk.trans hk, hf, hq⟩⟩,
      ⟨by rw [Wd.den, Wd.den, hsst, hXr], rfl, rfl, rfl, rfl,
        fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  | .sm s X n, ⟨f, hf, hfa⟩, hsP => by
    obtain ⟨k, hk, hfn, hq⟩ := hfa
    obtain ⟨s', hsp, hsst, hsk, _⟩ := allPlain_sp_of_plainable s hsP hk
    refine ⟨.sm s' X n, hsp, ⟨f, hf, ⟨k, hsk.trans hk, hfn, hq⟩⟩,
      ⟨by rw [Wd.den, Wd.den, hsst], rfl, rfl, rfl, rfl,
        fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  | .cat a b, ⟨ha, hb⟩, ⟨haP, hbP⟩ => by
    obtain ⟨a', hasub, hafw, hash⟩ := subAllPlain_of_fineW a ha haP
    obtain ⟨b', hbsub, hbfw, hbsh⟩ := subAllPlain_of_fineW b hb hbP
    refine ⟨.cat a' b', ⟨hasub, hbsub⟩, ⟨hafw, hbfw⟩,
      ⟨by rw [Wd.den, Wd.den, hash.den, hbsh.den],
       by funext m; cases m with
          | zero => rw [Wd.parts, Wd.parts, hash.den]
          | succ m => rw [Wd.parts, Wd.parts, hbsh.parts],
       by funext m; cases m with
          | zero => rw [Wd.tl, Wd.tl, hbsh.den]
          | succ m => rw [Wd.tl, Wd.tl, hbsh.tl],
       by rw [Wd.wide, Wd.wide, hbsh.wide],
       rfl,
       fun p o => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.dep, hash.dep, hbsh.dep],
       fun p => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.dS, hash.dS],
       fun p j => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.mkpos, hash.den, hash.mkpos, hbsh.mkpos]⟩⟩
  | .cap s a, ha, haP => by
    obtain ⟨a', hasub, hafw, hash⟩ := subAllPlain_of_fineW a ha haP
    refine ⟨.cap s a', hasub, hafw,
      ⟨by rw [Wd.den, Wd.den, hash.den], rfl, rfl, rfl, rfl,
       fun p o => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.dep, hash.dep],
       fun p => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.dS, hash.dep, hash.dS],
       fun p j => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.mkpos, hash.mkpos]⟩⟩
  | .inn s a, ha, haP => by
    obtain ⟨a', hasub, hafw, hash⟩ := subAllPlain_of_fineW a ha haP
    refine ⟨.inn s a', hasub, hafw,
      ⟨by rw [Wd.den, Wd.den, hash.den], rfl, rfl, rfl, rfl,
       fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  | .ptr s a b, ⟨ha, hb⟩, ⟨haP, hbP⟩ => by
    obtain ⟨a', hasub, hafw, hash⟩ := subAllPlain_of_fineW a ha haP
    obtain ⟨b', hbsub, hbfw, hbsh⟩ := subAllPlain_of_fineW b hb hbP
    refine ⟨.ptr s a' b', ⟨hasub, hbsub⟩, ⟨hafw, hbfw⟩,
      ⟨by rw [Wd.den, Wd.den, hash.den, hbsh.den], rfl, rfl, rfl, rfl,
       fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  | .ovr s a X n, ⟨hf, ha⟩, haP => by
    obtain ⟨a', hasub, hafw, hash⟩ := subAllPlain_of_fineW a ha haP
    refine ⟨.ovr s a' X n, hasub, ⟨hf, hafw⟩,
      ⟨by rw [Wd.den, Wd.den, hash.den], rfl, rfl, rfl, rfl,
       fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  | .nst s a b c, ⟨⟨ha, hb⟩, hc⟩, ⟨⟨haP, hbP⟩, hcP⟩ => by
    obtain ⟨a', hasub, hafw, hash⟩ := subAllPlain_of_fineW a ha haP
    obtain ⟨b', hbsub, hbfw, hbsh⟩ := subAllPlain_of_fineW b hb hbP
    obtain ⟨c', hcsub, hcfw, hcsh⟩ := subAllPlain_of_fineW c hc hcP
    refine ⟨.nst s a' b' c', ⟨⟨hasub, hbsub⟩, hcsub⟩, ⟨⟨hafw, hbfw⟩, hcfw⟩,
      ⟨by rw [Wd.den, Wd.den, hash.den, hbsh.den, hcsh.den], rfl, rfl, rfl, rfl,
       fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  | .hi s w N, ⟨hw, hfw⟩, hwP => by
    obtain ⟨w', hwsub, hwfw, hwsh⟩ := subAllPlain_of_fineW w hfw hwP
    refine ⟨.hi s w' N, hwsub, ⟨hwsh.wide.symm ▸ hw, hwfw⟩,
      ⟨by rw [Wd.den, Wd.den, hwsh.wide, hwsh.parts, hwsh.tl, hwsh.den], rfl, rfl, rfl, rfl,
       fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  | .mk s w p v, ⟨hd, hfw⟩, hwP => by
    obtain ⟨w', hwsub, hwfw, hwsh⟩ := subAllPlain_of_fineW w hfw hwP
    refine ⟨.mk s w' p v, hwsub, ⟨by rw [hwsh.dS]; exact hd, hwfw⟩,
      ⟨by funext j; rw [Wd.den, Wd.den, hwsh.dS, hwsh.den]; simp [hwsh.mkpos],
       rfl, rfl, rfl, rfl,
       fun _ _ => rfl,
       fun q => by rcases q with _ | ⟨_ | _ | _ | _, _ | ⟨_, _⟩⟩ <;> simp [Wd.dS, hwsh.dS],
       fun q j => by rcases q with _ | ⟨_ | _ | _ | _, q⟩ <;> simp [Wd.mkpos, hwsh.mkpos]⟩⟩

/-- Recursive in-place `WdAllPlain` rewriting for a word that is already `Plain` and has `w.inc D k = some c`. -/
theorem allPlain_wd_of_plain : ∀ (w : Wd) {D : Desc} {k : SKey} {c : Cnf},
    w.Plain → WdTreePlainable w → w.inc D k = some c →
    ∃ w' : Wd, WdAllPlain w' ∧ SameWord w w'
  | .one s, _, _, _, _, hsP, hinc => by
    rw [Wd.inc] at hinc
    obtain ⟨k', hk', _⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨s', hsp, hsst, hsk, hshas⟩ := allPlain_sp_of_plainable s hsP hk'
    refine ⟨.one s', hsp, ⟨⟨by rw [Wd.den, Wd.den, hsst], rfl, rfl, rfl, rfl,
      fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
      fun D' k'' => by rw [Wd.inc, Wd.inc, hsk],
      fun k'' => by rw [Wd.fin, Wd.fin, hsk],
      fun X => by rw [Wd.has, Wd.has, hshas]⟩⟩
  | .put s X, _, _, _, _, ⟨hsP, hXP⟩, hinc => by
    rw [Wd.inc] at hinc
    obtain ⟨k', hk', hinc⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨expr, hexpr, _⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨DX, hDX, _⟩ := Option.bind_eq_some_iff.mp hexpr
    obtain ⟨s', hsp, hsst, hsk, hshas⟩ := allPlain_sp_of_plainable s hsP hk'
    obtain ⟨X', hXp, hXr, hXd⟩ := allPlain_of_plainable X hXP hDX
    refine ⟨.put s' X', ⟨hsp, hXp⟩, ⟨⟨by rw [Wd.den, Wd.den, hsst, hXr], rfl, rfl, rfl, rfl,
      fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
      fun D' k'' => by rw [Wd.inc, Wd.inc, hsk, hXd, hDX],
      fun k'' => by rw [Wd.fin, Wd.fin, hsk],
      fun Y => by rw [Wd.has, Wd.has, hshas, hXr]⟩⟩
  | .sm s X n, _, _, _, _, hsP, hinc => by
    rw [Wd.inc] at hinc
    obtain ⟨k', hk', _⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨s', hsp, hsst, hsk, hshas⟩ := allPlain_sp_of_plainable s hsP hk'
    refine ⟨.sm s' X n, hsp, ⟨⟨by rw [Wd.den, Wd.den, hsst], rfl, rfl, rfl, rfl,
      fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
      fun D' k'' => by rw [Wd.inc, Wd.inc, hsk],
      fun k'' => by rw [Wd.fin, Wd.fin, hsk],
      fun Y => by rw [Wd.has, Wd.has, hshas]⟩⟩
  | .cat a b, _, _, _, ⟨hpa, hpb⟩, ⟨haP, hbP⟩, hinc => by
    rw [Wd.inc] at hinc
    obtain ⟨ca, hca, hinc⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨cb, hcb, _⟩ := Option.map_eq_some_iff.mp hinc
    obtain ⟨a', hap, hasw⟩ := allPlain_wd_of_plain a hpa haP hca
    obtain ⟨b', hbp, hbsw⟩ := allPlain_wd_of_plain b hpb hbP hcb
    refine ⟨.cat a' b', ⟨hap, hbp⟩,
      ⟨⟨by rw [Wd.den, Wd.den, hasw.den, hbsw.den],
        by funext m; cases m with
           | zero => rw [Wd.parts, Wd.parts, hasw.den]
           | succ m => rw [Wd.parts, Wd.parts, hbsw.parts],
        by funext m; cases m with
           | zero => rw [Wd.tl, Wd.tl, hbsw.den]
           | succ m => rw [Wd.tl, Wd.tl, hbsw.tl],
        by rw [Wd.wide, Wd.wide, hbsw.wide],
        rfl,
        fun p o => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.dep, hasw.dep, hbsw.dep],
        fun p => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.dS, hasw.dS],
        fun p j => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.mkpos, hasw.den, hasw.mkpos, hbsw.mkpos]⟩,
       fun D' k'' => by rw [Wd.inc, Wd.inc, hasw.inc, hbsw.inc],
       fun k'' => by rw [Wd.fin, Wd.fin, hbsw.fin],
       fun Y => by rw [Wd.has, Wd.has, hasw.has, hbsw.has]⟩⟩
  | .cap s a, _, _, _, hpa, ⟨hsP, haP⟩, hinc => by
    rw [Wd.inc] at hinc
    obtain ⟨k', hk', hinc⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨ca, hca, _⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨s', hsp, _, hsk, _⟩ := allPlain_sp_of_plainable s hsP hk'
    obtain ⟨a', hap, hasw⟩ := allPlain_wd_of_plain a hpa haP hca
    refine ⟨.cap s' a', ⟨hsp, hap⟩,
      ⟨⟨by rw [Wd.den, Wd.den, hasw.den], rfl, rfl, rfl, rfl,
        fun p o => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.dep, hasw.dep],
        fun p => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.dS, hasw.dep, hasw.dS],
        fun p j => by rcases p with _ | ⟨_ | _ | _ | _, p⟩ <;> simp [Wd.mkpos, hasw.mkpos]⟩,
       fun D' k'' => by rw [Wd.inc, Wd.inc, hsk]; simp only [hasw.inc],
       fun k'' => by rw [Wd.fin, Wd.fin, hsk],
       fun Y => by rw [Wd.has, Wd.has, hasw.has]⟩⟩
  | .inn s a, _, _, _, hpa, ⟨hsP, haP⟩, hinc => by
    rw [Wd.inc] at hinc
    obtain ⟨k', hk', hinc⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨ca, hca, _⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨s', hsp, _, hsk, _⟩ := allPlain_sp_of_plainable s hsP hk'
    obtain ⟨a', hap, hasw⟩ := allPlain_wd_of_plain a hpa haP hca
    refine ⟨.inn s' a', ⟨hsp, hap⟩,
      ⟨⟨by rw [Wd.den, Wd.den, hasw.den], rfl, rfl, rfl, rfl,
        fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
       fun D' k'' => by rw [Wd.inc, Wd.inc, hsk]; simp only [hasw.inc],
       fun k'' => by rw [Wd.fin, Wd.fin, hsk],
       fun Y => by rw [Wd.has, Wd.has, hasw.has]⟩⟩
  | .ovr s a X n, _, _, _, hpa, ⟨hsP, haP⟩, hinc => by
    rw [Wd.inc] at hinc
    obtain ⟨k', hk', hinc⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨ca, hca, _⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨s', hsp, _, hsk, _⟩ := allPlain_sp_of_plainable s hsP hk'
    obtain ⟨a', hap, hasw⟩ := allPlain_wd_of_plain a hpa haP hca
    refine ⟨.ovr s' a' X n, ⟨hsp, hap⟩,
      ⟨⟨by rw [Wd.den, Wd.den, hasw.den], rfl, rfl, rfl, rfl,
        fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
       fun D' k'' => by rw [Wd.inc, Wd.inc, hsk]; simp only [hasw.inc],
       fun k'' => by rw [Wd.fin, Wd.fin, hsk],
       fun Y => by rw [Wd.has, Wd.has, hasw.has]⟩⟩
  | .mk s w p v, _, _, _, hpw, ⟨hsP, hwP⟩, hinc => by
    rw [Wd.inc] at hinc
    obtain ⟨m, hm, hinc⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨k', hk', hinc⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨cw, hcw, _⟩ := Option.bind_eq_some_iff.mp hinc
    obtain ⟨s', hsp, _, hsk, _⟩ := allPlain_sp_of_plainable s hsP hk'
    obtain ⟨w', hwp, hwsw⟩ := allPlain_wd_of_plain w hpw hwP hcw
    refine ⟨.mk s' w' p v, ⟨hsp, hwp⟩,
      ⟨⟨by funext j; rw [Wd.den, Wd.den, hwsw.dS, hwsw.den]; simp [hwsw.mkpos],
        rfl, rfl, rfl, rfl,
        fun _ _ => rfl,
        fun q => by rcases q with _ | ⟨_ | _ | _ | _, _ | ⟨_, _⟩⟩ <;> simp [Wd.dS, hwsw.dS],
        fun q j => by rcases q with _ | ⟨_ | _ | _ | _, q⟩ <;> simp [Wd.mkpos, hwsw.mkpos]⟩,
       fun D' k'' => by rw [Wd.inc, Wd.inc, hwsw.dS, hsk]; simp only [hwsw.inc],
       fun k'' => by rw [Wd.fin, Wd.fin, hsk],
       fun Y => by rw [Wd.has, Wd.has, hwsw.has]⟩⟩
  | .ptr _ _ _, _, _, _, hpl, _, _ => absurd hpl id
  | .nst _ _ _ _, _, _, _, hpl, _, _ => absurd hpl id
  | .hi _ _ _, _, _, _, hpl, _, _ => absurd hpl id
end

/-! ## 5. Closure of `AllPlain` under arbitrary `FineW` closed/shut rows -/

/-- **Full recursive `plain_row`**: over any described `TrPlainable` base `B` (not assumed `TrAllPlain`),
any closed or shut `FineW` word `e` with `WdSubPlainable` leaves produces a completely `TrAllPlain`
described tree with the exact same rows. -/
theorem allPlain_row {B : Tr} {D : Desc} {o : Op}
    (hBP : TrPlainable B) (hB : B.desc = some D) (e : Wd)
    (ho : o ≠ .opn ∨ e.shut = true) (hfw : e.FineW) (hsub : WdSubPlainable e) :
    ∃ t : Tr, TrAllPlain t ∧ t.rows = opRows o B.rows (e.den (slot B.rows)) ∧ t.desc.isSome = true := by
  obtain ⟨B', hBp, hBr, hBd⟩ := allPlain_of_plainable B hBP hB
  obtain ⟨e', hesub, hefw, hsh⟩ := subAllPlain_of_fineW e hfw hsub
  have ho' : o ≠ .opn ∨ e'.shut = true := ho.imp id (fun h => hsh.shut.trans h)
  obtain ⟨t, _, _, _, htp, htr, htd⟩ := allPlain_row_from_sub hBp hBd e' ho' hefw hesub
  exact ⟨t, htp, by rw [htr, hBr, hsh.den], htd⟩

/-! ## 6. Concrete nested example (`ptr` inside base and inside last word) -/

/-- A concrete word using `Wd.ptr` over `Sp.eps`. -/
def ptrWord : Wd := .ptr .eps (.one .eps) (.one .eps)

/-- A concrete described tree with `ptr` inside the base `U` AND inside the last word. -/
def nestedPtrTree : Tr :=
  .row .cls (.row .cls sd .eps ptrWord) .eps ptrWord

theorem nestedPtrTree_not_allPlain : ¬ TrAllPlain nestedPtrTree := by
  rintro ⟨_, _, h⟩
  exact h

theorem nestedPtrTree_desc_isSome : nestedPtrTree.desc.isSome = true := by decide +kernel

theorem nestedPtrTree_plainable : TrPlainable nestedPtrTree := by
  have hfw : ptrWord.FineW :=
    ⟨⟨none, rfl, trivial, trivial⟩, ⟨none, rfl, trivial, trivial⟩⟩
  have hsub : WdSubPlainable ptrWord := ⟨trivial, trivial⟩
  have hsd : TrPlainable sd := trivial
  refine ⟨⟨hsd, .inl ⟨.inr rfl, hfw, hsub⟩⟩, .inl ⟨.inr rfl, hfw, hsub⟩⟩

/-- Eliminating `ptr` from BOTH the base and the last word of `nestedPtrTree` while keeping
the exact same `rows` and `desc`. -/
theorem nestedPtrTree_allPlain :
    ∃ t' : Tr, TrAllPlain t' ∧ t'.rows = nestedPtrTree.rows ∧ t'.desc = nestedPtrTree.desc := by
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp nestedPtrTree_desc_isSome
  obtain ⟨t', hp, hr, hd⟩ := allPlain_of_plainable nestedPtrTree nestedPtrTree_plainable hD
  exact ⟨t', hp, hr, hd.trans hD.symm⟩

#print axioms desc_eq_of_rank_eq
#print axioms desc_eq_of_rows_eq
#print axioms allPlain_top
#print axioms allPlain_amount
#print axioms allPlain_row_from_sub
#print axioms allPlain_of_plainable
#print axioms allPlain_row
#print axioms nestedPtrTree_allPlain

end LogicUnity.CrossRepo.GeminiCrossRootAllPlain
