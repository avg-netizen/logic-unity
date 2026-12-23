import LogicUnity.CrossRepo.RoadCrossRootWalkHalt
import LogicUnity.CrossRepo.RoadCrossRootWalkEnd
import LogicUnity.CrossRepo.RoadCrossRootWalkNormal

/-!
# CROSS-ROOT: Computable fuel bounds for walk-with-cuts navigators, `endpointE`, and `qiNormalizeC`

Every `Valid` tape of length `≤ L` has strictly increasing rows whose entries lie below `L + 3`
and step lengths below `L + 4`, giving an explicit primitive-recursive cardinality bound
`validBound L = (L + 1) * (2 ^ (L + 3) * (L + 4)) ^ L`.

Every step of the walk-with-cuts navigators `nav`, `navD`, and `navT` descends strictly in
`Relation.TransGen (StepR rawStep)`, so on any `Root P` all visited tapes are pairwise distinct.
Because no two `.cut` steps occur consecutively and every `.call` step originates from a valid
tape of length at most the target length (`+ 1` for `nav`/`navD`), every navigation trace has
length at most `2 * validBound (L + 1) + 1` (resp. `2 * validBound L + 1`). Together with
`child_exists` (`m ≤ target.length`), this yields explicit computable fuel bounds depending only
on target length:

* `nav_bounded`, `nameFor_bounded`: explicit fuel bound `navFuel U.length` for `nav` / `nameFor`.
* `navD_bounded`, `navDTotal`, `navDTotal_sound`, `navDTotal_decides`: fuel-free total computable
  decider for whether `U` has a name in the cone of `Root P`.
* `navT_bounded`, `endpointE_bounded`, `endpointETotal`, `endpointETotal_sound`,
  `endpointETotal_iff`: fuel-free total computable decider for chain-cone membership
  `∃ n, Reaches (family T n) X` for every supported base `T` (`Jumps T F`).
* `leastRootC_bounded`, `qiNormalizeC_bounded`, `qiNormalizeTotal`, `qiNormalizeTotal_halts`,
  `qiNormalizeTotal_sound`, `qiNormalizeTotal_iff`: fuel-free total computable normalizer at the
  least root for every accepted `CutAddr`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ## 1. Explicit cardinality bound on valid tapes of length `≤ L` -/

/-- Explicit primitive-recursive upper bound on the number of `Valid` tapes of length `≤ L`. -/
def validBound (L : ℕ) : ℕ :=
  (L + 1) * (2 ^ (L + 3) * (L + 4)) ^ L

private theorem increasing_getElem_ge (s : List ℕ) (h : Increasing s) :
    ∀ (j : ℕ) (hj : j < s.length), j ≤ s[j]
  | 0, _ => Nat.zero_le _
  | j + 1, hj => by
    have hj' : j < s.length := Nat.lt_of_succ_lt hj
    have ih := increasing_getElem_ge s h j hj'
    have hlt : s[j] < s[j + 1] :=
      List.pairwise_iff_getElem.mp h j (j + 1) hj' hj (Nat.lt_succ_self j)
    omega

private theorem increasing_mem_le_last {s : List ℕ} (h : Increasing s) (hne : 0 < s.length)
    {x : ℕ} (hx : x ∈ s) : x ≤ fromEnd s 1 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hlast : s.length - 1 < s.length := by omega
  unfold fromEnd
  rw [List.getD_eq_getElem _ _ hlast]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp h j (s.length - 1) hj hlast hlt).le

private theorem rowAt_mem_lt {i : ℕ} {r : Row × ℕ} (hr : RowAt (i + 1) r)
    {x : ℕ} (hx : x ∈ r.1) : x < i + 3 := by
  have hpos : 0 < r.1.length := by have := hr.nontrivial; omega
  have hle := increasing_mem_le_last hr.increasing hpos hx
  rw [hr.next] at hle
  omega

private theorem rowAt_length_le {i : ℕ} {r : Row × ℕ} (hr : RowAt (i + 1) r) :
    r.1.length ≤ i + 3 := by
  have hpos : 0 < r.1.length := by have := hr.nontrivial; omega
  have hlast : r.1.length - 1 < r.1.length := by omega
  have hge := increasing_getElem_ge r.1 hr.increasing (r.1.length - 1) hlast
  have hnext : r.1[r.1.length - 1] = i + 2 := by
    have := hr.next
    unfold fromEnd at this
    rwa [List.getD_eq_getElem _ _ hlast] at this
  omega

private theorem stepAllowed_le {len l : ℕ} (h : StepAllowed len l) : l ≤ len := by
  rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩ | ⟨_, _, h | h⟩ <;> omega

private theorem rowAt_step_lt {i : ℕ} {r : Row × ℕ} (hr : RowAt (i + 1) r) :
    r.2 < i + 4 := by
  have h1 := stepAllowed_le hr.step
  have h2 := rowAt_length_le hr
  omega

private theorem increasing_eq_of_mem_iff : ∀ {s t : List ℕ},
    Increasing s → Increasing t → (∀ x, x ∈ s ↔ x ∈ t) → s = t
  | [], [], _, _, _ => rfl
  | [], b :: t, _, _, h => by
    have := (h b).mpr (List.mem_cons_self ..)
    simp at this
  | a :: s, [], _, _, h => by
    have := (h a).mp (List.mem_cons_self ..)
    simp at this
  | a :: s, b :: t, hs, ht, h => by
    obtain ⟨ha, hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨hb, ht'⟩ := List.pairwise_cons.mp ht
    have hab : a = b := by
      have ha_in : a ∈ b :: t := (h a).mp (List.mem_cons_self ..)
      have hb_in : b ∈ a :: s := (h b).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha_in with rfl | hat
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hbs
        · rfl
        · exact absurd ((hb a hat).trans (ha b hbs)) (lt_irrefl b)
    subst hab
    congr 1
    refine increasing_eq_of_mem_iff hs' ht' fun x => ?_
    constructor
    · intro hxs
      have hxne : x ≠ a := (ha x hxs).ne'
      rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hxs)) with rfl | hxt
      · exact (hxne rfl).elim
      · exact hxt
    · intro hxt
      have hxne : x ≠ a := (hb x hxt).ne'
      rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hxt)) with rfl | hxs
      · exact (hxne rfl).elim
      · exact hxs

private abbrev ValidCode (L : ℕ) :=
  Fin (L + 1) × (Fin L → Finset (Fin (L + 3)) × Fin (L + 4))

private theorem card_validCode (L : ℕ) : Fintype.card (ValidCode L) = validBound L := by
  simp [ValidCode, validBound]

private def encodeRowFinset (L : ℕ) (s : Row) : Finset (Fin (L + 3)) :=
  Finset.univ.filter fun x => x.1 ∈ s

private def encodePat (L : ℕ) (P : { P : Pat // Valid P ∧ P.length ≤ L }) : ValidCode L :=
  (⟨P.1.length, Nat.lt_succ_of_le P.2.2⟩,
   fun k =>
     if hk : k.1 < P.1.length then
       (encodeRowFinset L P.1[k.1].1,
        ⟨P.1[k.1].2, lt_of_lt_of_le (rowAt_step_lt (P.2.1.rows k.1 hk)) (by omega)⟩)
     else
       (∅, ⟨0, Nat.zero_lt_succ _⟩))

private theorem encodePat_injective (L : ℕ) : Function.Injective (encodePat L) := by
  rintro ⟨P, hPv, hPl⟩ ⟨Q, hQv, hQl⟩ heq
  apply Subtype.ext
  have hlen : P.length = Q.length := by
    have := congrArg (fun x => x.1.1) heq
    simpa [encodePat] using this
  refine List.ext_getElem hlen fun i hi hi' => ?_
  have hk : i < L := lt_of_lt_of_le hi hPl
  have hrow := congrArg (fun x => x.2 ⟨i, hk⟩) heq
  simp only [encodePat, dif_pos hi, dif_pos hi', Prod.mk.injEq, Fin.mk.injEq] at hrow
  have h1 : P[i].1 = Q[i].1 := by
    refine increasing_eq_of_mem_iff (hPv.rows i hi).increasing (hQv.rows i hi').increasing fun x => ?_
    constructor
    · intro hx
      have hxlt : x < L + 3 := lt_of_lt_of_le (rowAt_mem_lt (hPv.rows i hi) hx) (by omega)
      have hmem : (⟨x, hxlt⟩ : Fin (L + 3)) ∈ encodeRowFinset L P[i].1 := by
        simp [encodeRowFinset, hx]
      rw [hrow.1] at hmem
      simpa [encodeRowFinset] using hmem
    · intro hx
      have hxlt : x < L + 3 := lt_of_lt_of_le (rowAt_mem_lt (hQv.rows i hi') hx) (by omega)
      have hmem : (⟨x, hxlt⟩ : Fin (L + 3)) ∈ encodeRowFinset L Q[i].1 := by
        simp [encodeRowFinset, hx]
      rw [← hrow.1] at hmem
      simpa [encodeRowFinset] using hmem
  exact Prod.ext h1 hrow.2

/-- Any duplicate-free list of `Valid` tapes of length `≤ L` has at most `validBound L` elements. -/
theorem nodup_valid_length_le {L : ℕ} {ps : List Pat} (hnd : ps.Nodup)
    (hmem : ∀ P ∈ ps, Valid P ∧ P.length ≤ L) : ps.length ≤ validBound L := by
  let f : { P : Pat // P ∈ ps } → ValidCode L := fun x => encodePat L ⟨x.1, hmem x.1 x.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have := encodePat_injective L hab
    exact congrArg (fun x : { P : Pat // Valid P ∧ P.length ≤ L } => x.1) this
  have hnd' : (ps.attach.map f).Nodup :=
    (List.nodup_attach.mpr hnd).map hf
  have hcard : (ps.attach.map f).length ≤ Fintype.card (ValidCode L) := by
    rw [← List.toFinset_card_of_nodup hnd']
    exact Finset.card_le_univ _
  rw [card_validCode, List.length_map, List.length_attach] at hcard
  exact hcard

/-! ## 2. General `lcp`, `find?`, and strict-descent trace bounds -/

private theorem acc_irrefl {α : Type*} {r : α → α → Prop} {x : α} (h : Acc r x) : ¬ r x x := by
  induction h with
  | intro x _ ih => exact fun hxx => ih x hxx hxx

private theorem lcp_take_eq {P U : Pat} (hlt : lcp P U + 1 < P.length) :
    lcp (P.take (lcp P U + 1)) U = lcp P U := by
  have hk_le_P : lcp P U ≤ P.length := lcp_le_left P U
  have hk_le_U : lcp P U ≤ U.length := lcp_le_right P U
  have hle : lcp (P.take (lcp P U + 1)) U ≤ lcp P U := by
    by_contra hgt
    have hge : lcp P U + 1 ≤ lcp (P.take (lcp P U + 1)) U := by omega
    have hle_R : lcp (P.take (lcp P U + 1)) U ≤ (P.take (lcp P U + 1)).length :=
      lcp_le_left _ _
    have hlen_R : (P.take (lcp P U + 1)).length = lcp P U + 1 :=
      List.length_take_of_le (by omega)
    have heq_lcp : lcp (P.take (lcp P U + 1)) U = lcp P U + 1 := by omega
    have htake := lcp_take (P.take (lcp P U + 1)) U
    rw [heq_lcp, List.take_take, Nat.min_self] at htake
    have hlt_U : lcp P U < U.length := by
      have := lcp_le_right (P.take (lcp P U + 1)) U
      omega
    have hpre : P.take (lcp P U + 1) <+: U := by
      rw [htake]
      exact List.take_prefix _ U
    exact lcp_stop P U (by omega) hlt_U hpre
  have hge : lcp P U ≤ lcp (P.take (lcp P U + 1)) U := by
    have haux : ∀ (A B : Pat) (k : ℕ), k ≤ A.length → k ≤ B.length →
        A.take k = B.take k → k ≤ lcp A B := by
      intro A B k
      induction k generalizing A B with
      | zero => intro _ _ _; exact Nat.zero_le _
      | succ k ih =>
        cases A with
        | nil => intro h; simp at h
        | cons a as =>
          cases B with
          | nil => intro _ h; simp at h
          | cons b bs =>
            intro hA hB heq
            simp only [List.take_succ_cons, List.cons.injEq] at heq
            obtain ⟨rfl, ht⟩ := heq
            simp only [lcp, if_true]
            exact Nat.succ_le_succ (ih as bs (by simpa using hA) (by simpa using hB) ht)
    refine haux (P.take (lcp P U + 1)) U (lcp P U) ?_ hk_le_U ?_
    · rw [List.length_take]; omega
    · rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
      exact lcp_take P U
  exact le_antisymm hle hge

private theorem list_find?_range_eq_of_lt {p : ℕ → Bool} {b₁ b₂ m : ℕ}
    (h1 : (List.range b₁).find? p = some m) (hlt : m < b₂) :
    (List.range b₂).find? p = some m := by
  have hmem : m ∈ List.range b₁ := List.mem_of_find?_eq_some h1
  have hpm : p m = true := List.find?_some h1
  have hlt1 : m < b₁ := List.mem_range.mp hmem
  have hmin : ∀ k < m, p k = false := by
    intro k hk
    have hfalse := List.find?_eq_some_iff_append.mp h1
    rcases hfalse with ⟨_, as, bs, heq, hnone⟩
    have hlen_as : as.length = m := by
      have := congrArg (fun l => l.take as.length) heq
      have h1' : (List.range b₁)[as.length]'(by rw [heq]; simp) = m := by
        simp [heq]
      rw [List.getElem_range] at h1'
      exact h1'
    have hk_in_as : k ∈ as := by
      have hka : k < as.length := by omega
      have hget : (List.range b₁)[k]'(by simp; omega) = k := List.getElem_range (by simp; omega)
      simp only [heq, List.getElem_append_left hka] at hget
      rw [← hget]
      exact List.getElem_mem hka
    exact Bool.eq_false_iff.mpr fun hpk => by
      have := hnone k hk_in_as
      simp [hpk] at this
  have hex : ((List.range b₂).find? p).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨m, List.mem_range.mpr hlt, hpm⟩
  obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp hex
  have hm'_eq : m' = m := by
    rcases lt_trichotomy m' m with hlt' | rfl | hgt'
    · exfalso
      have hpm' := List.find?_some hm'
      rw [hmin m' hlt'] at hpm'
      cases hpm'
    · rfl
    · exfalso
      have hfalse := List.find?_eq_some_iff_append.mp hm'
      rcases hfalse with ⟨_, as, bs, heq, hnone⟩
      have hlen_as : as.length = m' := by
        have h1' : (List.range b₂)[as.length]'(by rw [heq]; simp) = m' := by
          simp [heq]
        rw [List.getElem_range] at h1'
        exact h1'
      have hm_in_as : m ∈ as := by
        have hma : m < as.length := by omega
        have hget : (List.range b₂)[m]'(by simp; omega) = m := List.getElem_range (by simp; omega)
        simp only [heq, List.getElem_append_left hma] at hget
        rw [← hget]
        exact List.getElem_mem hma
      have := hnone m hm_in_as
      simp [hpm] at this
  rwa [hm'_eq] at hm'

/-- A walk `cwalk P ms` visits a list of tapes (including start `P`, excluding final state)
and collects the tapes at `.call` steps. -/
private def callTapes : Pat → List Step → List Pat
  | _, [] => []
  | P, .call i :: ss =>
    match cstep P (.call i) with
    | some R => P :: callTapes R ss
    | none => []
  | P, .cut k :: ss =>
    match cstep P (.cut k) with
    | some R => callTapes R ss
    | none => []

private theorem callTapes_mem_reach {P Q : Pat} {ms : List Step}
    (h : Root P) (hw : cwalk P ms = some Q) :
    ∀ R ∈ callTapes P ms, Reaches P R ∧ Root R := by
  induction ms generalizing P with
  | nil => intro R hR; simp [callTapes] at hR
  | cons s ss ih =>
    obtain ⟨R₁, hstep, hw'⟩ := Option.bind_eq_some_iff.mp hw
    have hR₁ : Root R₁ := cstep_root h hstep
    cases s with
    | call i =>
      simp only [callTapes, hstep]
      intro R hR
      rcases List.mem_cons.mp hR with rfl | hR'
      · exact ⟨Relation.ReflTransGen.refl, h⟩
      · obtain ⟨hr, hrt⟩ := ih hR₁ hw' R hR'
        exact ⟨(cstep_reach h hstep).trans hr, hrt⟩
    | cut k =>
      simp only [callTapes, hstep]
      intro R hR
      obtain ⟨hr, hrt⟩ := ih hR₁ hw' R hR
      exact ⟨(cstep_reach h hstep).trans hr, hrt⟩

private theorem callTapes_nodup {P Q : Pat} {ms : List Step}
    (h : Root P) (hw : cwalk P ms = some Q) : (callTapes P ms).Nodup := by
  induction ms generalizing P with
  | nil => simp [callTapes]
  | cons s ss ih =>
    obtain ⟨R₁, hstep, hw'⟩ := Option.bind_eq_some_iff.mp hw
    have hR₁ : Root R₁ := cstep_root h hstep
    cases s with
    | call i =>
      simp only [callTapes, hstep]
      refine List.nodup_cons.mpr ⟨?_, ih hR₁ hw'⟩
      intro hmem
      obtain ⟨hreach, _⟩ := callTapes_mem_reach hR₁ hw' P hmem
      have ht1 : Relation.TransGen (StepR rawStep) R₁ P := cstep_trans h hstep
      have ht2 : Relation.TransGen (StepR rawStep) P P := by
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hreach with rfl | htg
        · exact ht1
        · exact htg.trans ht1
      obtain ⟨a, ra⟩ := h.ranked
      exact acc_irrefl (raw_calls_accessible ra).transGen ht2
    | cut k =>
      simp only [callTapes, hstep]
      exact ih hR₁ hw'

/-- Predicate saying a walk has no two consecutive `.cut` steps. -/
private def NoConsecCut : List Step → Prop
  | [] => True
  | .call _ :: ss => NoConsecCut ss
  | [.cut _] => True
  | .cut _ :: .call _ :: ss => NoConsecCut ss
  | .cut _ :: .cut _ :: _ => False

private theorem length_le_two_mul_callTapes {P Q : Pat} {ms : List Step}
    (hw : cwalk P ms = some Q) (hnc : NoConsecCut ms) :
    ms.length ≤ 2 * (callTapes P ms).length + 1 := by
  match ms with
  | [] => simp [callTapes]
  | [s] =>
    cases s <;> simp [callTapes]
  | .call i :: s :: ss =>
    obtain ⟨R₁, hstep, hw'⟩ := Option.bind_eq_some_iff.mp hw
    have ih := length_le_two_mul_callTapes hw' hnc
    simp only [callTapes, hstep, List.length_cons] at ih ⊢
    omega
  | .cut k :: .cut k' :: _ =>
    exact hnc.elim
  | .cut k :: .call i :: ss =>
    obtain ⟨R₁, hstep1, hw1⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨R₂, hstep2, hw2⟩ := Option.bind_eq_some_iff.mp hw1
    have ih := length_le_two_mul_callTapes hw2 hnc
    simp only [callTapes, hstep1, hstep2, List.length_cons] at ih ⊢
    omega

/-! ## 3. Computable fuel bound for `nav` and `nameFor` -/

/-- Explicit primitive-recursive fuel bound for `nav` / `nameFor` on a target of length `L`. -/
def navFuel (L : ℕ) : ℕ :=
  2 * validBound (L + 1) + L + 2

private theorem pick_le_target_len {P U : Pat} {b m : ℕ}
    (h : Root P) (hp : pick P U b = some m) : m ≤ U.length := by
  obtain ⟨R, hstep, _⟩ := pick_some hp
  cases hcase : Raw.case P with
  | limit =>
    obtain ⟨C', hC', hlen⟩ := child_exists h.valid hcase U.length
    have hnot : ¬ C' <+: U := fun pre => by
      have := pre.length_le
      have := h.valid.base_len
      omega
    obtain ⟨m', hm', hm'_le⟩ := pick_exists hC' hnot
    have heq : pick P U (max b (U.length + 1)) = some m :=
      pick_mono (le_max_left _ _) hp
    have heq' : pick P U (max b (U.length + 1)) = some m' :=
      pick_mono (le_max_right _ _) hm'
    obtain rfl : m = m' := Option.some.inj (heq.symm.trans heq')
    exact hm'_le
  | zero =>
    simp [rawStep, hcase] at hstep
  | del | successor | M =>
    have hm0 : m = 0 := by
      by_contra hne
      simp [rawStep, hcase, hne] at hstep
    omega

private theorem nav_properties {U : Pat} :
    ∀ (f : ℕ) {P : Pat} {ms : List Step}, Root P → nav f P U = some ms →
      (∃ Q, cwalk P ms = some Q) ∧
      NoConsecCut ms ∧
      (∀ R ∈ callTapes P ms, R.length ≤ U.length + 1) ∧
      (∀ m, Step.call m ∈ ms → m ≤ U.length)
  | 0, P, ms, h, hn => by
    rw [nav] at hn
    split_ifs at hn with dn
    obtain rfl := Option.some.inj hn
    exact ⟨⟨P, rfl⟩, trivial, fun _ hm => by simp [callTapes] at hm, fun _ hm => by cases hm⟩
  | f + 1, P, ms, h, hn => by
    rw [nav] at hn
    split_ifs at hn with dn
    · obtain rfl := Option.some.inj hn
      exact ⟨⟨P, rfl⟩, trivial, fun _ hm => by simp [callTapes] at hm, fun _ hm => by cases hm⟩
    · obtain ⟨s, hs, h2⟩ := Option.bind_eq_some_iff.mp hn
      obtain ⟨R, hstep, h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨ms', h4, rfl⟩ := Option.map_eq_some_iff.mp h3
      have hR : Root R := cstep_root h hstep
      obtain ⟨⟨Q, hw'⟩, hnc', hlen', hcall'⟩ := nav_properties f hR h4
      refine ⟨⟨Q, by simp [cwalk, hstep, hw']⟩, ?_, ?_, ?_⟩
      · cases s with
        | call i => exact hnc'
        | cut k =>
          cases ms' with
          | nil => trivial
          | cons s' ss' =>
            cases s' with
            | call i => exact hnc'
            | cut k' =>
              exfalso
              unfold navStep at hs
              split_ifs at hs with hlong
              · obtain rfl := Step.cut.inj (Option.some.inj hs)
                obtain ⟨_, _, htake⟩ := cut_iff.mp hstep
                cases f with
                | zero =>
                  rw [nav] at h4
                  split_ifs at h4
                  simp at h4
                | succ f' =>
                  rw [nav] at h4
                  split_ifs at h4 with dn'
                  · simp at h4
                  · obtain ⟨s₁, hs₁, h2'⟩ := Option.bind_eq_some_iff.mp h4
                    obtain ⟨R₁, _, h3'⟩ := Option.bind_eq_some_iff.mp h2'
                    obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp h3'
                    obtain rfl : s₁ = .cut k' := (List.cons.inj heq).1
                    unfold navStep at hs₁
                    rw [← htake] at hs₁
                    have hlcp := lcp_take_eq hlong
                    have hRlen : (P.take (lcp P U + 1)).length = lcp P U + 1 :=
                      List.length_take_of_le (by omega)
                    have hnotlong : ¬ lcp (P.take (lcp P U + 1)) U + 1 < (P.take (lcp P U + 1)).length := by
                      omega
                    rw [if_neg hnotlong] at hs₁
                    obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp hs₁
                    cases hc
              · obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp hs
                cases hc
      · cases s with
        | call i =>
          simp only [callTapes, hstep]
          intro R' hR'
          rcases List.mem_cons.mp hR' with rfl | hR''
          · unfold navStep at hs
            split_ifs at hs with hlong
            · cases hs
            · have := lcp_le_right R' U
              omega
          · exact hlen' R' hR''
        | cut k =>
          simp only [callTapes, hstep]
          exact hlen'
      · intro m hm
        rcases List.mem_cons.mp hm with heq | hm'
        · subst heq
          unfold navStep at hs
          split_ifs at hs with hlong
          · cases hs
          · obtain ⟨m', hm', heq'⟩ := Option.map_eq_some_iff.mp hs
            obtain rfl := Step.call.inj heq'
            exact pick_le_target_len h hm'
        · exact hcall' m hm'

private theorem nav_rerun {U : Pat} {b : ℕ} :
    ∀ {f : ℕ} {P : Pat} {ms : List Step},
      nav f P U = some ms →
      (∀ m, Step.call m ∈ ms → m < b) →
      nav (ms.length + b) P U = some ms
  | 0, P, ms, hn, _ => by
    rw [nav] at hn
    split_ifs at hn with dn
    obtain rfl := Option.some.inj hn
    cases b <;> simp [nav, dn]
  | f + 1, P, ms, hn, hcall => by
    rw [nav] at hn
    split_ifs at hn with dn
    · obtain rfl := Option.some.inj hn
      cases b <;> simp [nav, dn]
    · obtain ⟨s, hs, h2⟩ := Option.bind_eq_some_iff.mp hn
      obtain ⟨R, hstep, h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨ms', h4, rfl⟩ := Option.map_eq_some_iff.mp h3
      have ih := nav_rerun h4 (fun m hm => hcall m (List.mem_cons_of_mem _ hm))
      have hs' : navStep (ms'.length + b + 1) P U = some s := by
        unfold navStep at hs ⊢
        split_ifs at hs ⊢ with hlong
        · exact hs
        · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hs
          have hmlt : m < ms'.length + b + 1 :=
            lt_of_lt_of_le (hcall m (List.mem_cons_self ..)) (by omega)
          rw [pick] at hm ⊢
          rw [list_find?_range_eq_of_lt hm hmlt]
          rfl
      rw [List.length_cons, Nat.succ_add, nav, if_neg dn, hs', Option.bind_some, hstep,
        Option.bind_some, ih]
      rfl

/-- **Computable fuel bound for `nav`.** Whenever `nav` succeeds from a `Root P` at any fuel,
it already succeeds at `navFuel U.length`. -/
theorem nav_bounded {f : ℕ} {P U : Pat} {ms : List Step} (h : Root P)
    (hn : nav f P U = some ms) : nav (navFuel U.length) P U = some ms := by
  obtain ⟨⟨Q, hw⟩, hnc, hlen, hcall⟩ := nav_properties f h hn
  have hnd : (callTapes P ms).Nodup := callTapes_nodup h hw
  have hmem : ∀ R ∈ callTapes P ms, Valid R ∧ R.length ≤ U.length + 1 := fun R hR =>
    ⟨(callTapes_mem_reach h hw R hR).2.valid, hlen R hR⟩
  have hcard : (callTapes P ms).length ≤ validBound (U.length + 1) :=
    nodup_valid_length_le hnd hmem
  have hms_len : ms.length ≤ 2 * validBound (U.length + 1) + 1 :=
    (length_le_two_mul_callTapes hw hnc).trans (by omega)
  have hr := nav_rerun (b := U.length + 1) hn (fun m hm => Nat.lt_succ_of_le (hcall m hm))
  exact nav_mono (by unfold navFuel; omega) hr

/-- **Computable fuel bound for `nameFor`.** -/
theorem nameFor_bounded {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    {f n : ℕ} {U : Pat} {ms : List Step} (hn : nameFor T f n U = some ms) :
    nameFor T (navFuel U.length) n U = some ms :=
  nav_bounded (rootAt g n).1 hn

/-- **Fuel-free completeness of `nameFor`.** Every tape with a cut-name in root `n` is found at
fuel `navFuel U.length`. -/
theorem nameFor_complete_bounded {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    {i : CutAddr} {U : Pat} (e : nameCut T i = some U) :
    ∃ ms, nameFor T (navFuel U.length) i.1 U = some ms ∧ nameCut T (i.1, ms) = some U := by
  obtain ⟨f, ms, hn⟩ := nameFor_of_cut g e
  have hb := nameFor_bounded g hn
  exact ⟨ms, hb, nameFor_sound hb⟩

/-! ## 4. Computable fuel bound for `navD` and fuel-free cone-name decider -/

/-- Explicit primitive-recursive fuel bound for `navD` on a target of length `L`. -/
def navDFuel (L : ℕ) : ℕ :=
  2 * validBound (L + 1) + 2

private theorem navD_trace {U : Pat} :
    ∀ (f : ℕ) {P : Pat} {r : Option (List Step)}, Root P → navD f P U = some r →
      ∃ ms : List Step,
        (∃ Q, cwalk P ms = some Q) ∧
        NoConsecCut ms ∧
        (∀ k ss, ms = .cut k :: ss → lcp P U + 1 < P.length) ∧
        (∀ R ∈ callTapes P ms, R.length ≤ U.length + 1) ∧
        navD (ms.length + 1) P U = some r
  | 0, P, r, _, hn => by
    by_cases dn : done P U = true
    · rw [navD_done _ dn] at hn
      obtain rfl := Option.some.inj hn
      exact ⟨[], ⟨P, rfl⟩, trivial, fun _ _ h => (by cases h),
        fun _ hm => by simp [callTapes] at hm, navD_done _ dn⟩
    · rw [navD_zero, if_neg dn] at hn
      cases hn
  | f + 1, P, r, h, hn => by
    by_cases dn : done P U = true
    · rw [navD_done _ dn] at hn
      obtain rfl := Option.some.inj hn
      exact ⟨[], ⟨P, rfl⟩, trivial, fun _ _ h => (by cases h),
        fun _ hm => by simp [callTapes] at hm, navD_done _ dn⟩
    · cases e : nextD P U with
      | none =>
        rw [navD_stop _ dn e] at hn
        obtain rfl := Option.some.inj hn
        exact ⟨[], ⟨P, rfl⟩, trivial, fun _ _ h => (by cases h),
          fun _ hm => by simp [callTapes] at hm, navD_stop _ dn e⟩
      | some sr =>
        rw [navD_step _ dn e] at hn
        obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp hn
        obtain ⟨hs, hstep⟩ := nextD_some e
        have hR : Root sr.2 := cstep_root h hstep
        obtain ⟨ms', ⟨Q, hw'⟩, hnc', hcut', hlen', hrun'⟩ := navD_trace f hR h'
        refine ⟨sr.1 :: ms', ⟨Q, by simp [cwalk, hstep, hw']⟩, ?_, ?_, ?_, ?_⟩
        · cases h1 : sr.1 with
          | call i => exact hnc'
          | cut k =>
            cases ms' with
            | nil => trivial
            | cons s' ss' =>
              cases s' with
              | call i => exact hnc'
              | cut k' =>
                exfalso
                rw [h1] at hs hstep
                unfold navStep at hs
                split_ifs at hs with hlong
                · obtain rfl := Step.cut.inj (Option.some.inj hs)
                  obtain ⟨_, _, hsr2⟩ := cut_iff.mp hstep
                  have hnext := hcut' k' ss' rfl
                  rw [← hsr2, lcp_take_eq hlong, List.length_take_of_le (by omega)] at hnext
                  omega
                · obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp hs
                  cases hc
        · intro k ss hcons
          obtain ⟨h1, _⟩ := List.cons.inj hcons
          rw [h1] at hs
          unfold navStep at hs
          split_ifs at hs with hlong
          · exact hlong
          · obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp hs
            cases hc
        · cases h1 : sr.1 with
          | call i =>
            rw [h1] at hstep
            simp only [callTapes, hstep]
            intro R' hR'
            rcases List.mem_cons.mp hR' with rfl | hR''
            · rw [h1] at hs
              unfold navStep at hs
              split_ifs at hs with hlong
              · cases hs
              · have := lcp_le_right R' U
                omega
            · exact hlen' R' hR''
          | cut k =>
            rw [h1] at hstep
            simp only [callTapes, hstep]
            exact hlen'
        · rw [List.length_cons, navD_step _ dn e, hrun']
          rfl

/-- **Computable fuel bound for `navD`.** On every `Root P` and every target `U`, `navD`
always halts within `navDFuel U.length` steps. -/
theorem navD_bounded {P : Pat} (h : Root P) (U : Pat) :
    ∃ r, navD (navDFuel U.length) P U = some r := by
  obtain ⟨f, r, hn⟩ := navD_halts h U
  obtain ⟨ms, ⟨Q, hw⟩, hnc, _, hlen, hrun⟩ := navD_trace f h hn
  have hnd : (callTapes P ms).Nodup := callTapes_nodup h hw
  have hmem : ∀ R ∈ callTapes P ms, Valid R ∧ R.length ≤ U.length + 1 := fun R hR =>
    ⟨(callTapes_mem_reach h hw R hR).2.valid, hlen R hR⟩
  have hcard : (callTapes P ms).length ≤ validBound (U.length + 1) :=
    nodup_valid_length_le hnd hmem
  have hms_len : ms.length ≤ 2 * validBound (U.length + 1) + 1 :=
    (length_le_two_mul_callTapes hw hnc).trans (by omega)
  exact ⟨r, navD_mono (by unfold navDFuel; omega) hrun⟩

/-- **Fuel-free total computable navigator/decider** for whether `U` has a name in the cone of `P`. -/
def navDTotal (P U : Pat) : Option (List Step) :=
  (navD (navDFuel U.length) P U).join

theorem navDTotal_sound {P U : Pat} {ms : List Step} (h : navDTotal P U = some ms) :
    ∃ Q, cwalk P ms = some Q ∧ Raw.case Q = .successor ∧ Q.dropLast = U := by
  unfold navDTotal at h
  cases hn : navD (navDFuel U.length) P U with
  | none => simp [hn] at h
  | some r =>
    rw [hn] at h
    cases r with
    | none => simp at h
    | some ms' =>
      obtain rfl : ms' = ms := by simpa using h
      exact navD_sound _ hn

/-- **Fuel-free decidability of cone-name existence.** -/
theorem navDTotal_decides {P : Pat} (h : Root P) (U : Pat) :
    navDTotal P U = none ↔ ¬ ∃ Q, Reaches P Q ∧ Raw.case Q = .successor ∧ Q.dropLast = U := by
  obtain ⟨r, hr⟩ := navD_bounded h U
  unfold navDTotal
  rw [hr]
  cases r with
  | none =>
    simp only [Option.join_some, true_iff]
    exact (navD_decides h U).mp ⟨navDFuel U.length, hr⟩
  | some ms =>
    simp only [Option.join_some, reduceCtorEq, false_iff, not_not]
    obtain ⟨Q, hw, hc, hd⟩ := navD_sound _ hr
    exact ⟨Q, cwalk_reach h hw, hc, hd⟩

theorem navDTotal_names {P Q : Pat} (h : Root P) (c : Raw.case Q = .successor) (w : Reaches P Q) :
    ∃ ms, navDTotal P Q.dropLast = some ms := by
  cases heq : navDTotal P Q.dropLast with
  | some ms => exact ⟨ms, rfl⟩
  | none => exact ((navDTotal_decides h Q.dropLast).mp heq ⟨Q, w, c, rfl⟩).elim

/-! ## 5. Computable fuel bound for `navT` and fuel-free `endpointE` decider -/

/-- Explicit primitive-recursive fuel bound for `navT` / `endpointE` on a target of length `L`. -/
def navTFuel (L : ℕ) : ℕ :=
  2 * validBound L + L + 2

private theorem pickT_le_target_len {P X : Pat} {b m : ℕ}
    (h : Root P) (hp : pickT P X b = some m) : m ≤ X.length := by
  obtain ⟨R, hstep, _⟩ := pickT_some hp
  cases hcase : Raw.case P with
  | limit =>
    obtain ⟨C', hC', hlen⟩ := child_exists h.valid hcase X.length
    have hnot : C' <+: X → C' = X := fun pre => by
      have := pre.length_le
      have := h.valid.base_len
      omega
    obtain ⟨m', hm', hm'_le⟩ := pickT_exists hC' hnot
    have heq : pickT P X (max b (X.length + 1)) = some m :=
      pickT_mono (le_max_left _ _) hp
    have heq' : pickT P X (max b (X.length + 1)) = some m' :=
      pickT_mono (le_max_right _ _) hm'
    obtain rfl : m = m' := Option.some.inj (heq.symm.trans heq')
    exact hm'_le
  | zero =>
    simp [rawStep, hcase] at hstep
  | del | successor | M =>
    have hm0 : m = 0 := by
      by_contra hne
      simp [rawStep, hcase, hne] at hstep
    omega

private theorem navT_properties {X : Pat} :
    ∀ (f : ℕ) {P : Pat} {ms : List Step}, Root P → navT f P X = some ms →
      (∃ Q, cwalk P ms = some Q) ∧
      NoConsecCut ms ∧
      (∀ k ss, ms = .cut k :: ss → lcp P X = X.length ∨ lcp P X + 1 < P.length) ∧
      (∀ R ∈ callTapes P ms, R.length ≤ X.length) ∧
      (∀ m, Step.call m ∈ ms → m ≤ X.length)
  | 0, P, ms, _, hn => by
    rw [navT] at hn
    split_ifs at hn with dn
    obtain rfl := Option.some.inj hn
    exact ⟨⟨P, rfl⟩, trivial, fun _ _ h => (by cases h),
      fun _ hm => by simp [callTapes] at hm, fun _ hm => by cases hm⟩
  | f + 1, P, ms, h, hn => by
    rw [navT] at hn
    split_ifs at hn with dn
    · obtain rfl := Option.some.inj hn
      exact ⟨⟨P, rfl⟩, trivial, fun _ _ h => (by cases h),
        fun _ hm => by simp [callTapes] at hm, fun _ hm => by cases hm⟩
    · obtain ⟨s, hs, h2⟩ := Option.bind_eq_some_iff.mp hn
      obtain ⟨R, hstep, h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨ms', h4, rfl⟩ := Option.map_eq_some_iff.mp h3
      have hR : Root R := cstep_root h hstep
      obtain ⟨⟨Q, hw'⟩, hnc', hcut', hlen', hcall'⟩ := navT_properties f hR h4
      refine ⟨⟨Q, by simp [cwalk, hstep, hw']⟩, ?_, ?_, ?_, ?_⟩
      · cases s with
        | call i => exact hnc'
        | cut k =>
          cases ms' with
          | nil => trivial
          | cons s' ss' =>
            cases s' with
            | call i => exact hnc'
            | cut k' =>
              exfalso
              unfold navTStep at hs
              split_ifs at hs with hfull hlong
              · obtain rfl := Step.cut.inj (Option.some.inj hs)
                obtain ⟨_, _, htake⟩ := cut_iff.mp hstep
                have hRX : R = X := by
                  rw [← htake]
                  have := lcp_take P X
                  rwa [hfull, List.take_length] at this
                subst hRX
                cases f <;> simp [navT] at h4
              · obtain rfl := Step.cut.inj (Option.some.inj hs)
                obtain ⟨_, _, htake⟩ := cut_iff.mp hstep
                have hnext := hcut' k' ss' rfl
                rw [← htake, lcp_take_eq hlong, List.length_take_of_le (by omega)] at hnext
                rcases hnext with h1 | h2
                · exact hfull h1
                · omega
              · obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp hs
                cases hc
      · intro k ss hcons
        obtain ⟨rfl, _⟩ := List.cons.inj hcons
        unfold navTStep at hs
        split_ifs at hs with hfull hlong
        · exact Or.inl hfull
        · exact Or.inr hlong
        · obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp hs
          cases hc
      · cases s with
        | call i =>
          simp only [callTapes, hstep]
          intro R' hR'
          rcases List.mem_cons.mp hR' with rfl | hR''
          · unfold navTStep at hs
            split_ifs at hs with hfull hlong
            · cases hs
            · cases hs
            · have := lcp_le_right R' X
              omega
          · exact hlen' R' hR''
        | cut k =>
          simp only [callTapes, hstep]
          exact hlen'
      · intro m hm
        rcases List.mem_cons.mp hm with heq | hm'
        · subst heq
          unfold navTStep at hs
          split_ifs at hs with hfull hlong
          · cases hs
          · cases hs
          · obtain ⟨m', hm', heq'⟩ := Option.map_eq_some_iff.mp hs
            obtain rfl := Step.call.inj heq'
            exact pickT_le_target_len h hm'
        · exact hcall' m hm'

private theorem navT_rerun {X : Pat} {b : ℕ} :
    ∀ {f : ℕ} {P : Pat} {ms : List Step},
      navT f P X = some ms →
      (∀ m, Step.call m ∈ ms → m < b) →
      navT (ms.length + b) P X = some ms
  | 0, P, ms, hn, _ => by
    rw [navT] at hn
    split_ifs at hn with dn
    obtain rfl := Option.some.inj hn
    cases b <;> simp [navT, dn]
  | f + 1, P, ms, hn, hcall => by
    rw [navT] at hn
    split_ifs at hn with dn
    · obtain rfl := Option.some.inj hn
      cases b <;> simp [navT, dn]
    · obtain ⟨s, hs, h2⟩ := Option.bind_eq_some_iff.mp hn
      obtain ⟨R, hstep, h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨ms', h4, rfl⟩ := Option.map_eq_some_iff.mp h3
      have ih := navT_rerun h4 (fun m hm => hcall m (List.mem_cons_of_mem _ hm))
      have hs' : navTStep (ms'.length + b + 1) P X = some s := by
        unfold navTStep at hs ⊢
        split_ifs at hs ⊢ with hfull hlong
        · exact hs
        · exact hs
        · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hs
          have hmlt : m < ms'.length + b + 1 :=
            lt_of_lt_of_le (hcall m (List.mem_cons_self ..)) (by omega)
          rw [pickT] at hm ⊢
          rw [list_find?_range_eq_of_lt hm hmlt]
          rfl
      rw [List.length_cons, Nat.succ_add, navT, if_neg dn, hs', Option.bind_some, hstep,
        Option.bind_some, ih]
      rfl

/-- **Computable fuel bound for `navT`.** Whenever `navT` succeeds from a `Root P` at any fuel,
it already succeeds at `navTFuel X.length`. -/
theorem navT_bounded {f : ℕ} {P X : Pat} {ms : List Step} (h : Root P)
    (hn : navT f P X = some ms) : navT (navTFuel X.length) P X = some ms := by
  obtain ⟨⟨Q, hw⟩, hnc, _, hlen, hcall⟩ := navT_properties f h hn
  have hnd : (callTapes P ms).Nodup := callTapes_nodup h hw
  have hmem : ∀ R ∈ callTapes P ms, Valid R ∧ R.length ≤ X.length := fun R hR =>
    ⟨(callTapes_mem_reach h hw R hR).2.valid, hlen R hR⟩
  have hcard : (callTapes P ms).length ≤ validBound X.length :=
    nodup_valid_length_le hnd hmem
  have hms_len : ms.length ≤ 2 * validBound X.length + 1 :=
    (length_le_two_mul_callTapes hw hnc).trans (by omega)
  have hr := navT_rerun (b := X.length + 1) hn (fun m hm => Nat.lt_succ_of_le (hcall m hm))
  exact navT_mono (by unfold navTFuel; omega) hr

/-- **Computable fuel bound for `endpointE`.** -/
theorem endpointE_bounded {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    {f : ℕ} {X : Pat} {i : CutAddr} (he : endpointE T f X = some i) :
    endpointE T (navTFuel X.length) X = some i := by
  obtain ⟨ms, hm, rfl⟩ := Option.map_eq_some_iff.mp he
  rw [endpointE, navT_bounded (rootAt g (rootFor T X)).1 hm]
  rfl

/-- **Fuel-free total computable chain-cone navigator/decider.** -/
def endpointETotal (T : ℕ → Pat) (X : Pat) : Option CutAddr :=
  endpointE T (navTFuel X.length) X

theorem endpointETotal_sound {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    {X : Pat} {i : CutAddr} (h : endpointETotal T X = some i) :
    cwalk (family T i.1) i.2 = some X ∧ Root X ∧ ∃ x, HasRankRaw X x ∧ denotesE T i x :=
  endpointE_sound g h

/-- **Fuel-free decidability of chain-cone membership.** For every supported base `T`,
`endpointETotal T X` returns `some i` if and only if `X` lies in the cone of some chain root. -/
theorem endpointETotal_iff {T : ℕ → Pat} {F : O → O} (g : Jumps T F) (X : Pat) :
    (endpointETotal T X).isSome = true ↔ ∃ n, Reaches (family T n) X := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
    exact (endpointE_iff g).mp ⟨navTFuel X.length, i, hi⟩
  · intro h
    obtain ⟨f, i, hi⟩ := (endpointE_iff g).mpr h
    rw [endpointETotal, endpointE_bounded g hi]
    rfl

/-! ## 6. Computable fuel bound for `leastRootC` and fuel-free `qiNormalizeC` -/

private theorem validBound_mono {a b : ℕ} (h : a ≤ b) : validBound a ≤ validBound b := by
  unfold validBound
  have h1 : a + 1 ≤ b + 1 := by omega
  have h2 : 2 ^ (a + 3) ≤ 2 ^ (b + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : a + 4 ≤ b + 4 := by omega
  have h4 : 2 ^ (a + 3) * (a + 4) ≤ 2 ^ (b + 3) * (b + 4) := Nat.mul_le_mul h2 h3
  have h5 : (2 ^ (a + 3) * (a + 4)) ^ a ≤ (2 ^ (b + 3) * (b + 4)) ^ a :=
    Nat.pow_le_pow_left h4 a
  have h6 : (2 ^ (b + 3) * (b + 4)) ^ a ≤ (2 ^ (b + 3) * (b + 4)) ^ b :=
    Nat.pow_le_pow_right (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)) h
  exact Nat.mul_le_mul h1 (h5.trans h6)

private theorem navFuel_mono {a b : ℕ} (h : a ≤ b) : navFuel a ≤ navFuel b := by
  unfold navFuel
  have := validBound_mono (a := a + 1) (b := b + 1) (by omega)
  omega

/-- Explicit primitive-recursive fuel bound for `leastRootC T _ i`. -/
def leastRootFuel (T : ℕ → Pat) (i : CutAddr) : ℕ :=
  navFuel (family T i.1).length

/-- Explicit primitive-recursive fuel bound for `qiNormalizeC T _ i`. -/
def normFuel (T : ℕ → Pat) (i : CutAddr) : ℕ :=
  navFuel (max (family T i.1).length ((nameCut T i).getD []).length)

theorem leastRootC_bounded {T : ℕ → Pat} {F : O → O} (g : Jumps T F) (i : CutAddr) :
    ∃ r, leastRootC T (leastRootFuel T i) i = some r := by
  refine leastFrom_halts (fun m hm => ?_) i.1 0 (Nat.zero_add _)
  obtain ⟨f, bs, hb, _⟩ := boundary_cut g hm
  have hlen : (family T m).length ≤ (family T i.1).length :=
    (ordered (T := T) (Nat.le_of_lt hm)).length_le
  exact ⟨bs, nameFor_mono (navFuel_mono hlen) (nameFor_bounded g hb)⟩

/-- **Fuel-free total computable normalizer at the least root.** -/
def qiNormalizeTotal (T : ℕ → Pat) (i : CutAddr) : Option CutAddr :=
  qiNormalizeC T (normFuel T i) i

theorem qiNormalizeC_bounded {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    {i : CutAddr} {a : O} (p : denotesC T i a) :
    ∃ k, qiNormalizeTotal T i = some k := by
  obtain ⟨r, hr⟩ := leastRootC_bounded g i
  have hle_fuel : leastRootFuel T i ≤ normFuel T i :=
    navFuel_mono (le_max_left _ _)
  -- Re-run `leastRootC` at `normFuel T i`
  have hlr : leastRootC T (normFuel T i) i = some r := by
    obtain ⟨f, h⟩ := leastRootC_halts g i
    obtain ⟨r', hr'⟩ := h (max f (normFuel T i)) (le_max_left _ _)
    -- Note: `leastRootC` is monotone once every `nameFor` succeeds
    have hr_norm : ∃ r₂, leastRootC T (normFuel T i) i = some r₂ := by
      refine leastFrom_halts (fun m hm => ?_) i.1 0 (Nat.zero_add _)
      obtain ⟨f₀, bs, hb, _⟩ := boundary_cut g hm
      have hlen : (family T m).length ≤ (family T i.1).length :=
        (ordered (T := T) (Nat.le_of_lt hm)).length_le
      exact ⟨bs, nameFor_mono ((navFuel_mono hlen).trans hle_fuel) (nameFor_bounded g hb)⟩
    obtain ⟨r₂, hr₂⟩ := hr_norm
    obtain ⟨_, lt1, least1⟩ := leastRootC_sound g p hr
    obtain ⟨_, lt2, least2⟩ := leastRootC_sound g p hr₂
    have : r₂ = r := le_antisymm (least2 _ lt1) (least1 _ lt2)
    rwa [this] at hr₂
  obtain ⟨le, lt, _⟩ := leastRootC_sound g p hlr
  obtain ⟨f₂, k, hk⟩ := lowerC_halts g le p lt
  obtain ⟨U, hU, hz⟩ := Option.bind_eq_some_iff.mp hk
  obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.mp hz
  have hU_len : U.length ≤ max (family T i.1).length ((nameCut T i).getD []).length := by
    rw [hU]
    exact le_max_right _ _
  have hms_b : nameFor T (normFuel T i) r U = some ms :=
    nameFor_mono (navFuel_mono hU_len) (nameFor_bounded g hms)
  refine ⟨(r, ms), ?_⟩
  rw [qiNormalizeTotal, qiNormalizeC, hlr, Option.bind_some, lowerC, hU, Option.bind_some, hms_b]
  rfl

theorem qiNormalizeTotal_sound {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    {i k : CutAddr} {a : O} (p : denotesC T i a) (h : qiNormalizeTotal T i = some k) :
    denotesC T k a ∧ ∀ n, (∃ c, denotes T (n, c) a) ↔ k.1 ≤ n :=
  qiNormalizeC_sound g p h

theorem qiNormalizeTotal_unique {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    {i j k k' : CutAddr} {a : O} (p : denotesC T i a) (q : denotesC T j a)
    (h : qiNormalizeTotal T i = some k) (h' : qiNormalizeTotal T j = some k') : k = k' :=
  qiNormalizeC_unique g p q h h'

theorem qiNormalizeTotal_iff {T : ℕ → Pat} {F : O → O} (g : Jumps T F)
    {i j : CutAddr} {a b : O} (p : denotesC T i a) (q : denotesC T j b) :
    qiNormalizeTotal T i = qiNormalizeTotal T j ↔ a = b := by
  obtain ⟨k, hk⟩ := qiNormalizeC_bounded g p
  obtain ⟨k', hk'⟩ := qiNormalizeC_bounded g q
  rw [hk, hk', Option.some.injEq]
  exact qiNormalizeC_iff g p q hk hk'

end LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds

#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.nodup_valid_length_le
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.nav_bounded
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.nameFor_bounded
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.nameFor_complete_bounded
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.navD_bounded
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.navDTotal_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.navDTotal_decides
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.navDTotal_names
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.navT_bounded
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.endpointE_bounded
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.endpointETotal_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.endpointETotal_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.leastRootC_bounded
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.qiNormalizeC_bounded
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.qiNormalizeTotal_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.qiNormalizeTotal_unique
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds.qiNormalizeTotal_iff

