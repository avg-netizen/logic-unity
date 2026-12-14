import LogicUnity.CrossRepo.ReflectionCertificatesClean

/-! Target 3 of A-R988, the converse: does a ranked clean pattern have a certificate?

Not answered here.  What is proved (standard axioms):

* **Without a well-order the converse is empty.**  On any dense linear order without
  end points, the strictly increasing lists form a system (`denseSys`), and every valid
  pattern is certified over `ℚ` by its own names (`dense_cert`).  So the whole content of
  `clean_ranked_of_cert` is the well-order; a construction of certificates from ranks has
  to put the rank into the order type of the points.
* **Room at the head.**  The first point of a fact has points of the order arbitrarily
  close below it (`fact_head_room`).
* **Reflection reaches below the root.**  In the two-leaf tree pattern `twoLeaf` (Qi's
  rank `ω ^ 2`, `twoLeaf_ranked`), any certificate in any system forces a fact
  `[u, w, θ 3]` with `u < w < θ 3` (`twoLeaf_forced`).  Consequences:
  - `twoLeaf_no_floor`: no system whose facts all lie at or above the point of the name
    `3` certifies it.  This rules out every construction in which the points of the base
    names are shared by all patterns and the facts are the facts of those certificates
    (in particular, points read off ranks of prefixes);
  - `twoLeaf_no_translation`: the translation triples of A-R988 §6,
    `[ω ^ α, ω ^ α + ω ^ γ, ω ^ α + ω ^ γ * 2]`, cannot certify a root with two leaf
    children, whatever system contains them.  A-R988 §6 claims they certify every tree of
    depth one; that holds only for one child.
-/

namespace LogicUnity.CrossRepo.ReflectionCertificates.Converse

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawMacroLeaves
open LogicUnity.CrossRepo.ReflectionCertificates.CleanRows

/-! ### Dense orders: every valid pattern has a certificate -/

section Dense

variable {Ω : Type*} [LinearOrder Ω] [DenselyOrdered Ω] [NoMinOrder Ω] [NoMaxOrder Ω]

theorem exists_between_finsets [Nonempty Ω] (L U : Finset Ω) (h : ∀ a ∈ L, ∀ b ∈ U, a < b) :
    ∃ v, (∀ a ∈ L, a < v) ∧ ∀ b ∈ U, v < b := by
  rcases L.eq_empty_or_nonempty with rfl | hL <;> rcases U.eq_empty_or_nonempty with rfl | hU
  · obtain ⟨v⟩ := ‹Nonempty Ω›
    exact ⟨v, by simp, by simp⟩
  · obtain ⟨v, hv⟩ := exists_lt (U.min' hU)
    exact ⟨v, by simp, fun b hb => hv.trans_le (U.min'_le b hb)⟩
  · obtain ⟨v, hv⟩ := exists_gt (L.max' hL)
    exact ⟨v, fun a ha => (L.le_max' a ha).trans_lt hv, by simp⟩
  · have lt : L.max' hL < U.min' hU := h _ (L.max'_mem hL) _ (U.min'_mem hU)
    obtain ⟨v, h1, h2⟩ := exists_between lt
    exact ⟨v, fun a ha => (L.le_max' a ha).trans_lt h1, fun b hb => h2.trans_le (U.min'_le b hb)⟩

/-- A strictly monotone map on a finite set extends to any larger finite set. -/
theorem extend_strictMonoOn (G : Finset Ω) (g : Ω → Ω) (hg : StrictMonoOn g (G : Set Ω))
    (F : Finset Ω) : ∃ h : Ω → Ω, StrictMonoOn h ((G ∪ F : Finset Ω) : Set Ω) ∧
      ∀ y ∈ G, h y = g y := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨g, by simpa using hg, fun _ _ => rfl⟩
  | @insert y F _ ih =>
    obtain ⟨h, hm, hG⟩ := ih
    by_cases mem : y ∈ G ∪ F
    · refine ⟨h, ?_, hG⟩
      have e : G ∪ insert y F = G ∪ F := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (a | rfl | b)
          · exact .inl a
          · exact Finset.mem_union.mp mem
          · exact .inr b
        · rintro (a | b)
          · exact .inl a
          · exact .inr (.inr b)
      rwa [e]
    · haveI : Nonempty Ω := ⟨y⟩
      obtain ⟨v, lo, up⟩ := exists_between_finsets
        (((G ∪ F).filter (· < y)).image h) (((G ∪ F).filter (y < ·)).image h) (by
          intro a ha b hb
          obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hb
          rw [Finset.mem_filter] at hz₁ hz₂
          exact hm hz₁.1 hz₂.1 (hz₁.2.trans hz₂.2))
      refine ⟨Function.update h y v, ?_, ?_⟩
      · have e : ((G ∪ insert y F : Finset Ω) : Set Ω) = insert y ((G ∪ F : Finset Ω) : Set Ω) := by
          ext z; simp only [Finset.coe_union, Finset.coe_insert, Set.mem_union, Set.mem_insert_iff,
            Finset.mem_coe]
          tauto
        rw [e]
        intro a ha b hb ab
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (lt_irrefl _ ab).elim
        · have bne : b ≠ a := fun e => mem (e ▸ hb)
          rw [Function.update_self, Function.update_of_ne bne]
          exact up _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ab⟩, rfl⟩)
        · have ane : a ≠ b := fun e => mem (e ▸ ha)
          rw [Function.update_self, Function.update_of_ne ane]
          exact lo _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, ab⟩, rfl⟩)
        · have ane : a ≠ y := fun e => mem (e ▸ ha)
          have bne : b ≠ y := fun e => mem (e ▸ hb)
          rw [Function.update_of_ne ane, Function.update_of_ne bne]
          exact hm ha hb ab
      · intro z hz
        have zne : z ≠ y := fun e => mem (e ▸ Finset.mem_union_left _ hz)
        rw [Function.update_of_ne zne]
        exact hG z hz

/-- On a dense order without end points the strictly increasing lists are a system. -/
noncomputable def denseSys (Ω : Type*) [LinearOrder Ω] [DenselyOrdered Ω] [NoMinOrder Ω]
    [NoMaxOrder Ω] : CleanRows.Sys Ω where
  Act ys _ := ys.Pairwise (· < ·)
  reflect := by
    classical
    intro xs top l fact F below
    have inc : xs.Pairwise (· < ·) := (List.pairwise_append.mp fact).1
    have nd : xs.Nodup := inc.imp ne_of_lt
    let low : Ω → Prop := fun y => ∀ z ∈ xs, y < z
    let G : Finset Ω := F.filter low ∪ (xs.drop l).toFinset
    let g : Ω → Ω := fun y => if low y then y else xs.getD (xs.idxOf y - l) y
    -- the points of `xs.drop l` and their values
    have dropPt : ∀ b ∈ xs.drop l, ∃ k, ∃ hk : k < xs.length, l ≤ k ∧ xs[k] = b := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rw [List.length_drop] at hj
      exact ⟨l + j, by omega, by omega, by rw [List.getElem_drop]⟩
    have notLow : ∀ k (hk : k < xs.length), ¬ low xs[k] :=
      fun k hk h => lt_irrefl _ (h _ (List.getElem_mem hk))
    have gval : ∀ k (hk : k < xs.length), l ≤ k →
        g xs[k] = xs[k - l]'(by omega) := by
      intro k hk lk
      simp only [g, if_neg (notLow k hk), nd.idxOf_getElem k hk]
      rw [List.getD_eq_getElem _ _ (by omega)]
    have mono : StrictMonoOn g (G : Set Ω) := by
      intro a ha b hb ab
      simp only [G, Finset.coe_union, Set.mem_union, Finset.coe_filter, Set.mem_setOf_eq,
        List.coe_toFinset] at ha hb
      rcases ha with ⟨_, la⟩ | ha <;> rcases hb with ⟨_, lb⟩ | hb
      · simp only [g, if_pos la, if_pos lb]; exact ab
      · obtain ⟨k, hk, lk, rfl⟩ := dropPt b hb
        rw [gval k hk lk]
        simp only [g, if_pos la]
        exact la _ (List.getElem_mem _)
      · obtain ⟨k, hk, lk, rfl⟩ := dropPt a ha
        exact (lt_irrefl _ ((lb _ (List.getElem_mem hk)).trans ab)).elim
      · obtain ⟨k, hk, lk, rfl⟩ := dropPt a ha
        obtain ⟨k', hk', lk', rfl⟩ := dropPt b hb
        rw [gval k hk lk, gval k' hk' lk']
        have kk : k < k' := by
          by_contra! no
          rcases eq_or_lt_of_le no with e | lt
          · subst e; exact lt_irrefl _ ab
          · exact lt_asymm ab (List.pairwise_iff_getElem.mp inc _ _ hk' hk lt)
        exact List.pairwise_iff_getElem.mp inc _ _ _ _ (by omega)
    obtain ⟨h, hm, hG⟩ := extend_strictMonoOn G g mono F
    have inGF : ∀ y ∈ F, y ∈ (G ∪ F : Finset Ω) := fun y hy => Finset.mem_union_right _ hy
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · intro y hy z hz yz
      exact hm (Finset.mem_coe.mpr (inGF y hy)) (Finset.mem_coe.mpr (inGF z hz)) yz
    · intro y hy ly
      have yG : y ∈ G := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, ly⟩)
      rw [hG y yG]
      exact if_pos ly
    · intro i a b ha hb _
      have il : i + l < xs.length := by
        by_contra! no
        rw [List.getElem?_eq_none no] at hb
        contradiction
      rw [List.getElem?_eq_getElem (by omega)] at ha
      rw [List.getElem?_eq_getElem il] at hb
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      have bG : xs[i + l] ∈ G := by
        apply Finset.mem_union_right
        rw [List.mem_toFinset]
        have : (xs.drop l)[i]'(by rw [List.length_drop]; omega) = xs[i + l] := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← this]
        exact List.getElem_mem _
      rw [hG _ bG, gval _ il (by omega)]
      congr 1
      omega
    · intro ys _ act sub
      rw [List.pairwise_map]
      refine act.imp_of_mem ?_
      intro a b ha hb ab
      exact hm (Finset.mem_coe.mpr (inGF a (sub a ha))) (Finset.mem_coe.mpr (inGF b (sub b hb))) ab

end Dense

/-- **Every valid pattern has a certificate over `ℚ`**, at the points of its own names.
So reflection alone carries no information: the content of `clean_ranked_of_cert` is
entirely the well-order hypothesis. -/
theorem dense_cert {P : Pat} (v : Valid P) : CleanRows.Cert (denseSys ℚ) P (fun n => (n : ℚ)) := by
  refine ⟨fun i j ij _ => by exact_mod_cast ij, ?_⟩
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have inc : P[k].1.Pairwise (· < ·) := (v.rows k hk).increasing
  constructor
  · intro _
    show (P[k].1.map (fun n : ℕ => (n : ℚ))).Pairwise (· < ·)
    rw [List.pairwise_map]
    exact inc.imp (fun h => by exact_mod_cast h)
  · intro p i j e
    rw [e] at inc
    have sub : ([p, i, j] : List ℕ).Pairwise (· < ·) :=
      inc.sublist (List.sublist_append_right [0, 1, 2] [p, i, j])
    show ([p, i, j].map (fun n : ℕ => (n : ℚ))).Pairwise (· < ·)
    rw [List.pairwise_map]
    exact sub.imp (fun h => by exact_mod_cast h)

/-! ### Necessary conditions in any system -/

section Necessary

variable {Ω : Type*} [LinearOrder Ω]

/-- **Room at the head.**  If `a = xs[0]` is the first point of a fact whose shift sends
`b = xs[l]` to `a`, then between any lower point `y` (below every point of `xs`) and `a`
there is another point.  Over a well-order, the first point of a fact is a limit. -/
theorem fact_head_room (S : CleanRows.Sys Ω) {xs : List Ω} {top : Ω} {l : ℕ}
    (A : S.Act (xs ++ [top]) l) {a b : Ω} (ha : xs[0]? = some a) (hb : xs[l]? = some b)
    (ab : a < b) (btop : b < top) {y : Ω} (low : ∀ z ∈ xs, y < z) :
    ∃ z, y < z ∧ z < a := by
  classical
  have ya : y < a := low a (List.mem_of_getElem? ha)
  obtain ⟨h, hmono, hfix, hstep, _⟩ := S.reflect xs top l A {y, a, b} (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ya.trans (ab.trans btop)
    · exact ab.trans btop
    · exact btop)
  have hy : h y = y := hfix y (by simp) low
  have hb' : h b = a := hstep 0 a b ha (by simpa using hb) (by simp)
  refine ⟨h a, ?_, ?_⟩
  · have := hmono y (by simp) a (by simp) ya
    rwa [hy] at this
  · have := hmono a (by simp) b (by simp) ab
    rwa [hb'] at this

end Necessary

/-! ### The two-leaf tree -/

/-- A root with two leaf children: `pat` of that tree, Qi's rank `ω ^ 2`. -/
def twoLeaf : Pat := base ++ [([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 3, 5, 6], 3)]

/-- The tree: one root whose children are two leaves. -/
def twoLeafForest : F := .snoc .nil (.snoc (.snoc .nil .nil) .nil)

theorem twoLeaf_eq : pat twoLeafForest = twoLeaf := by decide

open Ordinal in
theorem twoLeaf_rank : HasRankRaw twoLeaf (ω ^ (2 : Ordinal.{0})) := by
  have h := raw_theorem_O twoLeafForest
  rw [twoLeaf_eq] at h
  have e : twoLeafForest.o = ω ^ (2 : Ordinal.{0}) := by
    simp only [twoLeafForest, F.o, zero_add, Ordinal.opow_zero]
    norm_num
  rwa [e] at h

open Ordinal in
theorem twoLeaf_ranked : Ranked twoLeaf := ⟨_, twoLeaf_rank⟩

theorem twoLeaf_valid : Valid twoLeaf := valid_iff_syntax.mpr (by decide)

theorem twoLeaf_clean : LogicUnity.Lanes.AstraA8.Clean twoLeaf := by
  intro r hr big
  simp only [twoLeaf, base, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · simp [fromEnd] at big
  · simp [fromEnd] at big
  · exact .inl ⟨3, 4, rfl⟩
  · exact .inr (.inl ⟨3, 4, 5, le_rfl, rfl⟩)
  · exact .inr (.inl ⟨3, 5, 6, le_rfl, rfl⟩)

variable {Ω : Type*} [LinearOrder Ω]

/-- **Reflection reaches below the root.**  Any certificate of the two-leaf tree, in any
system over any linear order, forces a fact `[u, w, θ 3]` with `u < w < θ 3`: the second
leaf reflects the first one onto the root. -/
theorem twoLeaf_forced (S : CleanRows.Sys Ω) {θ : ℕ → Ω} (c : CleanRows.Cert S twoLeaf θ) :
    ∃ u w, u < w ∧ w < θ 3 ∧ S.Act [u, w, θ 3] 1 := by
  classical
  have A1 : S.Act [θ 3, θ 4, θ 5] 1 :=
    (c.rows ([0, 1, 2, 3, 4, 5], 3) (by simp [twoLeaf, base])).2 3 4 5 rfl
  have A2 : S.Act ([θ 3, θ 5] ++ [θ 6]) 1 :=
    (c.rows ([0, 1, 2, 3, 5, 6], 3) (by simp [twoLeaf, base])).2 3 5 6 rfl
  have m : ∀ i j, i < j → j ≤ 6 → θ i < θ j := fun i j ij hj => c.mono i j ij (by simpa [twoLeaf, base] using hj)
  obtain ⟨h, hmono, _, hstep, hfact⟩ := S.reflect [θ 3, θ 5] (θ 6) 1 A2 {θ 3, θ 4, θ 5} (by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> exact m _ _ (by omega) le_rfl)
  have h5 : h (θ 5) = θ 3 := hstep 0 (θ 3) (θ 5) rfl rfl (by simp)
  have img := hfact _ _ A1 (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> simp)
  simp only [List.map_cons, List.map_nil, h5] at img
  refine ⟨h (θ 3), h (θ 4), hmono _ (by simp) _ (by simp) (m 3 4 (by omega) (by omega)), ?_, img⟩
  rw [← h5]
  exact hmono _ (by simp) _ (by simp) (m 4 5 (by omega) (by omega))

/-- No system whose facts all lie at or above the point of the name `3` certifies the
two-leaf tree.  So points that are shared by the base of every pattern, with facts taken
from those certificates only, cannot work beyond rank `ω`. -/
theorem twoLeaf_no_floor (S : CleanRows.Sys Ω) {θ : ℕ → Ω} (c : CleanRows.Cert S twoLeaf θ) :
    ¬ ∀ ys m, S.Act ys m → ∀ y ∈ ys, θ 3 ≤ y := by
  intro floor
  obtain ⟨u, w, uw, w3, act⟩ := twoLeaf_forced S c
  exact absurd (floor _ _ act u (by simp)) (not_le.mpr (uw.trans w3))

open Ordinal in
/-- The triples of the translation system of A-R988 §6. -/
def TransTriple (a b c : Ordinal.{0}) : Prop :=
  ∃ α γ : Ordinal.{0}, a = ω ^ α ∧ b = ω ^ α + ω ^ γ ∧ c = ω ^ α + ω ^ γ * 2

open Ordinal in
theorem omega_opow_ne_trans_top (α β γ : Ordinal.{0}) : ω ^ β ≠ ω ^ α + ω ^ γ * 2 := by
  intro e
  have pos : (0 : Ordinal.{0}) < ω ^ γ := opow_pos _ omega0_pos
  have two : ω ^ γ * 2 = ω ^ γ + ω ^ γ := by
    rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num, mul_add, mul_one]
  have g1 : ω ^ γ < ω ^ γ * 2 := by rw [two]; exact lt_add_of_pos_right _ pos
  have g2 : ω ^ γ * 2 ≤ ω ^ β := by rw [e]; exact le_add_self
  have a1 : ω ^ α < ω ^ β := by rw [e]; exact lt_add_of_pos_right _ (pos.trans g1)
  have p := isPrincipal_add_omega0_opow β
  have g3 : ω ^ γ * 2 < ω ^ β := by rw [two]; exact p (g1.trans_le g2) (g1.trans_le g2)
  exact (lt_irrefl (ω ^ β)) (by nth_rewrite 1 [e]; exact p a1 g3)

/-- **The translation triples cannot certify two leaves.**  In any system over the ordinals
whose triples of step 1 are translation triples, the two-leaf tree has no certificate. -/
theorem twoLeaf_no_translation (S : CleanRows.Sys Ordinal.{0})
    (trans : ∀ a b c, S.Act [a, b, c] 1 → TransTriple a b c) (θ : ℕ → Ordinal.{0}) :
    ¬ CleanRows.Cert S twoLeaf θ := by
  intro c
  obtain ⟨u, w, _, _, act⟩ := twoLeaf_forced S c
  obtain ⟨α, γ, -, -, top⟩ := trans _ _ _ act
  have A1 : S.Act [θ 3, θ 4, θ 5] 1 :=
    (c.rows ([0, 1, 2, 3, 4, 5], 3) (by simp [twoLeaf, base])).2 3 4 5 rfl
  obtain ⟨β, _, root, -, -⟩ := trans _ _ _ A1
  exact omega_opow_ne_trans_top α β γ (root ▸ top)

end LogicUnity.CrossRepo.ReflectionCertificates.Converse

open LogicUnity.CrossRepo.ReflectionCertificates.Converse in
#print axioms dense_cert
open LogicUnity.CrossRepo.ReflectionCertificates.Converse in
#print axioms fact_head_room
open LogicUnity.CrossRepo.ReflectionCertificates.Converse in
#print axioms twoLeaf_ranked
open LogicUnity.CrossRepo.ReflectionCertificates.Converse in
#print axioms twoLeaf_valid
open LogicUnity.CrossRepo.ReflectionCertificates.Converse in
#print axioms twoLeaf_clean
open LogicUnity.CrossRepo.ReflectionCertificates.Converse in
#print axioms twoLeaf_forced
open LogicUnity.CrossRepo.ReflectionCertificates.Converse in
#print axioms twoLeaf_no_floor
open LogicUnity.CrossRepo.ReflectionCertificates.Converse in
#print axioms twoLeaf_no_translation
