import Entries
import Numbers

/-!
# The list proves every universal statement that is true below `ε₀`

`picture`: every finite set of points of a structure that satisfies the list `Base` has an exact
copy among the ordinals; its fixed points can be sent to any increasing places. `complete_at`,
`complete_at_iff`: a list for the ordinals below `ε_ o`, for every `o`. `complete` (and `complete_iff`): a statement without quantifiers in `0`, `+`,
`ω ^ x`, `=`, `<` that holds for all ordinals below `ε₀` holds in every such structure. `complete_exists`: a true
statement `∃ ∀` has closed terms as examples, and the rest holds in every such structure.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsComplete

universe u

open Ordinal RoadFoothillsCalculus RoadFoothillsEntries RoadFoothillsLists

set_option linter.unusedSectionVars false

variable {N : Type*} [Base N]

/-- Between `a` and `t` there is room for the points that lie there. -/
theorem room (a : N) (Q : Finset N) : ∀ t : N, (∀ s ∈ Q, a < s ∧ s < t) → a < t →
    a + num (Q.card + 1) ≤ t := by
  classical
  induction Q using Finset.induction_on_max with
  | empty =>
    intro t _ h
    simpa [num, Base.zero_add'] using succ_le h
  | insert m Q hm ih =>
    intro t h _
    have hmQ : m ∉ Q := fun h' => lt_irrefl _ (hm m h')
    have h1 := ih m (fun s hs => ⟨(h s (Finset.mem_insert_of_mem hs)).1, hm s hs⟩)
      (h m (Finset.mem_insert_self _ _)).1
    rw [Finset.card_insert_of_notMem hmQ]
    change a + (num (Q.card + 1) + Base.e 0) ≤ t
    rw [← Base.add_assoc']
    exact (RoadFoothillsEntries.add_le _ h1).trans (succ_le (h m (Finset.mem_insert_self _ _)).2)

theorem descending (P : Finset N) : ∃ L : List N, (∀ x, x ∈ L ↔ x ∈ P) ∧ L.Pairwise (· > ·) := by
  classical
  induction P using Finset.induction_on_max with
  | empty => exact ⟨[], by simp, List.Pairwise.nil⟩
  | insert m P hm ih =>
    obtain ⟨L, h1, h2⟩ := ih
    exact ⟨m :: L, fun x => by simp [h1], List.pairwise_cons.2
      ⟨fun x hx => hm x ((h1 x).1 hx), h2⟩⟩

/-- Recursion along a finite set. -/
theorem solve (E : Finset N) (G : N → (N → Ordinal.{0}) → Ordinal.{0})
    (hG : ∀ t ∈ E, ∀ g g' : N → Ordinal.{0}, (∀ s ∈ E, s < t → g s = g' s) → G t g = G t g') :
    ∃ ν : N → Ordinal.{0}, ∀ t ∈ E, ν t = G t ν := by
  classical
  induction E using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert m E hm ih =>
    obtain ⟨ν, hν⟩ := ih fun t ht g g' h => hG t (Finset.mem_insert_of_mem ht) g g' fun s hs hst => by
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact absurd hst (not_lt.2 (hm t ht).le)
      · exact h s hs hst
    refine ⟨Function.update ν m (G m ν), fun t ht => ?_⟩
    have key : ∀ t ∈ insert m E, G t (Function.update ν m (G m ν)) = G t ν := fun t ht =>
      hG t ht _ _ fun s _ hst => by
        have : s ≠ m := by
          rintro rfl
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact lt_irrefl _ hst
          · exact lt_asymm hst (hm t ht)
        rw [Function.update_of_ne this]
    rw [key t ht]
    rcases Finset.mem_insert.1 ht with rfl | ht
    · rw [Function.update_self]
    · rw [Function.update_of_ne (hm t ht).ne]; exact hν t ht

theorem eps_add {o x y : Ordinal.{0}} (hx : x < ε_ o) (hy : y < ε_ o) : x + y < ε_ o := by
  have hp := isPrincipal_add_omega0_opow (ε_ o)
  rw [omega0_opow_epsilon] at hp
  exact hp hx hy

theorem Sl_eps {o : Ordinal.{0}} {g : N → Ordinal.{0}} {f : N → ℕ} {L : List N}
    (h : ∀ q ∈ L, f q ≠ 0 → g q < ε_ o) : Sl g f L < ε_ o := by
  induction L with
  | nil => exact epsilon_pos o
  | cons q L ih =>
    refine eps_add ?_ (ih fun r hr => h r (by simp [hr]))
    by_cases hq : f q = 0
    · rw [hq]; simpa using epsilon_pos o
    · have := term_lt (h q (by simp) hq) (f q)
      rwa [omega0_opow_epsilon] at this

theorem le_Sl {g : N → Ordinal.{0}} {f : N → ℕ} {L : List N} {p : N} (hp : p ∈ L) (h : f p ≠ 0) :
    ω ^ g p ≤ Sl g f L := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · refine le_trans ?_ (le_add_of_nonneg_right zero_le)
      calc ω ^ g p = ω ^ g p * ((1 : ℕ) : Ordinal.{0}) := by simp
        _ ≤ _ := mul_le_mul_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h) _
    · exact (ih hp).trans (le_add_of_nonneg_left zero_le)

/-- **Exact copies.** For a finite set `F` of points there is a finite set `E` such that every
increasing choice of places for the fixed points in `E` gives an exact copy of `F`. -/
theorem picture (F : Finset N) (h0 : (0 : N) ∈ F) : ∃ E : Finset N, F ⊆ E ∧
    ∀ ρ : N → Ordinal.{0}, (∀ g ∈ E, ∀ g' ∈ E, Base.e g = g → Base.e g' = g' → g < g' → ρ g < ρ g') →
    ∃ ν : N → Ordinal.{0},
    (∀ x ∈ F, ∀ o, (∀ g ∈ E, Base.e g = g → g ≤ x → ρ g < o) → ν x < ε_ o) ∧
    ν 0 = 0 ∧ (∀ x ∈ F, ∀ y ∈ F, x < y → ν x < ν y) ∧
    (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y = z → ν x + ν y = ν z) ∧
    (∀ x ∈ F, ∀ y ∈ F, Base.e x = y → ω ^ ν x = ν y) ∧
    ∀ g ∈ F, Base.e g = g → ν g = ε_ (ρ g) := by
  classical
  set V : Finset N := F ∪ F.image Base.lead with hV
  set P : Finset N := V.image Base.lead ∪
    (V ×ˢ F).image fun q => Base.lead (Base.sub q.2 q.1) with hP
  set E : Finset N := V ∪ P with hE
  have FV : ∀ x ∈ F, x ∈ V := fun x hx => Finset.mem_union_left _ hx
  have VE : ∀ x ∈ V, x ∈ E := fun x hx => Finset.mem_union_left _ hx
  have FE : ∀ x ∈ F, x ∈ E := fun x hx => VE x (FV x hx)
  have PE : ∀ x ∈ P, x ∈ E := fun x hx => Finset.mem_union_right _ hx
  have LV : ∀ x ∈ F, Base.lead x ∈ V := fun x hx =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  have PV : ∀ x ∈ V, Base.lead x ∈ P := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have PD : ∀ x ∈ V, ∀ y ∈ F, Base.lead (Base.sub y x) ∈ P := fun x hx y hy =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩)
  refine ⟨E, FE, fun ρ hρ => ?_⟩
  obtain ⟨n, n0, n1, n2, n3⟩ := numbers V (E.card + 1)
  obtain ⟨L, hL, hLs⟩ := descending P
  let G : N → (N → Ordinal.{0}) → Ordinal.{0} := fun t g =>
    if Base.e t = t then ε_ (ρ t) else
    if t ∈ F then Sl g (n t) L else (E.filter (· < t)).sup fun s => g s + 1
  -- exponents of a point that is no fixed point are smaller
  have below : ∀ t q, Base.e t ≠ t → n t q ≠ 0 → q < t := fun t q ht hne => not_le.1 fun h1 =>
    hne (n0 _ _ ((lt_of_le_of_ne (Base.le_e t) (Ne.symm ht)).trans_le (e_mono h1)))
  obtain ⟨ν, hν⟩ := solve E G (by
    intro t _ g g' h
    by_cases hg : Base.e t = t
    · simp only [G, hg, if_true]
    by_cases htF : t ∈ F
    · simp only [G, hg, htF, if_true, if_false]
      exact Sl_congr (fun _ _ => rfl) fun q hq hne => h q (PE q ((hL q).1 hq)) (below t q hg hne)
    · simp only [G, hg, htF, if_false]
      refine Finset.sup_congr rfl fun s hs => ?_
      rw [h s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2])
  have hνG : ∀ t ∈ E, Base.e t = t → ν t = ε_ (ρ t) := fun t ht hg => by
    rw [hν t ht]; simp only [G, hg, if_true]
  have hνF' : ∀ t ∈ F, Base.e t ≠ t → ν t = Sl ν (n t) L := fun t ht hg => by
    rw [hν t (FE t ht)]; simp only [G, hg, ht, if_true, if_false]
  have hνS : ∀ t ∈ V, Base.e t = t → ν t = Sl ν (n t) L := fun t ht hg => by
    have h1 : t ∈ L := (hL t).2 (by have := PV t ht; rwa [← hg, lead_e] at this)
    have h2 := n1 t (hg.symm ▸ ht)
    rw [hg] at h2
    rw [Sl_single hLs h1 h2.1 fun q _ hq => h2.2 q hq, hνG t (VE t ht) hg, omega0_opow_epsilon]
  have hνF : ∀ t ∈ F, ν t = Sl ν (n t) L := fun t ht => by
    by_cases hg : Base.e t = t
    · exact hνS t (FV t ht) hg
    · exact hνF' t ht hg
  have hνP : ∀ t ∈ E, t ∉ F → Base.e t ≠ t → ν t = (E.filter (· < t)).sup fun s => ν s + 1 :=
    fun t ht h hg => by
      conv_lhs => rw [hν t ht]
      simp only [G, hg, h, if_false]
  have ν0 : ν 0 = 0 := by
    rw [hνF 0 h0]; exact Sl_zero fun q _ => n0 _ _ (e_pos q)
  -- bounds
  have small : ∀ o : Ordinal.{0}, ∀ k : ℕ, ∀ T ∈ E, (E.filter (· < T)).card ≤ k →
      (∀ g ∈ E, Base.e g = g → g ≤ T → ρ g < o) → ν T < ε_ o := by
    intro o k
    induction k with
    | zero =>
      intro T hT hc ho
      have hemp := Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
      by_cases hg : Base.e T = T
      · rw [hνG T hT hg]; exact (veblen_lt_veblen_iff_right (o := 1)).2 (ho T hT hg le_rfl)
      by_cases hTF : T ∈ F
      · rw [hνF T hTF]
        refine Sl_eps fun q hq hne => ?_
        have : q ∈ E.filter (· < T) :=
          Finset.mem_filter.2 ⟨PE q ((hL q).1 hq), below T q hg hne⟩
        rw [hemp] at this; exact absurd this (Finset.notMem_empty q)
      · rw [hνP T hT hTF hg, hemp]; simpa using epsilon_pos o
    | succ k ih =>
      intro T hT hc ho
      have C : ∀ r ∈ E, r < T → ν r < ε_ o := by
        intro r hr hrT
        refine ih r hr (Nat.lt_succ_iff.1 (lt_of_lt_of_le (Finset.card_lt_card ?_) hc))
          fun g h1 h2 h3 => ho g h1 h2 (h3.trans hrT.le)
        refine (Finset.ssubset_iff_of_subset fun q hq => ?_).2
          ⟨r, Finset.mem_filter.2 ⟨hr, hrT⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.trans hrT⟩
      by_cases hg : Base.e T = T
      · rw [hνG T hT hg]; exact (veblen_lt_veblen_iff_right (o := 1)).2 (ho T hT hg le_rfl)
      by_cases hTF : T ∈ F
      · rw [hνF T hTF]
        exact Sl_eps fun q hq hne => C q (PE q ((hL q).1 hq)) (below T q hg hne)
      · rw [hνP T hT hTF hg]
        exact (Finset.sup_lt_iff (epsilon_pos o)).2 fun s hs =>
          eps_add (C s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2)
            (one_lt_omega0.trans (omega0_lt_epsilon o))
  -- the map is increasing
  have mono : ∀ k : ℕ, ∀ T ∈ E, (E.filter (· < T)).card ≤ k → ∀ s ∈ E, s < T → ν s < ν T := by
    intro k
    induction k with
    | zero =>
      intro T _ hc s hs hsT
      have : s ∈ E.filter (· < T) := Finset.mem_filter.2 ⟨hs, hsT⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at this
      exact absurd this (Finset.notMem_empty s)
    | succ k ih =>
      intro T hT hc s hs hsT
      have C : ∀ r ∈ E, r < T → ∀ q ∈ E, q < r → ν q < ν r := by
        intro r hr hrT
        refine ih r hr (Nat.lt_succ_iff.1 (lt_of_lt_of_le (Finset.card_lt_card ?_) hc))
        refine (Finset.ssubset_iff_of_subset fun q hq => ?_).2
          ⟨r, Finset.mem_filter.2 ⟨hr, hrT⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.trans hrT⟩
      by_cases hTg : Base.e T = T
      · rw [hνG T hT hTg]
        exact small _ _ s hs le_rfl fun g h1 h2 h3 => hρ g h1 T hT h2 hTg (h3.trans_lt hsT)
      by_cases hTF : T ∈ F
      · -- the greatest point up to `s` that lies in `F` or is a fixed point
        have hne : (E.filter fun r => r ≤ s ∧ (r ∈ F ∨ Base.e r = r)).Nonempty :=
          ⟨0, Finset.mem_filter.2 ⟨FE 0 h0, nn s, Or.inl h0⟩⟩
        set a := (E.filter fun r => r ≤ s ∧ (r ∈ F ∨ Base.e r = r)).max' hne with ha
        obtain ⟨haE, has, haF⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
        rw [← ha] at haE haF has
        have hmax : ∀ r ∈ E, r ≤ s → r ∈ F ∨ Base.e r = r → r ≤ a := fun r hr h h' =>
          Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hr, h, h'⟩)
        have haT : a < T := has.trans_lt hsT
        have bound : ∀ j : ℕ, ∀ r ∈ E, a ≤ r → r ≤ s →
            (E.filter fun q => a < q ∧ q ≤ r).card ≤ j → ν r ≤ ν a + j := by
          intro j
          induction j with
          | zero =>
            intro r hr har _ hj
            rcases eq_or_lt_of_le har with h | har
            · rw [← h]; simp
            · have : r ∈ E.filter fun q => a < q ∧ q ≤ r :=
                Finset.mem_filter.2 ⟨hr, har, le_rfl⟩
              rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hj)] at this
              exact absurd this (Finset.notMem_empty r)
          | succ j ihj =>
            intro r hr har hrs hj
            rcases eq_or_lt_of_le har with h | har
            · rw [← h]; exact le_add_of_nonneg_right zero_le
            · have hrF : r ∉ F := fun h => absurd har (not_lt.2 (hmax r hr hrs (Or.inl h)))
              have hrg : Base.e r ≠ r := fun h => absurd har (not_lt.2 (hmax r hr hrs (Or.inr h)))
              rw [hνP r hr hrF hrg]
              refine Finset.sup_le fun q hq => ?_
              obtain ⟨hqE, hqr⟩ := Finset.mem_filter.1 hq
              rw [Nat.cast_succ, ← add_assoc]
              refine add_le_add_left ?_ 1
              rcases lt_or_ge a q with haq | haq
              · refine ihj q hqE haq.le (hqr.le.trans hrs)
                  (Nat.lt_succ_iff.1 (lt_of_lt_of_le (Finset.card_lt_card ?_) hj))
                refine (Finset.ssubset_iff_of_subset fun z hz => ?_).2
                  ⟨r, Finset.mem_filter.2 ⟨hr, har, le_rfl⟩, fun h =>
                    absurd hqr (not_lt.2 (Finset.mem_filter.1 h).2.2)⟩
                obtain ⟨z1, z2, z3⟩ := Finset.mem_filter.1 hz
                exact Finset.mem_filter.2 ⟨z1, z2, z3.trans hqr.le⟩
              · refine le_trans ?_ (le_add_of_nonneg_right zero_le)
                rcases eq_or_lt_of_le haq with h | haq
                · rw [h]
                · exact (C a haE haT q hqE haq).le
        set Q := E.filter fun q => a < q ∧ q ≤ s with hQ
        refine (bound Q.card s hs has le_rfl le_rfl).trans_lt ?_
        have mem : ∀ q, q ∈ L.filter (fun q => decide (q < T)) ↔ q ∈ P ∧ q < T := fun q => by
          simp [List.mem_filter, hL]
        have z2 : ∀ q ∈ L, T ≤ q → n T q = 0 := fun q _ hq => by
          by_contra h; exact absurd (below T q hTg h) (not_lt.2 hq)
        by_cases haV : a ∈ V
        · -- the first difference of `a` and `T`
          set d := Base.sub T a with hd
          have hTd : a + d = T := Base.add_sub' _ _ haT.le
          have hd0 : 0 < d := by
            refine lt_of_le_of_ne (nn _) fun h => ?_
            rw [← h, Base.add_zero'] at hTd; exact haT.ne hTd
          set p := Base.lead d with hp
          have hpP : p ∈ P := PD a haV T hTF
          obtain ⟨hn1, hn2, hn3⟩ := n2 a haV d (hTd.symm ▸ FV T hTF) hd0
          have hpT : p < T := below T p hTg (by rw [hTd] at hn2; exact (Nat.zero_lt_of_lt hn2).ne')
          have hνa : ν a = Sl ν (n a) L := haF.elim (hνF a) (hνS a haV)
          have z1 : ∀ q ∈ L, T ≤ q → n a q = 0 := fun q _ hq => n0 _ _
            (haT.trans_le (hq.trans (Base.le_e q)))
          rw [hνa, hνF T hTF, Sl_filter z1, Sl_filter z2]
          refine Sl_less (hLs.filter _) (fun q hq r hr hqr => ?_) ((mem p).2 ⟨hpP, hpT⟩) Q.card
            (fun q _ hpq => ?_) ?_ ?_
          · exact C r (PE r ((mem r).1 hr).1) ((mem r).1 hr).2 q (PE q ((mem q).1 hq).1) hqr
          · rw [← hTd]; exact (hn1 q hpq).symm
          · rw [← hTd]; exact hn2
          · rcases eq_or_lt_of_le (nn p) with hp0 | hp0
            · right
              have h1 := room a Q T (fun q hq => by
                obtain ⟨_, q2, q3⟩ := Finset.mem_filter.1 hq
                exact ⟨q2, q3.trans_lt hsT⟩) haT
              rw [← hTd] at h1
              have h3 := hn3 (Q.card + 1)
                (Nat.succ_le_succ (Finset.card_le_card (Finset.filter_subset _ _))) hp0.symm
                (le_of_add h1)
              rw [hTd] at h3
              rw [← hp0]; omega
            · left
              have h1 := C p (PE p hpP) hpT 0 (FE 0 h0) hp0
              rw [ν0] at h1
              exact Order.one_le_iff_pos.2 h1
        · -- a hidden fixed point: the leading exponent of `T` is larger
          have hag : Base.e a = a := haF.resolve_left fun h => haV (FV a h)
          have hT0 : 0 < T := (nn a).trans_lt haT
          obtain ⟨l1, l2⟩ := Base.lead_spec T hT0
          set p := Base.lead T with hp
          have hap : a < p := by
            refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => haV (h ▸ LV T hTF)
            have h1 := l2.trans_le (e_mono (succ_le h))
            rw [hag] at h1; exact lt_asymm h1 haT
          have hnp : n T p ≠ 0 := by
            have h1 := (n2 0 (FV 0 h0) T (by rw [Base.zero_add']; exact FV T hTF) hT0).2.1
            rw [Base.zero_add'] at h1; exact (Nat.zero_lt_of_lt h1).ne'
          have hpT : p < T := below T p hTg hnp
          have hpP : p ∈ P := PV T (FV T hTF)
          have h1 := C p (PE p hpP) hpT a haE hap
          rw [hνF T hTF]
          refine lt_of_lt_of_le ?_ (le_Sl ((hL p).2 hpP) hnp)
          have h2 : (1 : Ordinal.{0}) ≤ ν p := Order.one_le_iff_pos.2 (zero_le.trans_lt h1)
          refine isPrincipal_add_omega0_opow _ (h1.trans_le (right_le_opow _ one_lt_omega0))
            ((natCast_lt_omega0 _).trans_le ?_)
          calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
            _ ≤ ω ^ ν p := opow_le_opow_right omega0_pos h2
      · rw [hνP T hT hTF hTg]
        exact (lt_add_one (ν s)).trans_le
          (Finset.le_sup (f := fun s => ν s + 1) (Finset.mem_filter.2 ⟨hs, hsT⟩))
  have mono' : ∀ s ∈ E, ∀ T ∈ E, s < T → ν s < ν T := fun s hs T hT h =>
    mono _ T hT le_rfl s hs h
  have hgL : ∀ a ∈ L, ∀ b ∈ L, a < b → ν a < ν b := fun a ha b hb h =>
    mono' a (PE a ((hL a).1 ha)) b (PE b ((hL b).1 hb)) h
  refine ⟨ν, fun x hx o ho => small o _ x (FE x hx) le_rfl ho, ν0,
    fun x hx y hy h => mono' x (FE x hx) y (FE y hy) h, ?_, ?_, fun g hg h => hνG g (FE g hg) h⟩
  · intro x hx y hy z hz h
    rcases eq_or_lt_of_le (nn y) with hy0 | hy0
    · rw [← hy0, Base.add_zero'] at h
      rw [← hy0, ν0, add_zero, h]
    · subst h
      rw [hνF x hx, hνF y hy, hνF _ hz]
      obtain ⟨g1, -, -⟩ := n2 x (FV x hx) y (FV _ hz) hy0
      obtain ⟨g2, g3⟩ := n3 x (FV x hx) y (FV y hy) (FV _ hz) hy0
      obtain ⟨-, g4, -⟩ := n2 0 (FV 0 h0) y (by rw [Base.zero_add']; exact FV y hy) hy0
      rw [Base.zero_add'] at g4
      exact Sl_add hLs hgL ((hL _).2 (PV y (FV y hy))) (fun q _ hq => g1 q hq)
        (fun q _ hq => n0 _ _ ((Base.lead_spec y hy0).2.trans_le (e_mono (succ_le hq)))) g2
        (by omega) fun q _ hq => g3 q hq
  · intro x hx y hy h
    subst h
    rw [hνF _ hy]
    refine (Sl_single hLs ((hL x).2 ?_) (n1 x (FV _ hy)).1 fun q _ hq =>
      (n1 x (FV _ hy)).2 q hq).symm
    have := PV _ (FV _ hy)
    rwa [lead_e] at this

/-! ### Statements -/

/-- Terms in `0`, `+` and `ω ^ x`. -/
inductive Term
  | var (i : ℕ)
  | zero
  | add (s t : Term)
  | e (t : Term)

/-- Statements without quantifiers. -/
inductive Form
  | eq (s t : Term)
  | lt (s t : Term)
  | not (φ : Form)
  | and (φ ψ : Form)

/-- The value of a term in a structure with the list. -/
def Term.val (v : ℕ → N) : Term → N
  | var i => v i
  | zero => 0
  | add s t => s.val v + t.val v
  | e t => Base.e (t.val v)

/-- Truth in a structure with the list. -/
def Form.True (v : ℕ → N) : Form → Prop
  | eq s t => s.val v = t.val v
  | lt s t => s.val v < t.val v
  | not φ => ¬ φ.True v
  | and φ ψ => φ.True v ∧ ψ.True v

/-- The value of a term among the ordinals. -/
noncomputable def Term.ord (v : ℕ → Ordinal.{0}) : Term → Ordinal.{0}
  | var i => v i
  | zero => 0
  | add s t => s.ord v + t.ord v
  | e t => ω ^ t.ord v

/-- Truth among the ordinals. -/
def Form.Ord (v : ℕ → Ordinal.{0}) : Form → Prop
  | eq s t => s.ord v = t.ord v
  | lt s t => s.ord v < t.ord v
  | not φ => ¬ φ.Ord v
  | and φ ψ => φ.Ord v ∧ ψ.Ord v

section
open Classical

/-- The values of all parts of a term. -/
noncomputable def Term.parts (v : ℕ → N) : Term → Finset N
  | var i => {v i}
  | zero => {0}
  | add s t => insert (s.val v + t.val v) (s.parts v ∪ t.parts v)
  | e t => insert (Base.e (t.val v)) (t.parts v)

/-- The values of all terms in a statement. -/
noncomputable def Form.parts (v : ℕ → N) : Form → Finset N
  | eq s t => s.parts v ∪ t.parts v
  | lt s t => s.parts v ∪ t.parts v
  | not φ => φ.parts v
  | and φ ψ => φ.parts v ∪ ψ.parts v

theorem Term.val_mem (v : ℕ → N) (t : Term) : t.val v ∈ t.parts v := by
  cases t <;> simp [Term.val, Term.parts]

/-- An exact copy of a finite set of points keeps the truth of statements about these points. -/
theorem copy_iff (F : Finset N) (ν : N → Ordinal.{0}) (h2 : ν 0 = 0)
    (h3 : ∀ x ∈ F, ∀ y ∈ F, x < y → ν x < ν y)
    (h4 : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y = z → ν x + ν y = ν z)
    (h5 : ∀ x ∈ F, ∀ y ∈ F, Base.e x = y → ω ^ ν x = ν y) (v : ℕ → N) (w : ℕ → Ordinal.{0})
    (hw : ∀ i, v i ∈ F → w i = ν (v i)) (ψ : Form) :
    ψ.parts v ⊆ F → (ψ.Ord w ↔ ψ.True v) := by
  have ht : ∀ t : Term, t.parts v ⊆ F → t.ord w = ν (t.val v) := by
    intro t
    induction t with
    | var i =>
      intro hs
      exact hw i (hs (by simp [Term.parts]))
    | zero => intro _; exact h2.symm
    | add s t is it =>
      intro hs
      have s1 : s.parts v ⊆ F := fun x hx => hs (by simp [Term.parts, hx])
      have s2 : t.parts v ⊆ F := fun x hx => hs (by simp [Term.parts, hx])
      simp only [Term.ord, Term.val]
      rw [is s1, it s2]
      exact h4 _ (s1 (s.val_mem v)) _ (s2 (t.val_mem v)) _ (hs (by simp [Term.parts])) rfl
    | e t it =>
      intro hs
      have s2 : t.parts v ⊆ F := fun x hx => hs (by simp [Term.parts, hx])
      simp only [Term.ord, Term.val]
      rw [it s2]
      exact h5 _ (s2 (t.val_mem v)) _ (hs (by simp [Term.parts])) rfl
  induction ψ with
  | eq s t =>
    intro hs
    have s1 : s.parts v ⊆ F := fun x hx => hs (by simp [Form.parts, hx])
    have s2 : t.parts v ⊆ F := fun x hx => hs (by simp [Form.parts, hx])
    simp only [Form.Ord, Form.True]
    rw [ht s s1, ht t s2]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    rcases lt_trichotomy (s.val v) (t.val v) with g | g | g
    · exact absurd h (h3 _ (s1 (s.val_mem v)) _ (s2 (t.val_mem v)) g).ne
    · exact g
    · exact absurd h (h3 _ (s2 (t.val_mem v)) _ (s1 (s.val_mem v)) g).ne'
  | lt s t =>
    intro hs
    have s1 : s.parts v ⊆ F := fun x hx => hs (by simp [Form.parts, hx])
    have s2 : t.parts v ⊆ F := fun x hx => hs (by simp [Form.parts, hx])
    simp only [Form.Ord, Form.True]
    rw [ht s s1, ht t s2]
    refine ⟨fun h => ?_, fun h => h3 _ (s1 (s.val_mem v)) _ (s2 (t.val_mem v)) h⟩
    rcases lt_trichotomy (s.val v) (t.val v) with g | g | g
    · exact g
    · rw [g] at h; exact absurd h (lt_irrefl _)
    · exact absurd h (lt_asymm (h3 _ (s2 (t.val_mem v)) _ (s1 (s.val_mem v)) g))
  | not ψ ih => intro hs; exact not_congr (ih hs)
  | and ψ χ ih ih' =>
    intro hs
    exact and_congr (ih fun x hx => hs (by simp [Form.parts, hx]))
      (ih' fun x hx => hs (by simp [Form.parts, hx]))

/-- A statement that is true below `δ` is true for points with an exact copy below `δ`. -/
theorem transfer (φ : Form) {δ : Ordinal.{0}} (h00 : 0 < δ)
    (h : ∀ v : ℕ → Ordinal.{0}, (∀ i, v i < δ) → φ.Ord v) (v : ℕ → N)
    (hp : ∃ ν : N → Ordinal.{0}, (∀ x ∈ insert 0 (φ.parts v), ν x < δ) ∧ ν 0 = 0 ∧
      (∀ x ∈ insert 0 (φ.parts v), ∀ y ∈ insert 0 (φ.parts v), x < y → ν x < ν y) ∧
      (∀ x ∈ insert 0 (φ.parts v), ∀ y ∈ insert 0 (φ.parts v), ∀ z ∈ insert 0 (φ.parts v),
        x + y = z → ν x + ν y = ν z) ∧
      ∀ x ∈ insert 0 (φ.parts v), ∀ y ∈ insert 0 (φ.parts v), Base.e x = y → ω ^ ν x = ν y) :
    φ.True v := by
  obtain ⟨ν, h1, h2, h3, h4, h5⟩ := hp
  let w : ℕ → Ordinal.{0} := fun i => if v i ∈ insert 0 (φ.parts v) then ν (v i) else 0
  have hw : ∀ i, w i < δ := fun i => by
    by_cases hi : v i ∈ insert 0 (φ.parts v)
    · simp only [w, hi, if_true]; exact h1 _ hi
    · simp only [w, hi, if_false]; exact h00
  exact (copy_iff _ ν h2 h3 h4 h5 v w (fun i hi => by simp only [w, hi, if_true]) φ
    (Finset.subset_insert _ _)).1 (h w hw)

/-- **The list proves every universal statement that is true below `ε_ o`**, together with "there are
at most `o` fixed points", which says something only if `o` is finite. -/
theorem complete_at (o : Ordinal.{0}) (φ : Form)
    (h : ∀ v : ℕ → Ordinal.{0}, (∀ i, v i < ε_ o) → φ.Ord v)
    (hN : ∀ S : Finset N, (∀ g ∈ S, Base.e g = g) → (S.card : Ordinal.{0}) ≤ o) (v : ℕ → N) :
    φ.True v := by
  obtain ⟨E, -, hE⟩ := picture (insert 0 (φ.parts v)) (Finset.mem_insert_self _ _)
  obtain ⟨ν, h1, h2, h3, h4, h5, -⟩ := hE
    (fun g => ((E.filter fun g' => Base.e g' = g' ∧ g' < g).card : Ordinal.{0})) (by
      intro g hg g' _ h1 _ hlt
      have : (E.filter fun x => Base.e x = x ∧ x < g).card <
          (E.filter fun x => Base.e x = x ∧ x < g').card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2
          ⟨g, Finset.mem_filter.2 ⟨hg, h1, hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.2⟩)
        obtain ⟨q1, q2, q3⟩ := Finset.mem_filter.1 hq
        exact Finset.mem_filter.2 ⟨q1, q2, q3.trans hlt⟩
      exact_mod_cast this)
  refine transfer φ (epsilon_pos o) h v ⟨ν, fun x hx => h1 x hx o fun g hg hgg _ => ?_, h2, h3, h4,
    h5⟩
  have h6 : (E.filter fun x => Base.e x = x ∧ x < g).card < (E.filter fun x => Base.e x = x).card := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2
      ⟨g, Finset.mem_filter.2 ⟨hg, hgg⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.2⟩)
    obtain ⟨q1, q2, -⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_filter.2 ⟨q1, q2⟩
  exact lt_of_lt_of_le (by exact_mod_cast h6) (hN _ fun g hg => (Finset.mem_filter.1 hg).2)

/-- **The list for `ε₀` proves every true universal statement.** If a statement without quantifiers
is true for all ordinals below `ε₀`, it is true in every structure that satisfies the list. -/
theorem complete {N : Type*} [Calc N] (φ : Form)
    (h : ∀ v : ℕ → Ordinal.{0}, (∀ i, v i < ε_ 0) → φ.Ord v) (v : ℕ → N) : φ.True v :=
  complete_at 0 φ h (fun S hS => by
    have : S = ∅ := Finset.eq_empty_of_forall_notMem fun g hg => (Calc.lt_e g).ne' (hS g hg)
    simp [this]) v

end

theorem Term.ord_eq {o : Ordinal.{0}} (v : ℕ → Set.Iio (ε_ o)) (t : Term) :
    (t.val v).1 = t.ord fun i => (v i).1 := by
  induction t with
  | var i => rfl
  | zero => rfl
  | add s t is it => simp only [Term.ord, ← is, ← it]; rfl
  | e t it => simp only [Term.ord, ← it]; rfl

theorem Form.ord_iff {o : Ordinal.{0}} (v : ℕ → Set.Iio (ε_ o)) (φ : Form) :
    φ.True v ↔ φ.Ord fun i => (v i).1 := by
  induction φ with
  | eq s t => simp only [Form.True, Form.Ord, ← Term.ord_eq]; exact Subtype.ext_iff
  | lt s t => simp only [Form.True, Form.Ord, ← Term.ord_eq]; exact Iff.rfl
  | not φ ih => exact not_congr ih
  | and φ ψ ih ih' => exact and_congr ih ih'

/-- **Sound and complete for universal statements.** -/
theorem complete_iff (φ : Form) : (∀ v : ℕ → Ordinal.{0}, (∀ i, v i < ε_ 0) → φ.Ord v) ↔
    ∀ (N : Type 1) [Calc N] (v : ℕ → N), φ.True v :=
  ⟨fun h _ _ v => complete φ h v, fun h v hv =>
    (Form.ord_iff (fun i => ⟨v i, hv i⟩) φ).1 (h _ _)⟩

theorem fixed_epsilon {x : Ordinal.{0}} (h : ω ^ x = x) : ∃ i, ε_ i = x := by
  have h1 := mem_range_deriv (f := fun a : Ordinal.{0} => ω ^ a) (isNormal_opow one_lt_omega0) (a := x)
  obtain ⟨i, hi⟩ := h1.2 h
  exact ⟨i, by rw [epsilon_eq_deriv]; exact hi⟩

/-- Below `ε_ o` there are at most `o` fixed points. -/
theorem few_fixed (o : Ordinal.{0}) (S : Finset (Set.Iio (ε_ o))) (hS : ∀ g ∈ S, Base.e g = g) :
    (S.card : Ordinal.{0}) ≤ o := by
  classical
  rcases lt_or_ge o ω with ho | ho
  · obtain ⟨k, rfl⟩ := lt_omega0.1 ho
    have h1 : ∀ g ∈ S, ∃ i : ℕ, i < k ∧ g.1 = ε_ (i : Ordinal.{0}) := fun g hg => by
      have h2 : ω ^ g.1 = g.1 := congrArg Subtype.val (hS g hg)
      obtain ⟨i, hi⟩ := fixed_epsilon h2
      have h3 : i < k := (veblen_lt_veblen_iff_right (o := 1)).1 (hi.trans_lt g.2)
      obtain ⟨i, rfl⟩ := lt_omega0.1 (h3.trans ho)
      exact ⟨i, by exact_mod_cast h3, hi.symm⟩
    choose! f f1 f2 using h1
    have h4 : S.card ≤ (Finset.range k).card := Finset.card_le_card_of_injOn f
      (fun g hg => Finset.mem_coe.2 (Finset.mem_range.2 (f1 g hg))) fun g hg g' hg' h =>
        Subtype.ext (by rw [f2 g hg, f2 g' hg', h])
    rw [Finset.card_range] at h4
    exact_mod_cast h4
  · exact (natCast_lt_omega0 _).le.trans ho

/-- **Sound and complete below `ε_ o`.** -/
theorem complete_at_iff (o : Ordinal.{0}) (φ : Form) :
    (∀ v : ℕ → Ordinal.{0}, (∀ i, v i < ε_ o) → φ.Ord v) ↔ ∀ (N : Type 1) [Base N],
      (∀ S : Finset N, (∀ g ∈ S, Base.e g = g) → (S.card : Ordinal.{0}) ≤ o) →
        ∀ v : ℕ → N, φ.True v :=
  ⟨fun h _ _ hN v => complete_at o φ h hN v, fun h v hv =>
    (Form.ord_iff (fun i => ⟨v i, hv i⟩) φ).1 (h _ (few_fixed o) _)⟩

/-- Terms without variables. -/
def Term.Closed : Term → Prop
  | var _ => False
  | zero => _root_.True
  | add s t => s.Closed ∧ t.Closed
  | e t => t.Closed

/-- Terms put in for variables. -/
def Term.subst (σ : ℕ → Term) : Term → Term
  | var i => σ i
  | zero => zero
  | add s t => add (s.subst σ) (t.subst σ)
  | e t => e (t.subst σ)

/-- Terms put in for variables. -/
def Form.subst (σ : ℕ → Term) : Form → Form
  | eq s t => eq (s.subst σ) (t.subst σ)
  | lt s t => lt (s.subst σ) (t.subst σ)
  | not φ => not (φ.subst σ)
  | and φ ψ => and (φ.subst σ) (ψ.subst σ)

theorem Term.val_subst (σ : ℕ → Term) (v : ℕ → N) (t : Term) :
    (t.subst σ).val v = t.val fun i => (σ i).val v := by
  induction t with
  | var i => rfl
  | zero => rfl
  | add s t is it => simp only [Term.subst, Term.val, is, it]
  | e t it => simp only [Term.subst, Term.val, it]

theorem Term.ord_subst (σ : ℕ → Term) (v : ℕ → Ordinal.{0}) (t : Term) :
    (t.subst σ).ord v = t.ord fun i => (σ i).ord v := by
  induction t with
  | var i => rfl
  | zero => rfl
  | add s t is it => simp only [Term.subst, Term.ord, is, it]
  | e t it => simp only [Term.subst, Term.ord, it]

theorem Form.true_subst (σ : ℕ → Term) (v : ℕ → N) (φ : Form) :
    (φ.subst σ).True v ↔ φ.True fun i => (σ i).val v := by
  induction φ with
  | eq s t => simp only [Form.subst, Form.True, Term.val_subst]
  | lt s t => simp only [Form.subst, Form.True, Term.val_subst]
  | not φ ih => exact not_congr ih
  | and φ ψ ih ih' => exact and_congr ih ih'

theorem Form.ord_subst (σ : ℕ → Term) (v : ℕ → Ordinal.{0}) (φ : Form) :
    (φ.subst σ).Ord v ↔ φ.Ord fun i => (σ i).ord v := by
  induction φ with
  | eq s t => simp only [Form.subst, Form.Ord, Term.ord_subst]
  | lt s t => simp only [Form.subst, Form.Ord, Term.ord_subst]
  | not φ ih => exact not_congr ih
  | and φ ψ ih ih' => exact and_congr ih ih'

/-- Without its first summand an ordinal is smaller. -/
theorem sub_first_lt {x : Ordinal.{0}} (h0 : x ≠ 0) : x - ω ^ log ω x < x := by
  have h4 : ω ^ log ω x + (x - ω ^ log ω x) = x :=
    Ordinal.add_sub_cancel_of_le (opow_log_le_self ω h0)
  refine lt_of_le_of_ne (Ordinal.sub_le_self _ _) fun h => ?_
  rw [h] at h4
  -- `x = ω ^ a + x` is too large
  have key : ∀ n : ℕ, ω ^ log ω x * n ≤ x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : ((n + 1 : ℕ) : Ordinal.{0}) = 1 + n := by rw [add_comm n 1]; push_cast; rfl
      rw [this, mul_add, mul_one]
      calc _ ≤ ω ^ log ω x + x := add_le_add_right ih _
        _ = x := h4
  have h6 : ω ^ (log ω x + 1) ≤ x := by
    rw [opow_add, opow_one]
    refine not_lt.1 fun h7 => ?_
    obtain ⟨n, hn⟩ := lt_omega0.1 ((lt_mul_iff_div_lt (opow_pos _ omega0_pos).ne').1 h7)
    have h8 : x < ω ^ log ω x * ((n + 1 : ℕ) : Ordinal.{0}) := by
      refine (lt_mul_iff_div_lt (opow_pos _ omega0_pos).ne').2 ?_
      rw [hn]; exact_mod_cast Nat.lt_succ_self n
    exact absurd h8 (not_lt.2 (key _))
  exact absurd (lt_opow_succ_log_self one_lt_omega0 x) (not_lt.2 h6)

/-- Every ordinal below `ε₀` is the value of a closed term. -/
theorem exists_closed (x : Ordinal.{0}) (hx : x < ε_ 0) :
    ∃ t : Term, t.Closed ∧ ∀ v, t.ord v = x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · exact ⟨.zero, trivial, fun _ => rfl⟩
    have h1 : ω ^ log ω x ≤ x := opow_log_le_self ω h0
    have h2 : log ω x < x := (lt_opow_self ((log_le_self ω x).trans_lt hx)).trans_le h1
    obtain ⟨s, s1, s2⟩ := ih _ h2 (h2.trans hx)
    obtain ⟨t, t1, t2⟩ := ih _ (sub_first_lt h0) ((sub_first_lt h0).trans hx)
    exact ⟨.add (.e s) t, ⟨s1, t1⟩, fun v => by
      simp only [Term.ord, s2, t2, Ordinal.add_sub_cancel_of_le h1]⟩

open Classical in
/-- **True statements `∃ ∀`.** Let `A` be the set of variables with `∃`, the others have `∀`. If the
statement is true below `ε₀`, closed terms are examples, and the list proves the rest for them. -/
theorem complete_exists (φ : Form) (A : Set ℕ)
    (h : ∃ v : ℕ → Ordinal.{0}, (∀ i, v i < ε_ 0) ∧
      ∀ w : ℕ → Ordinal.{0}, (∀ i, w i < ε_ 0) → (∀ i ∈ A, w i = v i) → φ.Ord w) :
    ∃ t : ℕ → Term, (∀ i, (t i).Closed) ∧ ∀ (N : Type u) [Calc N] (v : ℕ → N),
      (∀ i ∈ A, v i = (t i).val v) → φ.True v := by
  obtain ⟨v, hv, h⟩ := h
  choose t t1 t2 using fun i => exists_closed (v i) (hv i)
  refine ⟨t, t1, fun N _ u hu => ?_⟩
  let σ : ℕ → Term := fun i => if i ∈ A then t i else .var i
  have h1 := complete (φ.subst σ) (fun w hw => (Form.ord_subst σ w φ).2 (h _ (fun i => by
      by_cases hi : i ∈ A
      · simp only [σ, hi, if_true, t2]; exact hv i
      · simp only [σ, hi, if_false]; exact hw i) fun i hi => by
        simp only [σ, hi, if_true, t2])) u
  have h2 : (fun i => (σ i).val u) = u := by
    funext i
    by_cases hi : i ∈ A
    · simp only [σ, hi, if_true]; exact (hu i hi).symm
    · simp only [σ, hi, if_false]; rfl
  rw [Form.true_subst, h2] at h1
  exact h1

end LogicUnity.CrossRepo.RoadFoothillsComplete

#print axioms LogicUnity.CrossRepo.RoadFoothillsComplete.complete
#print axioms LogicUnity.CrossRepo.RoadFoothillsComplete.complete_iff
#print axioms LogicUnity.CrossRepo.RoadFoothillsComplete.complete_exists
#print axioms LogicUnity.CrossRepo.RoadFoothillsComplete.complete_at_iff
