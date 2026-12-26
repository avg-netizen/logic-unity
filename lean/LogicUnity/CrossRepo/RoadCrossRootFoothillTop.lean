import LogicUnity.CrossRepo.RoadCrossRootFoothillLyndon

/-!
# Copying systems with permitted parts closed under parts: the exact condition

Words change at the end only (`FoothillLimit.Cp`). Let the set `F b` of parts that may be copied with
the new letter `b` contain with a word all its parts. An infinite word is *top* if it is greater than
each of its proper tails (`FoothillLyndon.Top`).

* `top_in`: if there is a live word with finitely many letters, there are a letter `b` and a top word
  all of whose beginnings lie in `F b`.
* `one_iff`: one set `F` for all letters, finitely many letters: all runs end **iff** no top word has
  all its beginnings in `F`.
* `two_iff`: the same over two letters, for `F 0` alone.

The proof: at each last visit take the greatest rotation of the part that is copied. Either one
place is such a beginning infinitely often; then its tail is top. Or these places go to infinity;
then their tails fall, and their limit is top.
-/

namespace LogicUnity.FoothillTop
open Set LogicUnity.CrossRepo.RoadFootBack LogicUnity.FoothillLimit LogicUnity.FoothillLyndon

variable {A : Type*} [LinearOrder A] {F : A → List A → Prop}

/-- The greatest rotation of the copied part begins at `s`; its tail is greater than all tails that
begin after it up to `j'`, and one sees this up to `j'`. -/
theorem great {x : ℕ → A} {r j j' : ℕ} (h : Q F x r j j') : ∃ s, r ≤ s ∧ s ≤ j ∧
    ∀ k, s < k → k ≤ j' → ∃ n, k + n ≤ j' ∧ (∀ u < n, x (k + u) = x (s + u)) ∧
      x (k + n) < x (s + n) := by
  have hrj := h.rj
  have hjj := h.jj
  obtain ⟨d, hd⟩ : ∃ d, d = j - r + 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := by omega
  let z : ℕ → A := fun k => x (r + (k - r) % d)
  have zd : ∀ k, r ≤ k → z (k + d) = z k := fun k hk => by
    show x _ = x _
    rw [show k + d - r = k - r + d by omega, Nat.add_mod_right]
  have ag : ∀ k, r ≤ k → k < j' → x k = z k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro h1 h2
      by_cases c : k ≤ j
      · show x k = x _
        rw [Nat.mod_eq_of_lt (by omega)]; congr 1; omega
      · have := h.per k (by omega) h2
        rw [this, ← hd, ih _ (by omega) (by omega) (by omega), ← zd _ (by omega)]
        congr 1; omega
  have lw : x j' < z j' := by
    have h1 := h.low
    rw [← hd, ag (j' - d) (by omega) (by omega)] at h1
    have h2 := zd (j' - d) (by omega)
    rw [show j' - d + d = j' by omega] at h2
    rwa [h2]
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.Icc r j) (fun i => tl z i)
    ⟨r, by simpa using hrj⟩
  rw [Finset.mem_Icc] at hs
  have top : ∀ k, r ≤ k → tl z k ≤ tl z s := by
    intro k hk
    have h1 : (k - r) % d < d := Nat.mod_lt _ hd0
    have h2 : tl z k = tl z (r + (k - r) % d) := by
      unfold tl; congr 1; funext u
      show x _ = x _
      congr 2
      rw [show k + u - r = k - r + u by omega, show r + (k - r) % d + u - r = (k - r) % d + u by omega,
        Nat.mod_add_mod]
    rw [h2]
    exact hmax _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  refine ⟨s, hs.1, hs.2, fun k h1 h2 => ?_⟩
  have hk := top k (by omega)
  by_cases c : ∃ n, k + n < j' ∧ (∀ u < n, z (k + u) = z (s + u)) ∧ z (k + n) < z (s + n)
  · obtain ⟨n, c1, c2, c3⟩ := c
    refine ⟨n, c1.le, fun u hu => ?_, ?_⟩
    · rw [ag _ (by omega) (by omega), ag _ (by omega) (by omega), c2 u hu]
    · rw [ag _ (by omega) (by omega), ag _ (by omega) (by omega)]; exact c3
  · have eq : (∀ u < j' - k, z (k + u) = z (s + u)) ∧ z (k + (j' - k)) ≤ z (s + (j' - k)) := by
      rcases hk.lt_or_eq with q | q
      · obtain ⟨n, q1, q2⟩ := tl_lt.1 q
        have hn : j' ≤ k + n := by
          by_contra q3; exact c ⟨n, not_le.1 q3, q1, q2⟩
        refine ⟨fun u hu => q1 u (by omega), ?_⟩
        rcases (show j' - k ≤ n by omega).lt_or_eq with q3 | q3
        · exact (q1 _ q3).le
        · rw [q3]; exact q2.le
      · have : ∀ u, z (k + u) = z (s + u) := fun u => congrFun q u
        exact ⟨fun u _ => this u, (this _).le⟩
    refine ⟨j' - k, by omega, fun u hu => ?_, ?_⟩
    · rw [ag _ (by omega) (by omega), ag _ (by omega) (by omega), eq.1 u hu]
    · rw [ag (s + (j' - k)) (by omega) (by omega)]
      refine lt_of_lt_of_le ?_ eq.2
      rw [show k + (j' - k) = j' by omega]; exact lw

/-- **A live word yields a top word that may be copied.** -/
theorem top_in [WellFoundedLT A] (cl : ∀ b u v w, F b (u ++ v ++ w) → F b v) {x : ℕ → A}
    (fin : (range x).Finite) (h : Live F x) :
    ∃ (b : A) (y : ℕ → A), Top y ∧ range y ⊆ range x ∧ ∀ n, F b (fac y 0 n) := by
  obtain ⟨E0, ⟨j0, hj0⟩, hE⟩ := h
  choose! f f1 g g1 using hE
  have mem : ∀ m, f^[m] j0 ∈ E0 := fun m => by
    induction m with
    | zero => exact hj0
    | succ m ih => rw [Function.iterate_succ_apply']; exact f1 _ ih
  obtain ⟨e, r, H⟩ : ∃ e r : ℕ → ℕ, ∀ m, Q F x (r m) (e m) (e (m + 1)) :=
    ⟨fun m => f^[m] j0, fun m => g (f^[m] j0), fun m => by
      simpa only [Function.iterate_succ_apply'] using g1 _ (mem m)⟩
  have em : StrictMono e := strictMono_nat_of_lt_succ fun m => (H m).jj
  choose s s1 s2 C using fun m => great (H m)
  have sub : ∀ m k n, s m ≤ k → k + n ≤ e m → F (x (e m)) (fac x k (k + n)) := fun m k n h1 h2 => by
    have h3 := (H m).few
    rw [fac_split x ((s1 m).trans h1) (Nat.le_add_right k n) h2] at h3
    exact cl _ _ _ _ h3
  have beg : ∀ k n, fac x k (k + n) = fac (fun u => x (k + u)) 0 n := fun k n =>
    fac_congr (by omega) fun i _ => by simp
  have lt : ∀ m k, s m < k → k ≤ e (m + 1) → tl x k < tl x (s m) := fun m k h1 h2 => by
    obtain ⟨n, -, h3, h4⟩ := C m k h1 h2
    exact tl_lt.2 ⟨n, h3, h4⟩
  by_cases c : ∃ q, {m | s m ≤ q}.Infinite
  · -- one place is a beginning infinitely often
    obtain ⟨q, hq⟩ := c
    obtain ⟨v, hv⟩ : ∃ v, {m | s m = v}.Infinite := by
      by_contra h
      push Not at h
      exact hq (((finite_le_nat q).biUnion fun v _ => h v).subset fun m hm =>
        mem_biUnion (show s m ∈ {i | i ≤ q} from hm) rfl)
    obtain ⟨b, hb⟩ := pigeon hv (fun m => x (e m)) (fin.subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
    refine ⟨b, fun u => x (v + u), fun k hk => ?_, by rintro _ ⟨u, rfl⟩; exact ⟨_, rfl⟩, fun n => ?_⟩
    · obtain ⟨m, hm, h1⟩ := hv.exists_gt (v + k)
      have hm : s m = v := hm
      rw [tl_tl, tl_tl, Nat.add_zero, ← hm]
      exact lt m _ (by omega) (by have := em.le_apply (x := m + 1); omega)
    · obtain ⟨m, ⟨hm, h2⟩, h1⟩ := hb.exists_gt (v + n)
      have hm : s m = v := hm
      have h2 : x (e m) = b := h2
      have := sub m v n hm.le (by have := em.le_apply (x := m); omega)
      rwa [h2, beg] at this
  · -- the places go to infinity
    push Not at c
    have c : ∀ q, {m | s m ≤ q}.Finite := c
    have nxt : ∀ m, ∃ m' > m, (∀ i > m, s m' ≤ s i) ∧ ∀ i > m', s m' < s i := by
      intro m
      obtain ⟨v, ⟨i, hi, rfl⟩, mn⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ))
        {v | ∃ i > m, s i = v} ⟨_, m + 1, by omega, rfl⟩
      have mn : ∀ i' > m, s i ≤ s i' := fun i' h => not_lt.1 (mn _ ⟨i', h, rfl⟩)
      have fi : {i' | m < i' ∧ s i' = s i}.Finite := (c (s i)).subset fun i' h => h.2.le
      obtain ⟨M, ⟨hM, hM'⟩, mx⟩ := fi.exists_maximal ⟨i, hi, rfl⟩
      refine ⟨M, hM, fun i' h => hM' ▸ mn i' h, fun i' h => ?_⟩
      rw [hM']
      refine lt_of_le_of_ne (mn i' (lt_trans hM h)) fun q => ?_
      exact absurd (mx ⟨lt_trans hM h, q.symm⟩ (le_of_lt h)) (not_le.2 h)
    choose nx n1 n2 n3 using nxt
    let G : ℕ → ℕ := fun i => nx^[i + 1] 0
    have Gs : ∀ i, G (i + 1) = nx (G i) := fun i => Function.iterate_succ_apply' _ _ _
    have G1 : ∀ i, G i < G (i + 1) := fun i => by rw [Gs]; exact n1 _
    have G3 : ∀ i, ∀ m > G i, s (G i) < s m := fun i => by
      have : G i = nx (nx^[i] 0) := Function.iterate_succ_apply' _ _ _
      rw [this]; exact n3 _
    let v : ℕ → ℕ := fun i => s (G i)
    have v1 : ∀ i, v i < v (i + 1) := fun i => G3 i _ (G1 i)
    have v2 : ∀ i, v (i + 1) ≤ e (G i + 1) := fun i => by
      show s (G (i + 1)) ≤ _
      rw [Gs]; exact (n2 _ _ (Nat.lt_succ_self _)).trans (s2 _)
    choose l l1 l2 l3 using fun i => C (G i) (v (i + 1)) (v1 i) (v2 i)
    have l4 : ∀ i, v (i + 1) + l i ≤ e (G (i + 1)) := fun i =>
      (l1 i).trans (em.monotone (G1 i))
    obtain ⟨far, y, hy⟩ := limit (s := fun i u => x (v i + u)) (l := l) l2 l3
    have hy : ∀ I n, (∀ i ≥ I, n < l i) → ∀ i ≥ I, ∀ u ≤ n, x (v i + u) = y u := hy
    -- the tails from these places are greater than all later tails
    have T : ∀ i k, v i < k → tl x k < tl x (v i) := by
      intro i
      have : ∀ m ≥ G i, ∀ k, v i < k → k ≤ e (m + 1) → tl x k < tl x (v i) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact lt (G i)
        | succ m hm ih =>
          intro k h1 h2
          have h3 : v i < s (m + 1) := G3 i _ (by omega)
          rcases lt_trichotomy (s (m + 1)) k with q | q | q
          · exact (lt (m + 1) k q h2).trans (ih _ h3 (s2 _))
          · exact q ▸ ih _ h3 (s2 _)
          · exact ih _ h1 (q.le.trans (s2 _))
      intro k hk
      exact this (max (G i) k) (le_max_left _ _) k hk
        ((le_max_right (G i) k).trans ((Nat.le_succ _).trans em.le_apply))
    have yr : range y ⊆ range x := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨I, hI⟩ := far u
      exact ⟨v I + u, hy I u hI I le_rfl u le_rfl⟩
    obtain ⟨b, hb⟩ := pigeon (infinite_univ (α := ℕ)) (fun i => x (e (G (i + 1))))
      (fin.subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
    refine ⟨b, y, fun k hk => ?_, yr, fun n => ?_⟩
    · by_contra q
      have q : tl y 0 ≤ tl y k := not_lt.1 q
      rcases q.lt_or_eq with q | q
      · obtain ⟨n, h1, h2⟩ := tl_lt.1 q
        obtain ⟨I, hI⟩ := far (k + n)
        have a := hy I _ hI I le_rfl
        refine lt_asymm (T I (v I + k) (by omega)) (tl_lt.2 ⟨n, fun u hu => ?_, ?_⟩)
        · rw [a u (by omega), Nat.add_assoc, a (k + u) (by omega)]
          simpa using h1 u hu
        · rw [a n (by omega), Nat.add_assoc, a (k + n) le_rfl]
          simpa using h2
      · have per : ∀ u, y u = y (k + u) := fun u => by
          have := congrFun q u
          change y (0 + u) = y (k + u) at this
          rwa [Nat.zero_add] at this
        obtain ⟨I, hI⟩ := far k
        obtain ⟨i0, h0, h3, h4⟩ := last_min far I
        have hn := hI i0 h0
        -- up to `l i0` the tail from `v I` is `y`, there it is greater
        have a : ∀ u < l i0, x (v I + u) = y u := fun u hu =>
          hy I u (fun i hi => hu.trans_le (h3 i hi)) I le_rfl u le_rfl
        have fall : ∀ i, I ≤ i → i ≤ i0 → x (v i + l i0) ≤ x (v I + l i0) := by
          intro i hi
          induction i, hi using Nat.le_induction with
          | base => intro _; exact le_rfl
          | succ i hi im =>
            intro q
            refine le_trans ?_ (im (by omega))
            rcases (h3 i hi).lt_or_eq with w | w
            · exact (l2 i _ w).le
            · rw [w]; exact (l3 i).le
        have gr : y (l i0) < x (v I + l i0) := by
          have := hy (i0 + 1) (l i0) (fun i' hi' => h4 i' hi') (i0 + 1) le_rfl _ le_rfl
          rw [← this]
          exact (l3 i0).trans_le (fall i0 h0 le_rfl)
        refine lt_asymm (T I (v I + k) (by omega)) (tl_lt.2 ⟨l i0 - k, fun u hu => ?_, ?_⟩)
        · rw [a u (by omega), Nat.add_assoc, a (k + u) (by omega)]; exact per u
        · rw [a _ (by omega), per, Nat.add_assoc, show k + (l i0 - k) = l i0 by omega]; exact gr
    · obtain ⟨I, hI⟩ := far n
      obtain ⟨i, ⟨-, hi⟩, h1⟩ := hb.exists_gt I
      have hi : x (e (G (i + 1))) = b := hi
      have h2 := hI i h1.le
      have h3 := l4 i
      have := sub (G (i + 1)) (v (i + 1)) n le_rfl (by omega)
      rw [hi, beg] at this
      rwa [fac_congr (y := y) (r' := 0) (j' := n) rfl fun u hu => by
        simpa using hy I n hI (i + 1) (by omega) u (by omega)] at this

/-- **One set for all letters.** If `P` contains with a word all its parts, all runs end iff no top
word has all its beginnings in `P`. -/
theorem one_iff [Finite A] {P : List A → Prop} (cl : ∀ u v w, P (u ++ v ++ w) → P v) :
    WellFounded (Cp fun (_ : A) t => P t) ↔ ∀ y : ℕ → A, Top y → ∃ n, ¬ P (fac y 0 n) := by
  rw [wf_iff]
  refine ⟨fun h y hy => ?_, fun h x hx => ?_⟩
  · by_contra q
    push Not at q
    exact h y (live_of_top hy 0 (q 0) fun j _ _ => q j)
  · obtain ⟨-, y, h1, -, h2⟩ := top_in (fun _ u v w => cl u v w) (toFinite _) hx
    obtain ⟨n, hn⟩ := h y h1
    exact hn (h2 n)

/-- **Two letters.** Only `F 0` counts. -/
theorem two_iff {F : Bool → List Bool → Prop} (cl : ∀ u v w, F false (u ++ v ++ w) → F false v) :
    WellFounded (Cp F) ↔ ∀ y : ℕ → Bool, Top y → ∃ n, ¬ F false (fac y 0 n) := by
  refine ⟨fun h y hy => ?_, fun h => ?_⟩
  · by_contra q
    push Not at q
    exact two hy (fun j _ => q j) h
  · refine Subrelation.wf ?_ ((one_iff (P := F false) cl).2 h)
    intro w w' hw
    cases hw with
    | del _ a => exact .del _ a
    | cp h t a b n hb ht =>
      have : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd hb (by cases a <;> simp)
      subst this
      exact .cp h t a false n hb ht

end LogicUnity.FoothillTop

#print axioms LogicUnity.FoothillTop.top_in
#print axioms LogicUnity.FoothillTop.one_iff
#print axioms LogicUnity.FoothillTop.two_iff
