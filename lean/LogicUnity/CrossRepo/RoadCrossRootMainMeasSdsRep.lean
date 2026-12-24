import LogicUnity.CrossRepo.RoadCrossRootMainMeasSdsPat

/-!
# Least copies, occurrence and representation, with "same seed"

* `names_copyS`: with any increasing choice of seeds for the classes the names of a pattern are a copy. `names_leastS`: with the first seeds they are the least copy.
* `cop_charS`: the copies of a pattern are the choices of letters with its facts. `occ_seeds`: **a pattern occurs iff the world has at least `nS D` seeds.**
* `cps_typS`, `exists_patS`: every finite closed set is a copy of a pattern. `cps_ext`: of only one. `iso_iffS`: the same pattern iff isomorphic for the eight relations.
-/

namespace LogicUnity.CrossRepo.MainMeasSds
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasExp (codes mem_codes)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasPcl (px px_eq Tru Fu bs cr op cr_op G Mono G_nlt ptS ptS_finite Inc tup hs hs_inc hs_pts tup_range)
open LogicUnity.CrossRepo.MainMeasFrl

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

/-- A pattern that is the list of the facts of its names, if it has a copy somewhere, has the places of the facts where they should be. -/
theorem CPs.words {D : Dat} (P : CPs D) {z : Fin D.1 → (times r h).Iter J} [WellFoundedLT J] (H : CopS r h D z) :
    (∃ o, Pl D o) ∧ ∀ a < D.1, Wi (LpS D) (wd (fp D) a) := by
  obtain ⟨-, Q, ⟨t, -, K⟩, -⟩ := facts_of_copyS r h P.full P.wf P.2 H
  exact ⟨Q, fun a ha => (K a ha).2⟩

/-- **With an increasing choice of seeds for the classes the names are a copy.** -/
theorem names_copyS {D : Dat} (P : CPs D) {o : ℕ} (Q : Pl D o) (wi : ∀ a < D.1, Wi (LpS D) (wd (fp D) a)) {g : ℕ → WithBot J} (m : Mono g (nS D + 1)) (z : g 0 = ⊥) :
    CopS r h D fun a : Fin D.1 => ptx r h (gx (G g) (nmS D a)) := by
  intro f hf hc
  have hf' := hf
  rw [P.1] at hf'
  obtain ⟨⟨k, -⟩, e⟩ := mem_typS.mp hf'
  rw [E_nm _ hc.1, E_nm _ hc.2.1, E_nm _ hc.2.2] at e
  rw [rels_tss, e]
  simp only [nmS, MainMeasPcl.gx_sub]
  exact tss_sub (tS_alike Q m z) f.1.1 (wi _ hc.1) (wi _ hc.2.1) (wi _ hc.2.2)

/-- **With the first seeds they are the least copy**, if there is a copy. -/
theorem names_leastS [WellFoundedLT J] {D : Dat} (P : CPs D) {g0 : ℕ → WithBot J} (z0 : g0 0 = ⊥)
    (low : ∀ (g : ℕ → WithBot J) (R : ℕ), Mono g R → Mono g0 R ∧ ∀ k < R, g0 k ≤ g k) {x : Fin D.1 → (times r h).Iter J} (hx : CopS r h D x) :
    Mono g0 (nS D + 1) ∧ CopS r h D (fun a : Fin D.1 => ptx r h (gx (G g0) (nmS D a))) ∧
      ∀ y : Fin D.1 → (times r h).Iter J, CopS r h D y → (fun a : Fin D.1 => ptx r h (gx (G g0) (nmS D a))) ≤ y := by
  obtain ⟨⟨o, Q⟩, wi⟩ := P.words r h hx
  have go {y : Fin D.1 → (times r h).Iter J} (hy : CopS r h D y) := (facts_of_copyS r h P.full P.wf P.2 hy).2.2.2 z0 low
  have m0 := (go hx).1
  refine ⟨m0, names_copyS r h P Q wi m0 z0, fun y hy a => ?_⟩
  have := (go hy).2 a a.2
  rwa [px_eq r h y a.2] at this

/-- **The copies of a pattern are the choices of letters with its facts on letters.** -/
theorem cop_charS [WellFoundedLT J] {D : Dat} (P : CPs D) {x : Fin D.1 → (times r h).Iter J} (hx : CopS r h D x) (z : Fin D.1 → (times r h).Iter J) :
    CopS r h D z ↔ ∃ t : ℕ → Nm J, LS D t ∧ z = fun a : Fin D.1 => ptx r h (sub t (wd (fp D) a)) := by
  constructor
  · intro H
    obtain ⟨t, L, K⟩ := read_copy r h P.full P.2 H
    exact ⟨t, L, funext fun a => (px_eq r h z a.2).symm.trans (K a a.2).1⟩
  · rintro ⟨t, L, rfl⟩
    obtain ⟨t', L', K⟩ := read_copy r h P.full P.2 hx
    intro f hf hc
    have := hx f hf hc
    rw [← px_eq r h x hc.1, ← px_eq r h x hc.2.1, ← px_eq r h x hc.2.2, (K _ hc.1).1, (K _ hc.2.1).1, (K _ hc.2.2).1, rels_tss] at this
    rw [rels_tss, tss_sub (L.alike8 L') f.1.1 (K _ hc.1).2 (K _ hc.2.1).2 (K _ hc.2.2).2]; exact this

/-- There are n seeds. -/
def Sd (J : Type v) [LinearOrder J] (n : ℕ) : Prop := ∃ g : ℕ → WithBot J, g 0 = ⊥ ∧ Mono g (n + 1)

/-- This means that J is infinite or has at least n elements. -/
theorem sd_iff [WellFoundedLT J] (n : ℕ) : Sd J n ↔ Infinite J ∨ n ≤ Nat.card J := by
  classical
  constructor
  · rintro ⟨g, z, m⟩
    by_cases f : Infinite J
    · exact .inl f
    refine .inr ?_
    have := not_infinite_iff_finite.mp f
    have ex (k : Fin n) : ∃ j : J, g (k+1) = (j : WithBot J) := by
      have := m 0 (k+1) (Nat.succ_pos _) (Nat.succ_lt_succ k.2)
      exact (WithBot.ne_bot_iff_exists.mp (bot_le.trans_lt this).ne').imp fun _ e => e.symm
    choose e he using ex
    have ie : Function.Injective e := fun a b c => by
      have : g (a+1) = g (b+1) := by rw [he, he, c]
      exact Fin.ext (Nat.succ_injective ((m.inj (Nat.succ_lt_succ a.2) (Nat.succ_lt_succ b.2)).mp this))
    simpa using Nat.card_le_card_of_injective e ie
  · intro H
    obtain ⟨A, hA⟩ : ∃ A : Finset J, A.card = n := by
      rcases H with H | H
      · exact Infinite.exists_subset_card_eq J n
      · by_cases f : Finite J
        · have := Fintype.ofFinite J
          rw [Nat.card_eq_fintype_card] at H
          obtain ⟨A, -, e⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset J)) (n := n) (by rwa [Finset.card_univ])
          exact ⟨A, e⟩
        · have := not_finite_iff_infinite.mp f
          exact Infinite.exists_subset_card_eq J n
    let en := A.orderEmbOfFin hA
    refine ⟨fun k => if c : 0 < k ∧ k - 1 < n then (en ⟨k-1, c.2⟩ : WithBot J) else ⊥, dif_neg (by omega), fun a b l lb => ?_⟩
    have cb : 0 < b ∧ b - 1 < n := by omega
    simp only [dif_pos cb]
    split_ifs with ca
    · refine WithBot.coe_lt_coe.mpr (en.strictMono ?_)
      change a - 1 < b - 1
      omega
    · exact WithBot.bot_lt_coe _

end

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {J : Type v} {J' : Type w} [LinearOrder J] [LinearOrder J']

/-- **A pattern with a copy somewhere occurs exactly in the worlds with `nS D` seeds.** -/
theorem occ_seeds [WellFoundedLT J] [WellFoundedLT J'] {D : Dat} (P : CPs D) {x : Fin D.1 → (times r h).Iter J} (hx : CopS r h D x) :
    (∃ y : Fin D.1 → (times r' h').Iter J', CopS r' h' D y) ↔ Sd J' (nS D) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨g0, z0, low⟩ := MainMeasPcl.exists_low J'
    exact ⟨g0, z0, (names_leastS r' h' P z0 low hy).1⟩
  · rintro ⟨g, z, m⟩
    obtain ⟨⟨o, Q⟩, wi⟩ := P.words r h hx
    exact ⟨_, names_copyS r' h' P Q wi m z⟩

end

/-! ### Closed sets give patterns -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

theorem tup_copS (v : List (Tx J)) : CopS r h (typS v) (tup r h v) := (copS_typS r h v _).mpr fun c _ hc => by
  rw [px_eq r h _ hc.1, px_eq r h _ hc.2.1, px_eq r h _ hc.2.2]; exact rels_tss r h _ _ _ _

/-- The facts without "same seed" are the facts of `MainMeasFrl`, up to the order of the list. -/
theorem fp_typS (v : List (Tx J)) {c : Cd} (k : c.1 < 7) (hc : In v.length c) : Tru (fp (typS v)) c ↔ Tru (typF v) c := by
  rw [tru_fp (by omega), tru_typS (by omega) hc, tru_typF k hc]
  unfold tss; rw [if_neg (by omega)]

theorem sh_typS {v : List (Tx J)} (S : ShF (typF v)) : ShF (fp (typS v)) := by
  have T (k a b c : ℕ) (hk : k < 7) (ha : a < v.length) (hb : b < v.length) (hc : c < v.length) (q : Tru (typF v) (k, a, b, c)) : Tru (fp (typS v)) (k, a, b, c) :=
    (fp_typS v (c := (k, a, b, c)) hk ⟨ha, hb, hc⟩).mpr q
  obtain ⟨s0, ⟨a1, l1, s1⟩, ⟨a2, l2, s2, s2'⟩, ⟨a3, l3, s3⟩, s4⟩ := S
  refine ⟨fun a ha b l => T _ _ _ _ (by norm_num) (l.trans ha) ha (l.trans ha) (s0 a ha b l), ⟨a1, l1, T _ _ _ _ (by norm_num) l1 l1 l1 s1⟩,
    ⟨a2, l2, T _ _ _ _ (by norm_num) l2 l2 l2 s2, T _ _ _ _ (by norm_num) l2 l2 l2 s2'⟩, ⟨a3, l3, T _ _ _ _ (by norm_num) l3 l3 l3 s3⟩, fun a ha => ?_⟩
  have ha : a < v.length := ha
  rcases s4 a ha with t | t | t | ⟨b, hb, c, hc, t, t'⟩ | ⟨b, hb, c, hc, t, k1, k2, k3⟩
  · exact .inl (T _ _ _ _ (by norm_num) ha ha ha t)
  · exact .inr (.inl ⟨T _ _ _ _ (by norm_num) ha ha ha t.1, T _ _ _ _ (by norm_num) ha ha ha t.2⟩)
  · exact .inr (.inr (.inl ⟨T _ _ _ _ (by norm_num) ha ha ha t.1, T _ _ _ _ (by norm_num) ha ha ha t.2⟩))
  · have lb := hb.trans ha
    have lc := hc.trans ha
    exact .inr (.inr (.inr (.inl ⟨b, hb, c, hc, T _ _ _ _ (by norm_num) lb lc ha t, T _ _ _ _ (by norm_num) lc lc lc t'⟩)))
  · have lb := hb.trans ha
    have lc := hc.trans ha
    exact .inr (.inr (.inr (.inr ⟨b, hb, c, hc, T _ _ _ _ (by norm_num) lb lc ha t, T _ _ _ _ (by norm_num) lb lb lb k1, T _ _ _ _ (by norm_num) lc lc lc k2,
      T _ _ _ _ (by norm_num) lc lc lc k3⟩)))

/-- **The facts of a closed set form a pattern.** -/
theorem cps_typS [WellFoundedLT J] {v : List (Tx J)} (H : Inc v) (C : Cf r h (ptS r h v)) : CPs (typS v) := by
  have S := sh_typS (cpf_typF r h H C).2
  refine ⟨?_, S⟩
  obtain ⟨T, -⟩ := facts_of_copyS r h (typS_full v) (typS_wf v) S (tup_copS r h v)
  refine typS_eq (by simp [typS]) fun c k hc => ?_
  have hc' : In (typS v).1 c := hc
  rw [E_nm _ hc'.1, E_nm _ hc'.2.1, E_nm _ hc'.2.2, ← T c k hc']
  exact (tru_typS k hc).symm

/-- **The pattern of the least closed set around the points of v.** -/
def patS (v : List (Tx J)) : Dat := typS (hs (hulf v))

/-- S is a copy of D. -/
def IsS (D : Dat) (S : Set ((times r h).Iter J)) : Prop := ∃ z : Fin D.1 → (times r h).Iter J, CopS r h D z ∧ range z = S

theorem patS_cp [WellFoundedLT J] (v : List (Tx J)) : CPs (patS v) ∧ IsS r h (patS v) (ptS r h (hulf v)) :=
  ⟨cps_typS r h (hs_inc _) (by rw [hs_pts]; exact hulf_cf r h v), _, tup_copS r h _, (tup_range r h _).trans (hs_pts r h _)⟩

/-- **Every finite closed set is a copy of a pattern.** -/
theorem exists_patS [WellFoundedLT J] {S : Set ((times r h).Iter J)} (hS : S.Finite) (C : Cf r h S) : ∃ D, CPs D ∧ IsS r h D S := by
  obtain ⟨v, e, -, -, s, least⟩ := exists_hulf r h S hS
  have : ptS r h (hulf v) = S := Subset.antisymm (least S C Subset.rfl) s
  exact ⟨patS v, this ▸ patS_cp r h v⟩

/-- **A copy is a closed set, listed in increasing order.** -/
theorem copS_closed {D : Dat} (P : CPs D) {z : Fin D.1 → (times r h).Iter J} (H : CopS r h D z) : StrictMono z ∧ Cf r h (range z) :=
  copF_closed r h (fp_full P.full) P.2 (copS_fp r h H)

end

/-! ### One pattern for each closed set, and isomorphic sets -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {J : Type v} {J' : Type w} [LinearOrder J] [LinearOrder J']

/-- **The facts determine the pattern.** -/
theorem cps_ext {D D' : Dat} (P : CPs D) (P' : CPs D') {x : Fin D.1 → (times r h).Iter J} {y : Fin D'.1 → (times r' h').Iter J'} (hx : CopS r h D x) (hy : CopS r' h' D' y)
    (l : D.1 = D'.1) (H : ∀ c : Cd, c.1 < 8 → In D.1 c → (rels r h c.1 (px r h x c.2.1) (px r h x c.2.2.1) (px r h x c.2.2.2) ↔
      rels r' h' c.1 (px r' h' y c.2.1) (px r' h' y c.2.2.1) (px r' h' y c.2.2.2))) : D = D' := by
  have go {D : Dat} (P : CPs D) (c : Cd) (k : c.1 < 8) (hc : In D.1 c) : Tru D c ↔ tss c.1 (E ((List.range D.1).map (nmS D)) c.2.1)
      (E ((List.range D.1).map (nmS D)) c.2.2.1) (E ((List.range D.1).map (nmS D)) c.2.2.2) := by
    have : Tru D c ↔ Tru (typS ((List.range D.1).map (nmS D))) c := by rw [← P.1]
    rw [this]; exact tru_typS k (by simpa using hc)
  have : typS ((List.range D.1).map (nmS D)) = typS ((List.range D'.1).map (nmS D')) := typS_eq (by simp [l]) fun c k hc => by
    have hc : In D.1 c := by simpa using hc
    have hc' : In D'.1 c := l ▸ hc
    rw [← go P c k hc, ← go P' c k hc', copS_tru r h P.full hx c k hc, copS_tru r' h' P'.full hy c k hc']
    exact H c k hc
  exact P.1.trans (this.trans P'.1.symm)

/-- **Isomorphic sets**: there is a bijection that keeps the eight relations. -/
def IsoS (S : Set ((times r h).Iter J)) (S' : Set ((times r' h').Iter J')) : Prop :=
  ∃ f : S ≃ S', ∀ k < 8, ∀ p q t : S, rels r h k (p : (times r h).Iter J) (q : (times r h).Iter J) (t : (times r h).Iter J) ↔
    rels r' h' k (f p : (times r' h').Iter J') (f q : (times r' h').Iter J') (f t : (times r' h').Iter J')

/-- **Same pattern iff isomorphic**, for closed sets in any two worlds. -/
theorem iso_iffS {D D' : Dat} (P : CPs D) (P' : CPs D') {S : Set ((times r h).Iter J)} {S' : Set ((times r' h').Iter J')} (H : IsS r h D S) (H' : IsS r' h' D' S') :
    D = D' ↔ IsoS r h r' h' S S' := by
  obtain ⟨x, hx, rfl⟩ := H
  obtain ⟨y, hy, rfl⟩ := H'
  have mx := (copS_closed r h P hx).1
  have my := (copS_closed r' h' P' hy).1
  constructor
  · rintro rfl
    let ex := Equiv.ofInjective x mx.injective
    let ey := Equiv.ofInjective y my.injective
    refine ⟨ex.symm.trans ey, fun k l p q t => ?_⟩
    obtain ⟨a, rfl⟩ := ex.surjective p
    obtain ⟨b, rfl⟩ := ex.surjective q
    obtain ⟨c, rfl⟩ := ex.surjective t
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    have hc : In D.1 (k, a.1, b.1, c.1) := ⟨a.2, b.2, c.2⟩
    have h1 := copS_tru r h P.full hx _ l hc
    have h2 := copS_tru r' h' P.full hy _ l hc
    rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2] at h1
    rw [px_eq r' h' y hc.1, px_eq r' h' y hc.2.1, px_eq r' h' y hc.2.2] at h2
    exact h1.symm.trans h2
  · rintro ⟨f, hf⟩
    have l : D.1 = D'.1 := by
      have a := (Equiv.ofInjective x mx.injective).trans (f.trans (Equiv.ofInjective y my.injective).symm)
      simpa using Fintype.card_congr a
    obtain ⟨n, F⟩ := D
    obtain ⟨n', F'⟩ := D'
    simp only at l
    subst l
    let x' (a : Fin n) : range x := ⟨x a, a, rfl⟩
    have mf : StrictMono fun a => (f (x' a) : (times r' h').Iter J') := fun a b l => (hf 0 (by norm_num) (x' a) (x' b) (x' b)).mp (mx l)
    have e : (fun a => (f (x' a) : (times r' h').Iter J')) = y := by
      refine (mf.range_inj my).mp ?_
      ext p
      constructor
      · rintro ⟨a, rfl⟩; exact (f (x' a)).2
      · rintro hp
        obtain ⟨⟨_, a, rfl⟩, e⟩ := f.surjective ⟨p, hp⟩
        exact ⟨a, congrArg Subtype.val e⟩
    refine cps_ext r h r' h' P P' hx hy rfl fun c k hc => ?_
    rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2, px_eq r' h' y hc.1, px_eq r' h' y hc.2.1, px_eq r' h' y hc.2.2, ← e]
    exact hf c.1 k (x' ⟨_, hc.1⟩) (x' ⟨_, hc.2.1⟩) (x' ⟨_, hc.2.2⟩)

end

end LogicUnity.CrossRepo.MainMeasSds
