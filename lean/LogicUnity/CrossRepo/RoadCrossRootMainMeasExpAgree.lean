import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpLow

/-!
# Least copies along different index orders, and their form

* `least_agree`: the least copy along a well-order J has the names of the least copy along ω, with the k-th element of J for the seed k.
* `least_names`: for closed patterns one tuple of names gives the least copy along all well-orders that carry a copy.
* `exists_first`: every nonempty well-order has such an enumeration of its first elements.
* `greedy`: without the maps x ↦ x·ω^(ω^j) every tuple can be lowered to the places of `gr`: going up through the exponents, each one is the next
  possible one of its kind. `least_places`: so a least copy of a pattern without these maps uses only the exponents seed + j and j.
* `no_reach`: ω^ω lies in no least copy of such a pattern.
-/

namespace LogicUnity.CrossRepo.MainMeasExp
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_of_dec norm_dec val_norm val_inj Nm nf nf_idem nlt ren ltL_iff)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- The numbers j of the pattern lie in S. -/
def Within {n : ℕ} (S : ℕ → Prop) (P : List (Fx n × Bool)) : Prop := ∀ f ∈ P, f.1.In S

/-- Every pattern has a bound for its numbers j. -/
theorem exists_bound {n : ℕ} : ∀ P : List (Fx n × Bool), ∃ N, Within (· < N) P
  | [] => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | (f, b) :: P => by
    obtain ⟨N, hN⟩ := exists_bound P
    have up {f : Fx n} {N M : ℕ} (l : N ≤ M) (h : f.In (· < N)) : f.In (· < M) := by
      rcases f with f | a | ⟨j, a, b⟩
      · trivial
      · trivial
      · exact lt_of_lt_of_le (show j < N from h) l
    have one : ∃ M, f.In (· < M) := by
      rcases f with f | a | ⟨j, a, b⟩
      · exact ⟨0, trivial⟩
      · exact ⟨0, trivial⟩
      · exact ⟨j+1, Nat.lt_succ_self j⟩
    obtain ⟨M, hM⟩ := one
    refine ⟨max N M, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact up (le_max_right _ _) hM
    · exact up (le_max_left _ _) (hN g hg)

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J] {n : ℕ}

theorem nlt_ren {f : I → J} {B : I → Prop} (hf : ∀ i i', B i → B i' → i < i' → f i < f i') {a b : Nm I} (ha : ∀ i, a.1 = some i → B i)
    (hb : ∀ i, b.1 = some i → B i) : nlt (ren f a) (ren f b) = nlt a b := by
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b
  · rfl
  · rfl
  · rfl
  · have hi := ha i rfl
    have hj := hb j rfl
    rcases lt_trichotomy i j with c | rfl | c
    · simp [ren, nlt, c, hf i j hi hj c]
    · simp [ren, nlt]
    · simp [ren, nlt, c.ne', not_lt.mpr c.le, not_lt.mpr (hf j i hj hi c).le, (hf j i hj hi c).ne']

/-- **Renaming seeds keeps the order of points**, if it keeps the order of the seeds that occur. -/
theorem ren_lt {f : I → J} {B : I → Prop} (hf : ∀ i i', B i → B i' → i < i' → f i < f i') {L L' : Tm I}
    (hL : ∀ t ∈ L, ∀ i, t.1 = some i → B i) (hL' : ∀ t ∈ L', ∀ i, t.1 = some i → B i) :
    pt r' h' (L.map (ren f)) < pt r' h' (L'.map (ren f)) ↔ pt r h L < pt r h L' := by
  obtain ⟨s, g⟩ := fine_nonempty r h (supp (L ++ L'))
  obtain ⟨s', g'⟩ := fine_nonempty r' h' (supp ((L ++ L').map (ren f)))
  have o (t) (ht : t ∈ L ++ L') : Over (supp (L ++ L')) t := over_supp _ ht
  have o' (t) (ht : t ∈ L ++ L') : Over (supp ((L ++ L').map (ren f))) (ren f t) := over_supp _ (List.mem_map_of_mem ht)
  have b (t) (ht : t ∈ L ++ L') : ∀ i, t.1 = some i → B i := (List.mem_append.mp ht).elim (hL t) (hL' t)
  have a1 (t) (ht : t ∈ L) : t ∈ L ++ L' := List.mem_append_left _ ht
  have a2 (t) (ht : t ∈ L') : t ∈ L ++ L' := List.mem_append_right _ ht
  have im {K : Tm I} (hK : ∀ t ∈ K, t ∈ L ++ L') : ∀ t ∈ K.map (ren f), Over (supp ((L ++ L').map (ren f))) t := fun t ht => by
    obtain ⟨t0, h0, rfl⟩ := List.mem_map.mp ht; exact o' t0 (hK t0 h0)
  rw [lt_at r h g (fun t ht => o t (a1 t ht)) (fun t ht => o t (a2 t ht)), lt_at r' h' g' (im a1) (im a2),
    ev_sm h g (fun t ht => o t (a1 t ht)), ev_sm h g (fun t ht => o t (a2 t ht)), ev_sm h' g' (im a1), ev_sm h' g' (im a2), sm_map, sm_map]
  refine sm_same (P := fun t => t ∈ L ++ L') (fun t t' ht ht' => ?_) a1 a2
  rw [← ex_right h g t t' (o t ht) (o t' ht'), Function.comp, Function.comp, ← ex_right h' g' _ _ (o' t ht) (o' t' ht'),
    nlt_ren hf (b t ht) (b t' ht')]

/-- en lists the first elements of J in order, as far as J goes. -/
def First (en : ℕ → J) : Prop := ∀ A : Finset J, Enum en A

/-- **Every nonempty well-order has an enumeration of its first elements.** -/
theorem exists_first [WellFoundedLT J] [Nonempty J] : ∃ en : ℕ → J, First en := by
  classical
  -- the least element above the ones listed so far, if there is one
  let nx (k : ℕ) (e : (m : ℕ) → m < k → J) : J :=
    if hk : ∃ i, ∀ m (hm : m < k), e m hm < i then WellFounded.min (wellFounded_lt (α := J)) {i | ∀ m (hm : m < k), e m hm < i} hk
    else Classical.arbitrary J
  let en : ℕ → J := fun k => Nat.strongRec (motive := fun _ => J) nx k
  have eq (k) : en k = nx k fun m _ => en m := Nat.strongRec_eq nx k
  have good (k) (hk : ∃ i, ∀ m < k, en m < i) : (∀ m < k, en m < en k) ∧ ∀ i, (∀ m < k, en m < i) → en k ≤ i := by
    have hk' : ∃ i, ∀ m (hm : m < k), en m < i := hk
    have e : en k = WellFounded.min (wellFounded_lt (α := J)) {i | ∀ m (hm : m < k), en m < i} hk' := by
      rw [eq]; exact dif_pos hk'
    refine ⟨fun m hm => ?_, fun i hi => ?_⟩
    · have := WellFounded.min_mem (wellFounded_lt (α := J)) {i | ∀ m (hm : m < k), en m < i} hk'
      rw [e]; exact this m hm
    · have hi' : i ∈ {i | ∀ m (hm : m < k), en m < i} := hi
      rw [e]; exact not_lt.mp (WellFounded.not_lt_min (wellFounded_lt (α := J)) _ hi')
  refine ⟨en, fun A => ?_⟩
  -- the k-th element lies below every element of A with rank at least k
  have key : ∀ k, ∀ i ∈ A, k ≤ rk A i → en k ≤ i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi hk
      refine (good k ⟨i, ?_⟩).2 i ?_ <;>
      · intro m hm
        -- there is an element of A of rank m
        have : ∃ i' ∈ A, i' < i ∧ m ≤ rk A i' := by
          by_contra no
          push Not at no
          have sub : (A.filter (· < i)).card ≤ m := by
            have : Set.InjOn (rk A) (A.filter (· < i) : Finset J) := fun a ha b hb e => by
              have ha := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
              have hb := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
              rcases lt_trichotomy a b with c | c | c
              · exact absurd e (rk_lt ha c).ne
              · exact c
              · exact absurd e (rk_lt hb c).ne'
            have := Finset.card_le_card_of_injOn (t := Finset.range m) (rk A) (fun a ha => by
              have := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
              exact Finset.mem_coe.mpr (Finset.mem_range.mpr (no a this.1 this.2))) this
            rwa [Finset.card_range] at this
          have : rk A i ≤ m := sub
          omega
        obtain ⟨i', h1, h2, h3⟩ := this
        exact (ih m hm i' h1 h3).trans_lt h2
  refine ⟨fun i hi => key _ i hi le_rfl, fun k hk m hm => ?_⟩
  have : ∃ i ∈ A, k ≤ rk A i := by
    by_contra no
    push Not at no
    have : Set.InjOn (rk A) (A : Set J) := fun a ha b hb e => by
      rcases lt_trichotomy a b with c | c | c
      · exact absurd e (rk_lt ha c).ne
      · exact c
      · exact absurd e (rk_lt hb c).ne'
    have := Finset.card_le_card_of_injOn (t := Finset.range k) (rk A) (fun a ha =>
      Finset.mem_coe.mpr (Finset.mem_range.mpr (no a ha))) this
    rw [Finset.card_range] at this
    omega
  obtain ⟨i, hi, hk⟩ := this
  have up : ∀ m < k, en m < i := fun m hm => by
    refine lt_of_le_of_ne (key m i hi (by omega)) fun e => ?_
    -- otherwise m is at least the rank of i
    have : ∃ i' ∈ A, i' < i ∧ m ≤ rk A i' := by
      by_contra no
      push Not at no
      have inj : Set.InjOn (rk A) (A.filter (· < i) : Finset J) := fun a ha b hb e => by
        have ha := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
        have hb := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
        rcases lt_trichotomy a b with c | c | c
        · exact absurd e (rk_lt ha c).ne
        · exact c
        · exact absurd e (rk_lt hb c).ne'
      have := Finset.card_le_card_of_injOn (t := Finset.range m) (rk A) (fun a ha => by
        have := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (no a this.1 this.2))) inj
      rw [Finset.card_range] at this
      have : rk A i ≤ m := this
      omega
    obtain ⟨i', h1, h2, h3⟩ := this
    exact absurd (key m i' h1 h3) (not_le.mpr (e ▸ h2))
  exact (good k ⟨i, up⟩).1 m hm

theorem nmT_nrm {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (a : Fin n) : nrm (nmT T a) = nmT T a :=
  (nrm_iff _).mpr ⟨fun e he => by obtain ⟨x, hx, rfl, -⟩ := mem_nmT he; exact t.1 x hx, nmT_down t a⟩

/-- **The least copies along different orders agree**: if the names L give the least copy along ω, then the same names, with the first elements
of J for the seeds, give the least copy along J, as soon as there is a copy along J. -/
theorem least_agree {P : List (Fx n × Bool)} {L : Fin n → Tm ℕ} (m : IsLeast' r h P fun a => pt r h (L a)) {en : ℕ → J} (hen : First en)
    (ex : ∃ y : Fin n → (plus r' h').Iter J, Cop r' h' P y) : IsLeast' r' h' P fun a => pt r' h' ((nrm (L a)).map (ren en)) := by
  obtain ⟨N, hN⟩ := exists_bound P
  -- below a copy along J: a low copy along ω, which lies above the least one
  have low (y : Fin n → (plus r' h').Iter J) (hy : Cop r' h' P y) : ∃ (A : Finset J) (T' : List (Nm ℕ × (Fin n → ℕ))),
      (∀ a, ∀ t ∈ nmT T' a, ∀ i, t.1 = some i → i < A.card) ∧ (∀ a, pt r h (L a) ≤ pt r h (nmT T' a)) ∧
      ∀ a, pt r' h' ((nmT T' a).map (ren en)) ≤ y a := by
    obtain ⟨A, T', t, -, sd, al, le⟩ := lower r' h' N y
    refine ⟨A, T', fun a t ht => ?_, m.2 (ptT r h T') ?_, le en (hen A)⟩
    · obtain ⟨x, hx, rfl, -⟩ := mem_nmT ht; exact sd x hx
    · have al2 := (alk_ren r' h' r h t id fun _ _ _ _ l => l).2
      have : (T'.map fun x => (ren (id : ℕ → ℕ) x.1, x.2)) = T' := by
        conv_rhs => rw [← List.map_id T']
        refine List.map_congr_left fun x _ => ?_
        obtain ⟨⟨o, l⟩, v⟩ := x
        simp [ren]
      rw [this] at al2
      exact al2.copy (fun f _ => by rcases f with ⟨f | a | ⟨j, a, b⟩, c⟩ <;> trivial) (al.copy hN hy)
  have bound (y : Fin n → (plus r' h').Iter J) {A : Finset J} {T' : List (Nm ℕ × (Fin n → ℕ))}
      (h1 : ∀ a, ∀ t ∈ nmT T' a, ∀ i, t.1 = some i → i < A.card) (h2 : ∀ a, pt r h (L a) ≤ pt r h (nmT T' a)) :
      ∀ a, ∀ t ∈ nrm (L a), ∀ i, t.1 = some i → i < A.card := fun a => by
    refine (before_iff r h _ _).mp ?_
    rw [← (pt_eq_iff r h (L a) _).mpr (nrm_idem _).symm]
    exact (h2 a).trans_lt ((before_iff r h _ _).mpr (h1 a))
  constructor
  · obtain ⟨y, hy⟩ := ex
    obtain ⟨A, T', h1, h2, h3⟩ := low y hy
    have b := bound y h1 h2
    -- pull the names back to the seeds below |A|
    choose K hK using fun a => pull (m := A.card) (nrm (L a)) (b a)
    let q : Fin n → (plus r h).Iter (Fin A.card) := fun a => pt r h (K a)
    obtain ⟨T, t, eT⟩ := exists_table r h q
    have eK (a) : nrm (K a) = nmT T a := by rw [← nmT_nrm t a]; exact (pt_eq_iff r h _ _).mp (congrFun eT a)
    obtain ⟨t1, al1⟩ := alk_ren r h r h t (Fin.val : Fin A.card → ℕ) fun _ _ _ _ l => l
    obtain ⟨-, al2⟩ := alk_ren r h r' h' t (fun k : Fin A.card => en k) fun i _ j _ l => (hen A).2 j j.2 i l
    have e1 (a) : nrm (L a) = (nmT T a).map (ren Fin.val) := by
      have hv : StrictMono (Fin.val : Fin A.card → ℕ) := fun _ _ l => l
      have : pt r h (nrm (L a)) = pt r h ((nmT T a).map (ren Fin.val)) := by
        rw [← hK a, ← ext_name r h hv, ← ext_name r h hv, ← eK]
        exact congrArg _ ((pt_eq_iff r h _ _).mpr (nrm_idem _).symm)
      have := (pt_eq_iff r h _ _).mp this
      rw [nrm_idem, ← nmT_ren, nmT_nrm t1] at this
      rw [this, nmT_ren]
    have all : ∀ f ∈ P, f.1.In fun _ => True := fun f _ => by rcases f with ⟨f | a | ⟨j, a, b⟩, c⟩ <;> trivial
    have c1 : Cop r h P (ptT r h (T.map fun x => (ren Fin.val x.1, x.2))) := by
      have : (ptT r h (T.map fun x => (ren Fin.val x.1, x.2))) = fun a => pt r h (L a) := funext fun a => by
        rw [ptT, nmT_ren, ← e1]; exact (pt_eq_iff r h _ _).mpr (nrm_idem _)
      rw [this]; exact m.1
    have c2 := (al1.symm.trans al2).copy all c1
    have : (ptT r' h' (T.map fun x => (ren (fun k : Fin A.card => en k) x.1, x.2))) =
        fun a => pt r' h' ((nrm (L a)).map (ren en)) := funext fun a => by
      rw [ptT, nmT_ren, e1, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      obtain ⟨_ | i, l⟩ := t <;> rfl
    rw [← this]; exact c2
  · intro y hy a
    obtain ⟨A, T', h1, h2, h3⟩ := low y hy
    refine le_trans (not_lt.mp fun c => ?_) (h3 a)
    rw [ren_lt r h r' h' (B := (· < A.card)) (fun i i' _ hi' l => (hen A).2 i' hi' i l) (h1 a) (bound y h1 h2 a),
      ← (pt_eq_iff r h (L a) _).mpr (nrm_idem _).symm] at c
    exact absurd (h2 a) (not_le.mpr c)

end

/-! ### Least copies along ω, and along orders of every universe -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {n : ℕ}

/-- If any two copies along ω have a copy below both, there is a least one. -/
theorem least_of_meet {P : List (Fx n × Bool)} (M : ∀ x y : Fin n → (plus r h).Iter ℕ, Cop r h P x → Cop r h P y →
    ∃ z, Cop r h P z ∧ (∀ a, z a ≤ x a) ∧ ∀ a, z a ≤ y a) (ex : ∃ x : Fin n → (plus r h).Iter ℕ, Cop r h P x) :
    ∃ x : Fin n → (plus r h).Iter ℕ, IsLeast' r h P x := by
  obtain ⟨N, hN⟩ := exists_bound P
  obtain ⟨x, hx⟩ := ex
  obtain ⟨y, m, -⟩ := (minimal_finite' r h N (R := Cop r h P) fun _ _ al H => al.copy hN H).2.2 x hx
  refine ⟨y, m.1, fun z hz a => ?_⟩
  obtain ⟨w, hw, l1, l2⟩ := M y z m.1 hz
  rw [← m.2 w hw l1]; exact l2 a

/-- **A closed pattern with a copy along ω has a least one.** -/
theorem least_nat {P : List (Fx n × Bool)} (F : Full P) (ex : ∃ x : Fin n → (plus r h).Iter ℕ, Cop r h P x) :
    ∃ x : Fin n → (plus r h).Iter ℕ, IsLeast' r h P x :=
  least_of_meet r h (fun _ _ hx hy => by obtain ⟨z, h1, h2, h3, -⟩ := meet r h F hx hy; exact ⟨z, h1, h2, h3⟩) ex

theorem plain_nat {P : List (Fx n × Bool)} (hP : Plain' P) (ex : ∃ x : Fin n → (plus r h).Iter ℕ, Cop r h P x) :
    ∃ x : Fin n → (plus r h).Iter ℕ, IsLeast' r h P x :=
  least_of_meet r h (fun _ _ hx hy => ⟨_, cop_min r h hP hx hy, fun _ => min_le_left _ _, fun _ => min_le_right _ _⟩) ex

/-- **The least copy of a closed pattern, for all well-orders at once**: one tuple of names L, which gives the least copy along every well-order J
that carries a copy, with the first elements of J for the seeds. -/
theorem least_names {P : List (Fx n × Bool)} (F : Full P) (ex : ∃ x : Fin n → (plus r h).Iter ℕ, Cop r h P x) : ∃ L : Fin n → Tm ℕ,
    IsLeast' r h P (fun a => pt r h (L a)) ∧ ∀ {θ' : Cardinal.{u}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {J : Type w} [LinearOrder J]
      (en : ℕ → J), First en → (∃ y : Fin n → (plus r' h').Iter J, Cop r' h' P y) →
      IsLeast' r' h' P fun a => pt r' h' ((nrm (L a)).map (ren en)) := by
  obtain ⟨x, hx⟩ := least_nat r h F ex
  choose L hL using fun a => all_named r h (x a)
  have e : (fun a => pt r h (L a)) = x := funext hL
  refine ⟨L, e ▸ hx, ?_⟩
  intro θ' r' h' J _ en hen ex'
  exact least_agree r h r' h' (e ▸ hx) hen ex'

end

/-! ### The lowest exponents, without the maps -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {n : ℕ}

/-- **The lowest places keep all facts without the maps**, and lie below. -/
theorem greedy (x : Fin n → (plus r h).Iter ℕ) : ∃ T, Tab T ∧ x = ptT r h T ∧
    Alk r h r h (fun _ => False) x (ptT r h (tabOf (gr (fun e => kind e.1) T))) ∧
    ∀ a, ptT r h (tabOf (gr (fun e => kind e.1) T)) a ≤ x a := by
  obtain ⟨T, t, rfl⟩ := exists_table r h x
  refine ⟨T, t, rfl, ?_⟩
  obtain ⟨M, hM⟩ := (suppT T).exists_nat_subset_range
  obtain ⟨s, g⟩ := fine_nonempty r h (Finset.range (M+1))
  have subT : suppT T ⊆ Finset.range (M+1) := hM.trans (Finset.range_mono (by omega))
  have dT := t.dec h subT g
  obtain ⟨F, dG⟩ := gr_spec h g (fun e : Nm ℕ × (Fin n → ℕ) => kind e.1) T (fun y hy => over_T subT hy) (fun _ _ => .inl rfl) dT
  set G := gr (fun e : Nm ℕ × (Fin n → ℕ) => kind e.1) T
  -- the seeds that are used are below M + 1, because every new exponent lies below an old one
  have ov : ∀ y ∈ tabOf G, Over (Finset.range (M+1)) y.1 := fun y hy i hi => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨x, hx, -, -, -, b⟩ := forall₂_exists F z hz
    simp only [tm] at hi
    split_ifs at hi
    have := Option.some.inj hi
    exact Finset.mem_range.mpr (by omega)
  have tG : Tab (tabOf G) := by
    refine ⟨fun y hy => ?_, List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy l => ?_) dG)⟩
    · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; exact tm_nf _
    · exact (ex_right h g _ _ (ov _ (List.mem_map_of_mem hy)) (ov _ (List.mem_map_of_mem hx))).mpr l
  have runG (p) : run p 0 (tabOf G) = run p 0 T := by
    refine run_forall₂ p ?_ 0
    rw [tabOf, List.forall₂_map_left_iff]
    exact F.imp fun y x e => by rw [e.2.1]; exact alike_refl _
  have base := same_tab r h r h t tG (fun p => (runG p).symm) (fun a h1 x hx y hy h2 h3 => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨x3, hx3, -, e2, e3, -⟩ := forall₂_exists F z hz
    have h3 : z.2 a ≠ 0 := h3
    rw [e2] at h3
    obtain ⟨x0, -, -, un, -⟩ := (size_run (φ := ex s) a dT).2.1 h1
    change kind x.1 = kind (tm z.1)
    rw [e3, un x hx h2, un x3 hx3 h3])
  refine ⟨?_, fun a => ?_⟩
  · rintro (f | a | ⟨j, a, b⟩) hS
    · exact base f
    · change Ind r h _ ↔ Ind r h _
      rw [tab_ind r h t, tab_ind r h tG, runG]
    · exact absurd hS id
  · rw [ptT, ptT, ← not_lt, lt_at r h g (over_nmT subT a) (fun t ht => ?_), not_lt, ev_nmT h subT g]
    · have : ev s (nmT (tabOf G) a) = vl (ex s) (tabOf G) a := by
        rw [ev_sm h g, sm_nmT]
        intro t ht
        obtain ⟨y, hy, rfl, -⟩ := mem_nmT ht
        exact ov y hy
      rw [this]
      refine vl_forall₂ a ?_
      rw [tabOf, List.forall₂_map_left_iff]
      exact F.imp fun y x e => ⟨e.1, by rw [e.2.1]⟩
    · obtain ⟨y, hy, rfl, -⟩ := mem_nmT ht
      exact ov y hy

/-- **A least copy of a pattern without the maps uses only the exponents j and seed + j.** -/
theorem least_places {P : List (Fx n × Bool)} (hP : Within (fun _ => False) P) {x : Fin n → (plus r h).Iter ℕ} (m : IsLeast' r h P x) :
    ∃ G, Tab (tabOf G) ∧ x = ptT r h (tabOf G) := by
  obtain ⟨T, t, e, al, le⟩ := greedy r h x
  have : x = ptT r h (tabOf (gr (fun e => kind e.1) T)) := funext fun a => le_antisymm (m.2 _ (al.copy hP m.1) a) (le a)
  obtain ⟨M, hM⟩ := (suppT T).exists_nat_subset_range
  refine ⟨_, ⟨fun y hy => ?_, ?_⟩, this⟩
  · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; exact tm_nf _
  · obtain ⟨s, g⟩ := fine_nonempty r h (Finset.range (M+1))
    have subT : suppT T ⊆ Finset.range (M+1) := hM.trans (Finset.range_mono (by omega))
    obtain ⟨F, dG⟩ := gr_spec h g (fun e : Nm ℕ × (Fin n → ℕ) => kind e.1) T (fun y hy => over_T subT hy) (fun _ _ => .inl rfl)
      (t.dec h subT g)
    have ov : ∀ z ∈ gr (fun e : Nm ℕ × (Fin n → ℕ) => kind e.1) T, Over (Finset.range (M+1)) (tm z.1) := fun z hz i hi => by
      obtain ⟨x, hx, -, -, -, b⟩ := forall₂_exists F z hz
      simp only [tm] at hi
      split_ifs at hi
      have := Option.some.inj hi
      exact Finset.mem_range.mpr (by omega)
    exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy l => (ex_right h g _ _ (ov _ hy) (ov _ hx)).mpr l) dG)

/-- **ω^ω is in no least copy of a pattern without the maps**: order, sums, closed points, 1 and indecomposable points alone do not reach it. -/
theorem no_reach {P : List (Fx n × Bool)} (hP : Within (fun _ => False) P) {x : Fin n → (plus r h).Iter ℕ} (m : IsLeast' r h P x)
    (a : Fin n) : x a ≠ pt r h [(none, [1])] := by
  obtain ⟨G, tG, rfl⟩ := least_places r h hP m
  intro e
  obtain ⟨h1, H⟩ := (tab_term r h tG a (e := (none, [1])) rfl).mp e
  obtain ⟨s, g⟩ := fine_nonempty r h (suppT (tabOf G))
  obtain ⟨y, hy, h2, -, -⟩ := (size_run (φ := ex s) a (tG.dec h (Finset.Subset.refl _) g)).2.1 h1
  have := H y hy h2
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
  have c : List.replicate z.1.2 0 = [1] := congrArg Prod.snd this
  have : (1 : ℕ) ∈ List.replicate z.1.2 0 := by rw [c]; exact List.mem_singleton_self 1
  exact absurd (List.eq_of_mem_replicate this) (by omega)

end

end LogicUnity.CrossRepo.MainMeasExp
