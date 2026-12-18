import LogicUnity.CrossRepo.ImageInvarianceInitial

/-! Core points of the image system with completion.

`CoreI a`: every finite set of points has a copy below `a` that fixes its points below `a` and
has exactly the same facts of the largest image system.

In a well-order whose countable subsets are bounded (`Reg`):
* `reflect`: every finite set has such a copy among the points with countably many
  predecessors, fixing any given countable initial segment;
* `exists_core`: there is a core point with countably many predecessors, hence a least core
  point, and it has countably many predecessors (`exists_least_core`);
* `cert_below`: a certificate of a pattern has a copy below every core point. -/

namespace LogicUnity.CrossRepo.ImageCore

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ImageInvariance

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

local notation "Fct" => SubtleOmega.Fact

/-- `h` copies the finite set `F` with the same facts, fixing its points below `a`. -/
def Copy (a : Ω) (F : Finset Ω) (h : Ω → Ω) : Prop :=
  (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧ (∀ p ∈ F, p < a → h p = p) ∧
    ∀ ys m, (∀ y ∈ ys, y ∈ F) → (Fct ys m ↔ Fct (ys.map h) m)

/-- A core point of the image system. -/
def CoreI (a : Ω) : Prop := ∀ F : Finset Ω, ∃ h, Copy a F h ∧ ∀ p ∈ F, h p < a

/-- Countable sets are bounded. -/
def Reg (Ω : Type u) [LinearOrder Ω] : Prop :=
  ∀ S : Set Ω, S.Countable → ∃ b, ∀ x ∈ S, x < b

theorem reg_nomax (reg : Reg Ω) (a : Ω) : ∃ b, a < b := by
  obtain ⟨b, hb⟩ := reg {a} (Set.countable_singleton a)
  exact ⟨b, hb a rfl⟩

/-! ### The collapse of a subset onto an initial segment -/

section Collapse

variable (B : Set Ω)

open Classical in
/-- The collapse: each point goes to the least point above the images of the earlier ones. -/
noncomputable def col : B → Ω :=
  wellFounded_lt.fix fun b rec =>
    if h : ∃ x, ∀ b' (hb : b' < b), rec b' hb < x then
      wellFounded_lt.min {x | ∀ b' (hb : b' < b), rec b' hb < x} h
    else b.1

open Classical in
theorem col_eq (b : B) : col B b =
    if h : ∃ x, ∀ b' : B, b' < b → col B b' < x then
      wellFounded_lt.min {x | ∀ b' : B, b' < b → col B b' < x} h
    else b.1 :=
  WellFounded.fix_eq _ _ b

theorem col_le (b : B) : col B b ≤ b.1 := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have hex : ∃ x, ∀ b' : B, b' < b → col B b' < x :=
      ⟨b.1, fun b' hb => (ih b' hb).trans_lt hb⟩
    rw [col_eq, dif_pos hex]
    exact WellFounded.min_le wellFounded_lt
      (show b.1 ∈ {x | ∀ b' : B, b' < b → col B b' < x} from fun b' hb => (ih b' hb).trans_lt hb)

theorem col_hex (b : B) : ∃ x, ∀ b' : B, b' < b → col B b' < x :=
  ⟨b.1, fun b' hb => (col_le B b').trans_lt hb⟩

theorem col_spec (b : B) :
    col B b = wellFounded_lt.min {x | ∀ b' : B, b' < b → col B b' < x} (col_hex B b) := by
  rw [col_eq, dif_pos (col_hex B b)]

theorem col_lt {b' b : B} (h : b' < b) : col B b' < col B b := by
  have m := wellFounded_lt.min_mem {x | ∀ b' : B, b' < b → col B b' < x} (col_hex B b)
  rw [← col_spec] at m
  exact m b' h

theorem col_mono : StrictMono (col B) := fun _ _ h => col_lt B h

theorem col_init (b : B) (p : Ω) (h : p < col B b) : p ∈ Set.range (col B) := by
  induction b using WellFoundedLT.induction generalizing p with
  | ind b ih =>
    have nm : p ∉ {x | ∀ b' : B, b' < b → col B b' < x} := by
      intro hp
      have := wellFounded_lt.not_lt_min {x | ∀ b' : B, b' < b → col B b' < x} hp
      rw [← col_spec] at this
      exact this h
    simp only [Set.mem_setOf_eq, not_forall, not_lt] at nm
    obtain ⟨b', hb, le⟩ := nm
    rcases le.lt_or_eq with lt | eq
    · exact ih b' hb p lt
    · exact ⟨b', eq.symm⟩

theorem col_fix {a : Ω} (sub : Set.Iio a ⊆ B) (b : B) (hb : b.1 < a) : col B b = b.1 := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    refine le_antisymm (col_le B b) (le_of_not_gt fun lt => ?_)
    let b'' : B := ⟨col B b, sub (lt.trans hb)⟩
    have l2 : b'' < b := lt
    have e : col B b'' = col B b := ih b'' l2 (lt.trans hb)
    exact (col_lt B l2).ne e

end Collapse

/-- **Every finite set has a copy among the points with countably many predecessors**,
fixing a given countable initial segment. -/
theorem reflect (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) (F : Finset Ω) :
    ∃ h, Copy a F h ∧ ∀ p ∈ F, (Set.Iio (h p)).Countable := by
  classical
  obtain ⟨B, AB, Bc, cl, nm⟩ := hull_closed (Λ := Ω) (A := Set.Iio a ∪ ↑F)
    (ca.union F.countable_toSet)
  have subA : Set.Iio a ⊆ B := fun x hx => AB (Or.inl hx)
  have subF : ∀ p ∈ F, p ∈ B := fun p hp => AB (Or.inr hp)
  have Bnm : ∀ b : B, ∃ b' : B, b < b' := fun b => by
    obtain ⟨y, hy, lt⟩ := nm b.1 b.2 (reg_nomax reg b.1)
    exact ⟨⟨y, hy⟩, lt⟩
  let h : Ω → Ω := fun p => if hp : p ∈ B then col B ⟨p, hp⟩ else p
  have hp' : ∀ p (hp : p ∈ B), h p = col B ⟨p, hp⟩ := fun p hp => dif_pos hp
  have rc : (Set.range (col B)).Countable := by
    haveI := Bc.to_subtype
    exact Set.countable_range _
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    rw [hp' p (subF p hp), hp' q (subF q hq)]
    exact col_lt B pq
  · intro p hp pa
    rw [hp' p (subF p hp)]
    exact col_fix B subA _ pa
  · intro ys m sub
    obtain ⟨ysB, e⟩ := lift_list ys fun y hy => subF y (sub y hy)
    have e2 : ys.map h = ysB.map (col B) := by
      rw [← e, List.map_map]
      exact List.map_congr_left fun b _ => hp' b.1 b.2
    rw [e2, ← e, ← hull_fact cl ysB m]
    exact fact_initial (col_mono B) (col_init B) Bnm ysB m
  · intro p hp
    rw [hp' p (subF p hp)]
    exact rc.mono fun x hx => col_init B _ x hx

/-! ### Types of finite sets over an initial segment -/

open Classical in
/-- The facts of one list at the steps `0, …, n`. -/
noncomputable def row (n : ℕ) (s : List Ω) : List Bool :=
  (List.range (n + 1)).map fun m => decide (Fct s m)

open Classical in
theorem row_get {n m : ℕ} (hm : m ≤ n) (s : List Ω) :
    (row n s)[m]? = some (decide (Fct s m)) := by
  rw [row, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hm)]
  rfl

/-- The facts of all sublists. -/
noncomputable def bitsOf (n : ℕ) (L : List Ω) : List (List Bool) := L.sublists.map (row n)

theorem bitsOf_get (n : ℕ) (L : List Ω) {j : ℕ} (hj : j < L.sublists.length) :
    (bitsOf n L)[j]? = some (row n L.sublists[j]) := by
  rw [bitsOf, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

/-- The type of a finite set over the points below `a`: its size, its points below `a`, and
which of its sublists are facts. -/
noncomputable def tau (a : Ω) (F : Finset Ω) : ℕ × List Ω × List (List Bool) :=
  ((F.sort (· ≤ ·)).length, (F.sort (· ≤ ·)).takeWhile (fun x => decide (x < a)),
    bitsOf (F.sort (· ≤ ·)).length (F.sort (· ≤ ·)))

theorem mem_takeWhile_of_sorted {a : Ω} : ∀ {L : List Ω}, L.Pairwise (· < ·) → ∀ p ∈ L, p < a →
    p ∈ L.takeWhile (fun x => decide (x < a))
  | [], _, p, hp, _ => by simp at hp
  | x :: L, pw, p, hp, pa => by
    have hx : x < a := by
      rcases List.mem_cons.mp hp with rfl | h
      · exact pa
      · exact ((List.pairwise_cons.mp pw).1 p h).trans pa
    rw [List.takeWhile_cons_of_pos (by simpa using hx)]
    rcases List.mem_cons.mp hp with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_takeWhile_of_sorted (List.pairwise_cons.mp pw).2 p h pa)

/-- **Two finite sets of the same type are copies of each other.** -/
theorem tau_copy {a : Ω} {F F' : Finset Ω} (h : tau a F' = tau a F) :
    ∃ σ : Ω → Ω, Copy a F' σ ∧ ∀ p ∈ F', σ p ∈ F := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = F.sort (· ≤ ·) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L', L' = F'.sort (· ≤ ·) := ⟨_, rfl⟩
  have hlen : L'.length = L.length := by rw [hL, hL']; exact congrArg Prod.fst h
  have htw : L'.takeWhile (fun x => decide (x < a)) = L.takeWhile (fun x => decide (x < a)) := by
    rw [hL, hL']; exact congrArg (fun t => t.2.1) h
  have hbits : bitsOf L.length L' = bitsOf L.length L := by
    have hb : bitsOf L'.length L' = bitsOf L.length L := by
      rw [hL, hL']; exact congrArg (fun t => t.2.2) h
    rw [hlen] at hb
    exact hb
  have pw : L.Pairwise (· < ·) := by rw [hL]; exact (F.sortedLT_sort).pairwise
  have pw' : L'.Pairwise (· < ·) := by rw [hL']; exact (F'.sortedLT_sort).pairwise
  have mem : ∀ p, p ∈ L ↔ p ∈ F := fun p => by rw [hL]; exact Finset.mem_sort _
  have mem' : ∀ p, p ∈ L' ↔ p ∈ F' := fun p => by rw [hL']; exact Finset.mem_sort _
  have st : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] :=
    fun i j hi hj => List.pairwise_iff_getElem.mp pw i j hi hj
  have st' : ∀ i j (hi : i < L'.length) (hj : j < L'.length), i < j → L'[i] < L'[j] :=
    fun i j hi hj => List.pairwise_iff_getElem.mp pw' i j hi hj
  let ix : Ω → ℕ := fun p => L'.idxOf p
  have ixlt : ∀ p ∈ F', ix p < L'.length := fun p hp =>
    List.idxOf_lt_length_of_mem ((mem' p).mpr hp)
  have getix : ∀ p (hp : p ∈ F'), L'[ix p]'(ixlt p hp) = p := fun p hp =>
    List.getElem_idxOf (ixlt p hp)
  have inj_idx : ∀ i (hi : i < L'.length), ix L'[i] = i := by
    intro i hi
    have hm : L'[i] ∈ F' := (mem' _).mp (List.getElem_mem hi)
    have e := getix _ hm
    rcases lt_trichotomy (ix L'[i]) i with l | l | l
    · have key := st' _ _ (ixlt _ hm) hi l
      rw [e] at key
      exact absurd key (lt_irrefl _)
    · exact l
    · have key := st' _ _ hi (ixlt _ hm) l
      rw [e] at key
      exact absurd key (lt_irrefl _)
  let σ : Ω → Ω := fun p => L.getD (ix p) p
  have σat : ∀ p (hp : p ∈ F'), σ p = L[ix p]'(hlen ▸ ixlt p hp) := fun p hp =>
    List.getD_eq_getElem _ _ _
  have σL : ∀ i (hi : i < L'.length), σ L'[i] = L[i]'(hlen ▸ hi) := by
    intro i hi
    have hm : L'[i] ∈ F' := (mem' _).mp (List.getElem_mem hi)
    rw [σat _ hm]
    congr 1
    exact inj_idx i hi
  have mapσ : L'.map σ = L := by
    apply List.ext_getElem (by rw [List.length_map, hlen])
    intro i h1 h2
    rw [List.getElem_map]
    exact σL i (by simpa using h1)
  have σmem : ∀ p ∈ F', σ p ∈ F := fun p hp => by
    rw [σat p hp]
    exact (mem _).mp (List.getElem_mem _)
  have ixmono : ∀ p ∈ F', ∀ q ∈ F', p < q → ix p < ix q := by
    intro p hp q hq pq
    by_contra no
    rcases (not_lt.mp no).lt_or_eq with l | l
    · have := st' _ _ (ixlt q hq) (ixlt p hp) l
      rw [getix q hq, getix p hp] at this
      exact lt_asymm pq this
    · have e1 := getix p hp
      have e2 := getix q hq
      have : p = q := by rw [← e1, ← e2]; congr 1; exact l.symm
      exact pq.ne this
  have σmono : ∀ p ∈ F', ∀ q ∈ F', p < q → σ p < σ q := by
    intro p hp q hq pq
    rw [σat p hp, σat q hq]
    exact st _ _ _ _ (ixmono p hp q hq pq)
  have σrefl : ∀ p ∈ F', ∀ q ∈ F', σ p < σ q → p < q := by
    intro p hp q hq l
    rcases lt_trichotomy p q with c | c | c
    · exact c
    · rw [c] at l; exact absurd l (lt_irrefl _)
    · exact absurd l (lt_asymm (σmono q hq p hp c))
  have σfix : ∀ p ∈ F', p < a → σ p = p := by
    intro p hp pa
    have m1 := mem_takeWhile_of_sorted pw' p ((mem' p).mpr hp) pa
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp m1
    obtain ⟨t', ht'⟩ := List.takeWhile_prefix (l := L') (fun x => decide (x < a))
    obtain ⟨t, ht⟩ := List.takeWhile_prefix (l := L) (fun x => decide (x < a))
    have e1 : L'[i]? = some p := by
      rw [← ht', List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hpi]
    have hi2 : i < (L.takeWhile fun x => decide (x < a)).length := by rw [← htw]; exact hi
    have e2 : L[i]? = some p := by
      rw [← ht, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2]
      congr 1
      rw [← hpi]
      exact (List.getElem_of_eq htw hi).symm
    obtain ⟨h1, g1⟩ := List.getElem?_eq_some_iff.mp e1
    obtain ⟨h2, g2⟩ := List.getElem?_eq_some_iff.mp e2
    have := σL i h1
    rw [g1] at this
    rw [this]
    exact g2
  have S : ∀ s, List.Sublist s L' → ∀ m, (Fct s m ↔ Fct (s.map σ) m) := by
    intro s hs m
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_sublists.mpr hs)
    have eqs : L.sublists = (L'.sublists).map (List.map σ) := by
      rw [← List.sublists_map, mapσ]
    have hj2 : j < L.sublists.length := by rw [eqs, List.length_map]; exact hj
    have es : L.sublists[j] = (L'.sublists[j]).map σ := by
      rw [List.getElem_of_eq eqs hj2, List.getElem_map]
    rw [← es]
    by_cases hm : m ≤ L.length
    · have b1 : some (row L.length L'.sublists[j]) = some (row L.length L.sublists[j]) := by
        rw [← bitsOf_get L.length L' hj, ← bitsOf_get L.length L hj2, hbits]
      have b2 := congrArg (fun r => r[m]?) (Option.some.inj b1)
      simp only [row_get hm] at b2
      exact decide_eq_decide.mp (Option.some.inj b2)
    · have big : L.length < m := not_le.mp hm
      constructor
      · intro f
        have := (fact_shape f).2.2
        have le : (L'.sublists[j]).length ≤ L'.length := hs.length_le
        omega
      · intro f
        have := (fact_shape f).2.2
        have le : (L.sublists[j]).length ≤ L.length :=
          (List.mem_sublists.mp (List.getElem_mem hj2)).length_le
        omega
  have subl : ∀ ys : List Ω, (∀ y ∈ ys, y ∈ F') → ys.Pairwise (· < ·) → List.Sublist ys L' := by
    intro ys sub pwy
    exact List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset (pwy.imp ne_of_lt) fun y hy => (mem' y).mpr (sub y hy)) pwy pw'
  refine ⟨σ, ⟨σmono, σfix, fun ys m sub => ⟨fun f => ?_, fun f => ?_⟩⟩, σmem⟩
  · exact (S ys (subl ys sub (fact_shape f).1) m).mp f
  · have pwm := (fact_shape f).1
    rw [List.pairwise_map] at pwm
    have pwy : ys.Pairwise (· < ·) :=
      pwm.imp_of_mem fun {p q} hp hq l => σrefl p (sub p hp) q (sub q hq) l
    exact (S ys (subl ys sub pwy) m).mpr f

theorem tau_countable {a : Ω} (ca : (Set.Iio a).Countable) : (Set.range (tau a)).Countable := by
  haveI := ca.to_subtype
  have sub : Set.range (tau a) ⊆ Set.range
      (fun t : ℕ × List (Set.Iio a) × List (List Bool) => (t.1, t.2.1.map Subtype.val, t.2.2)) := by
    rintro _ ⟨F, rfl⟩
    obtain ⟨P, hP⟩ := lift_list (p := fun x => x ∈ Set.Iio a)
      ((F.sort (· ≤ ·)).takeWhile fun x => decide (x < a))
      (fun x hx => by simpa using List.mem_takeWhile_imp hx)
    exact ⟨((F.sort (· ≤ ·)).length, P, bitsOf (F.sort (· ≤ ·)).length (F.sort (· ≤ ·))), by
      simp only [hP, tau]⟩
  exact (Set.countable_range _).mono sub

theorem Copy.comp {a : Ω} {F G : Finset Ω} {σ h : Ω → Ω} (cs : Copy a F σ)
    (into : ∀ p ∈ F, σ p ∈ G) (ch : Copy a G h) : Copy a F (h ∘ σ) := by
  refine ⟨fun p hp q hq pq => ch.1 _ (into p hp) _ (into q hq) (cs.1 p hp q hq pq),
    fun p hp pa => ?_, fun ys m sub => ?_⟩
  · have e := cs.2.1 p hp pa
    have m := into p hp
    rw [e] at m
    change h (σ p) = p
    rw [e]
    exact ch.2.1 p m pa
  · rw [cs.2.2 ys m sub, ch.2.2 (ys.map σ) m (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact into z (sub z hz)), List.map_map]

/-- A least strict upper bound of a countable set of points with countably many
predecessors has countably many predecessors. -/
theorem exists_bound (reg : Reg Ω) {S : Set Ω} (cS : S.Countable)
    (hS : ∀ x ∈ S, (Set.Iio x).Countable) :
    ∃ b, (∀ x ∈ S, x < b) ∧ (Set.Iio b).Countable ∧ ∀ y < b, ∃ x ∈ S, y ≤ x := by
  let U : Set Ω := {b | ∀ x ∈ S, x < b}
  have ne : U.Nonempty := reg S cS
  have least : ∀ y < wellFounded_lt.min U ne, ∃ x ∈ S, y ≤ x := by
    intro y hy
    have nu : y ∉ U := fun hU => wellFounded_lt.not_lt_min U hU hy
    simp only [U, Set.mem_setOf_eq, not_forall, not_lt] at nu
    obtain ⟨x, hx, le⟩ := nu
    exact ⟨x, hx, le⟩
  refine ⟨wellFounded_lt.min U ne, wellFounded_lt.min_mem U ne, ?_, least⟩
  have cover : Set.Iio (wellFounded_lt.min U ne) ⊆ ⋃ x ∈ S, Set.Iic x := by
    intro y hy
    obtain ⟨x, hx, le⟩ := least y hy
    exact Set.mem_biUnion hx le
  refine (Set.Countable.biUnion cS fun x hx => ?_).mono cover
  have e : Set.Iic x = Set.Iio x ∪ {x} := by
    ext y
    simp [le_iff_lt_or_eq]
  rw [e]
  exact (hS x hx).union (Set.countable_singleton x)

/-- **One step.** Above a point with countably many predecessors there is another one below
which every finite set has a copy fixing the points below the first. -/
theorem step (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    ∃ b, a < b ∧ (Set.Iio b).Countable ∧
      ∀ F : Finset Ω, ∃ h, Copy a F h ∧ ∀ p ∈ F, h p < b := by
  classical
  have rep : ∀ t : Set.range (tau a), ∃ F, tau a F = t.1 := fun t => t.2
  choose G hG using rep
  have rf : ∀ t : Set.range (tau a), ∃ h, Copy a (G t) h ∧
      ∀ p ∈ G t, (Set.Iio (h p)).Countable := fun t => reflect reg ca (G t)
  choose H hH using rf
  let S : Set Ω := {a} ∪ ⋃ t : Set.range (tau a), (H t) '' (G t : Set Ω)
  have cS : S.Countable := by
    haveI := (tau_countable ca).to_subtype
    exact (Set.countable_singleton a).union
      (Set.countable_iUnion fun t => ((G t).countable_toSet).image _)
  have hS : ∀ x ∈ S, (Set.Iio x).Countable := by
    rintro x (hx | hx)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact ca
    · obtain ⟨t, p, hp, rfl⟩ := Set.mem_iUnion.mp hx
      exact (hH t).2 p hp
  obtain ⟨b, hb, cb, -⟩ := exists_bound reg cS hS
  refine ⟨b, hb a (Or.inl rfl), cb, fun F => ?_⟩
  let t : Set.range (tau a) := ⟨tau a F, F, rfl⟩
  obtain ⟨σ, cσ, into⟩ := tau_copy (F := G t) (F' := F) (hG t).symm
  exact ⟨H t ∘ σ, cσ.comp into (hH t).1, fun p hp =>
    hb _ (Or.inr (Set.mem_iUnion.mpr ⟨t, σ p, into p hp, rfl⟩))⟩

/-- **A core point with countably many predecessors exists.** -/
theorem exists_core (reg : Reg Ω) : ∃ c : Ω, CoreI c ∧ (Set.Iio c).Countable := by
  classical
  obtain ⟨z, -⟩ := reg ∅ Set.countable_empty
  let a₀ : Ω := wellFounded_lt.min Set.univ ⟨z, trivial⟩
  have c₀ : (Set.Iio a₀).Countable := by
    have e : Set.Iio a₀ = ∅ := by
      ext y
      simp only [Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
      exact wellFounded_lt.not_lt_min Set.univ (Set.mem_univ y)
    rw [e]
    exact Set.countable_empty
  let A : ℕ → {a : Ω // (Set.Iio a).Countable} := fun n =>
    Nat.rec ⟨a₀, c₀⟩ (fun _ a => ⟨(step reg a.2).choose, (step reg a.2).choose_spec.2.1⟩) n
  have Alt : ∀ n, (A n).1 < (A (n + 1)).1 := fun n => (step reg (A n).2).choose_spec.1
  have Acopy : ∀ n (F : Finset Ω), ∃ h, Copy (A n).1 F h ∧ ∀ p ∈ F, h p < (A (n + 1)).1 :=
    fun n => (step reg (A n).2).choose_spec.2.2
  have Amono : StrictMono fun n => (A n).1 := strictMono_nat_of_lt_succ Alt
  obtain ⟨c, hc, cc, least⟩ := exists_bound reg (Set.countable_range fun n => (A n).1)
    (by rintro x ⟨n, rfl⟩; exact (A n).2)
  refine ⟨c, fun F => ?_, cc⟩
  have bound : ∃ N, ∀ p ∈ F, p < c → p < (A N).1 := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert q F _ ih =>
      obtain ⟨N, hN⟩ := ih
      by_cases qc : q < c
      · obtain ⟨x, ⟨n, rfl⟩, le⟩ := least q qc
        refine ⟨max N (n + 1), fun p hp pc => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact (le.trans_lt (Alt n)).trans_le (Amono.monotone (le_max_right N (n + 1)))
        · exact (hN p hp pc).trans_le (Amono.monotone (le_max_left N (n + 1)))
      · refine ⟨N, fun p hp pc => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact absurd pc qc
        · exact hN p hp pc
  obtain ⟨N, hN⟩ := bound
  obtain ⟨h, ch, lt⟩ := Acopy N F
  exact ⟨h, ⟨ch.1, fun p hp pc => ch.2.1 p hp (hN p hp pc), ch.2.2⟩,
    fun p hp => (lt p hp).trans (hc _ ⟨N + 1, rfl⟩)⟩

/-- **The least core point exists and has countably many predecessors.** -/
theorem exists_least_core (reg : Reg Ω) :
    ∃ c : Ω, CoreI c ∧ (Set.Iio c).Countable ∧ ∀ c', CoreI c' → c ≤ c' := by
  obtain ⟨c₁, k₁, cc⟩ := exists_core reg
  let K : Set Ω := {c | CoreI c}
  have ne : K.Nonempty := ⟨c₁, k₁⟩
  have le : ∀ c', CoreI c' → wellFounded_lt.min K ne ≤ c' := fun c' k' =>
    not_lt.mp (wellFounded_lt.not_lt_min K (show c' ∈ K from k'))
  exact ⟨wellFounded_lt.min K ne, wellFounded_lt.min_mem K ne,
    cc.mono fun y hy => lt_of_lt_of_le hy (le c₁ k₁), le⟩

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed in
open LogicUnity.CrossRepo.ReflectionCertificates in
/-- **A certificate has a copy below every core point.** -/
theorem cert_below {a : Ω} (core : CoreI a) {P : Pat} {θ : ℕ → Ω}
    (c : Cert (imageSystem Ω).toSys P θ) :
    ∃ θ' : ℕ → Ω, Cert (imageSystem Ω).toSys P θ' ∧ ∀ i, θ' i < a := by
  classical
  let I : List ℕ := List.range (P.length + 2) ++ P.flatMap (·.1)
  let F : Finset Ω := (I.map θ).toFinset
  obtain ⟨h, ch, lt⟩ := core F
  have mem : ∀ i ∈ I, θ i ∈ F := fun i hi => List.mem_toFinset.mpr (List.mem_map_of_mem hi)
  have inI : ∀ i, i ≤ P.length + 1 → i ∈ I := fun i hi =>
    List.mem_append_left _ (List.mem_range.mpr (by omega))
  refine ⟨fun i => if i ∈ I then h (θ i) else h (θ 0), ⟨?_, ?_⟩, ?_⟩
  · intro i j ij jtop
    have hi : i ∈ I := inI i (by omega)
    have hj : j ∈ I := inI j jtop
    simp only [if_pos hi, if_pos hj]
    exact ch.1 _ (mem i hi) _ (mem j hj) (c.mono i j ij jtop)
  · intro r hr
    have sub : ∀ i ∈ r.1, i ∈ I := fun i hi =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hi⟩)
    have e : r.1.map (fun i => if i ∈ I then h (θ i) else h (θ 0)) = (r.1.map θ).map h := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => by simp only [if_pos (sub i hi), Function.comp]
    change Fct (r.1.map fun i => if i ∈ I then h (θ i) else h (θ 0)) r.2
    rw [e]
    exact (ch.2.2 (r.1.map θ) r.2 (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact mem i (sub i hi))).mp (c.rows r hr)
  · intro i
    by_cases hi : i ∈ I
    · simp only [if_pos hi]
      exact lt _ (mem i hi)
    · simp only [if_neg hi]
      exact lt _ (mem 0 (inI 0 (by omega)))

/-! ### The ordinals -/

theorem reg_ordinal : Reg Ordinal.{u} := by
  intro S cS
  haveI := cS.to_subtype
  obtain ⟨b, hb⟩ := Ordinal.bddAbove_of_small (s := S)
  exact ⟨Order.succ b, fun x hx => Order.lt_succ_of_le (hb hx)⟩

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed in
open LogicUnity.CrossRepo.ReflectionCertificates in
open LogicUnity.CrossRepo.TriplesMeasureSeeds in
/-- **The core of the image system on the ordinals.** There is a least core point, it is a
countable ordinal, and if a normal measure exists on some well-order then every valid pattern
has a certificate below it, completion included. -/
theorem ordinal_core : ∃ c : Ordinal.{u}, CoreI c ∧ (Set.Iio c).Countable ∧
    (∀ c', CoreI c' → c ≤ c') ∧
    ∀ {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (_ : NormalMeasure Ω) (P : Pat),
      Valid P → ∃ θ : ℕ → Ordinal.{u}, Cert (imageSystem Ordinal.{u}).toSys P θ ∧ ∀ i, θ i < c := by
  obtain ⟨c, core, cc, least⟩ := exists_least_core reg_ordinal.{u}
  refine ⟨c, core, cc, least, fun M P v => ?_⟩
  obtain ⟨θ, -, cert⟩ := countable_imageCert M
  exact cert_below core (cert P v)

end LogicUnity.CrossRepo.ImageCore

#print axioms LogicUnity.CrossRepo.ImageCore.reflect
#print axioms LogicUnity.CrossRepo.ImageCore.tau_copy
#print axioms LogicUnity.CrossRepo.ImageCore.exists_least_core
#print axioms LogicUnity.CrossRepo.ImageCore.cert_below
#print axioms LogicUnity.CrossRepo.ImageCore.ordinal_core
