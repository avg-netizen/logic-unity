import LogicUnity.CrossRepo.FiniteArityVeblenSurj

/-! # The next value of a finitary Veblen section above a code (computable)

For a coordinate list `K` (codes in normal form, nonzero head) let `A = V F (K.map eval)`,
a normal function whose values are epsilon numbers. `nextK K s` is a normal-form code of
the least value of `A` above `eval s` (`nextK_spec`). This is the threshold primitive of
the copy-head stage: every unit read after a block of copy markers has such a value
(`VeblenLinkBlocks.block`, `unitB`).

**Method.** Let `ι` be the least `x` with `eval s < A x`. It is never a limit, so `ι = 0`
or `ι = ρ + 1` with `A ρ ≤ eval s < A (ρ+1)`. The general law `floor_sub` shows that such a
`ρ` is `0` or the value of a subterm of `s`. Its proof compares the coordinate vector of
`s` with `K` after padding: lexicographically smaller forces a component of `s` into
`[A ρ, A (ρ+1))` (recursion), equal forces `ρ` = the argument of `s`, larger is impossible
(`lt_of_lex`). So `ι` is among finitely many candidates `0, 1, t+1` (`t` a subterm), and
`iotaK` takes the least candidate accepted by the executable comparison `less`. Finally
`normA` turns `A ι` into a normal form (the atom itself, or the coordinate or argument it
collapses to). -/
namespace LogicUnity.CrossRepo.DeepTermCompare4

open Ordinal Order LogicUnity.CrossRepo.FiniteArityVeblen LogicUnity.CrossRepo.FiniteArityVeblenCode
open LogicUnity.Lanes.AstraA (O)

/-! ## Subterms -/

def subs : Code → List Code
  | .zero => [.zero]
  | .atom L y => .atom L y :: ((L.attach.flatMap fun c => subs c.1) ++ subs y)
  | .node e n r => .node e n r :: subs e
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem (Subtype.property ‹{x // x ∈ _}›); omega)

theorem self_mem_subs (t : Code) : t ∈ subs t := by
  cases t <;> rw [subs] <;> simp

theorem mem_subs_atom_y {L : List Code} {y t : Code} (h : t ∈ subs y) : t ∈ subs (.atom L y) := by
  rw [subs]; simp [h]

theorem mem_subs_atom_c {L : List Code} {y c t : Code} (hc : c ∈ L) (h : t ∈ subs c) :
    t ∈ subs (.atom L y) := by
  rw [subs]
  refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
  exact List.mem_flatMap.2 ⟨⟨c, hc⟩, List.mem_attach _ _, h⟩

theorem mem_subs_node {e r t : Code} {n : ℕ} (h : t ∈ subs e) : t ∈ subs (.node e n r) := by
  rw [subs]; exact List.mem_cons_of_mem _ h

theorem good_of_mem_subs : ∀ (t : Code), t.Good → ∀ u ∈ subs t, u.Good
  | .zero, _, u, hu => by
    rw [subs] at hu; obtain rfl := List.mem_singleton.1 hu; exact good_zero
  | .atom L y, h, u, hu => by
    obtain ⟨gl, gy, -⟩ := good_atom.1 h
    rw [subs] at hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨⟨c, hc⟩, -, hu⟩ := List.mem_flatMap.1 hu
      have := List.sizeOf_lt_of_mem hc
      exact good_of_mem_subs c (gl c hc) u hu
    · exact good_of_mem_subs y gy u hu
  | .node e n r, h, u, hu => by
    obtain ⟨ge, -⟩ := good_node.1 h
    rw [subs] at hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h
    · exact good_of_mem_subs e ge u hu
termination_by t => sizeOf t
decreasing_by all_goals (simp_wf <;> omega)

/-! ## The semantic law -/

section sem

variable {K : List Code}

/-- The section with coordinates `K`. -/
noncomputable abbrev A (K : List Code) : O → O := V F (K.map eval)

structure KOK (K : List Code) : Prop where
  good : ∀ k ∈ K, k.Good
  head : headOK K

theorem A_normal : IsNormal (A K) := V_normal F_normal F_pos _

theorem A_pos (x : O) : 0 < A K x := V_pos F_normal F_pos _ _

theorem A_fix (hK : KOK K) (x : O) : (ω : O) ^ A K x = A K x := by
  obtain ⟨gK, hd⟩ := hK
  cases K with
  | nil => exact hd.elim
  | cons k K =>
    have pk : 0 < eval k := eval_pos_of_pre (pre_of_good (gK k (by simp))) hd
    exact base_fixes F_normal F_pos pk (K.map eval) x

theorem coord_le_A {c : O} (hc : c ∈ K.map eval) (x : O) : c ≤ A K x :=
  coord_le F_normal F_pos x hc

/-- **Floor law.** If `A ρ ≤ eval s < A (ρ+1)` then `ρ = 0` or `ρ` is the value of a
subterm of `s`. -/
theorem floor_sub (hK : KOK K) : ∀ (s : Code), s.Good → ∀ ρ : O, A K ρ ≤ eval s →
    eval s < A K (ρ+1) → ρ = 0 ∨ ∃ t ∈ subs s, eval t = ρ
  | .zero, _, ρ, h1, _ => by
    rw [eval_zero] at h1; exact absurd h1 (not_le.2 (A_pos ρ))
  | .node e n r, hs, ρ, h1, h2 => by
    obtain ⟨ge, -, n0, lt, -⟩ := good_node.1 hs
    rw [eval_node] at h1 h2
    have upper : ω ^ eval e * n + eval r < ω ^ (eval e + 1) := by
      calc ω ^ eval e * n + eval r < ω ^ eval e * n + ω ^ eval e := (add_lt_add_iff_left _).2 lt
        _ = ω ^ eval e * (n + 1 : ℕ) := by push_cast; rw [mul_add_one]
        _ < ω ^ eval e * ω :=
            (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 _)
        _ = ω ^ (eval e + 1) := (opow_add_one _ _).symm
    have low : A K ρ ≤ eval e := by
      by_contra hlt
      push Not at hlt
      have := opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hlt)
      rw [A_fix hK] at this
      exact absurd (h1.trans_lt (upper.trans_le this)) (lt_irrefl _)
    have up : eval e < A K (ρ+1) := by
      refine lt_of_le_of_lt ?_ h2
      calc eval e ≤ ω ^ eval e := right_le_opow _ one_lt_omega0
        _ ≤ ω ^ eval e * n := Ordinal.le_mul_left _ (by exact_mod_cast n0)
        _ ≤ _ := le_self_add
    rcases floor_sub hK e ge ρ low up with h | ⟨t, ht, e'⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, mem_subs_node ht, e'⟩
  | .atom L y, hs, ρ, h1, h2 => by
    obtain ⟨gl, gy, -, ltc, lty⟩ := good_atom.1 hs
    set v := eval (.atom L y) with hv
    by_cases ρ0 : ρ = 0
    · exact Or.inl ρ0
    by_cases ρv : ρ = v
    · exact Or.inr ⟨_, self_mem_subs _, ρv.symm⟩
    have va : v = V F (L.map eval) (eval y) := eval_atom L y
    set M := L.map eval
    set Kv := K.map eval
    set N := max M.length Kv.length
    set cs := List.replicate (N - M.length) 0 ++ M
    set ds := List.replicate (N - Kv.length) 0 ++ Kv
    have hcs : V F cs = V F M := V_pad F_normal F_pos _ _
    have hds : V F ds = A K := V_pad F_normal F_pos _ _
    have hlen : cs.length = ds.length := by simp [cs, ds, N]
    rcases lex_trichotomy cs ds hlen with hlt | heq | hgt
    · by_cases hy : A K ρ ≤ eval y
      · rcases floor_sub hK y gy ρ hy (lty.trans h2) with
          h | ⟨t, ht, e'⟩
        · exact Or.inl h
        · exact Or.inr ⟨t, mem_subs_atom_y ht, e'⟩
      by_cases hc : ∃ c ∈ L, A K ρ ≤ eval c
      · obtain ⟨c, hcL, hcρ⟩ := hc
        have := List.sizeOf_lt_of_mem hcL
        rcases floor_sub hK c (gl c hcL) ρ hcρ ((ltc c hcL).trans h2) with h | ⟨t, ht, e'⟩
        · exact Or.inl h
        · exact Or.inr ⟨t, mem_subs_atom_c hcL ht, e'⟩
      push Not at hy hc
      exfalso
      have small : ∀ c ∈ cs, c < V F ds ρ := by
        intro c hc'
        rw [hds]
        rcases List.mem_append.1 hc' with h | h
        · rw [(List.mem_replicate.1 h).2]; exact A_pos ρ
        · obtain ⟨c', hc'L, rfl⟩ := List.mem_map.1 h
          exact hc c' hc'L
      have := lt_of_lex F_normal F_pos hlen hlt small (by rw [hds]; exact hy)
      rw [hcs, hds, ← va] at this
      exact absurd h1 (not_le.2 this)
    · have e1 : v = A K (eval y) := by rw [va, ← hcs, heq, hds]
      have a1 : ρ ≤ eval y := A_normal.strictMono.le_iff_le.1 (e1 ▸ h1)
      have a2 : eval y < ρ + 1 := A_normal.strictMono.lt_iff_lt.1 (e1 ▸ h2)
      exact Or.inr ⟨y, mem_subs_atom_y (self_mem_subs y),
        le_antisymm (Order.lt_add_one_iff.1 a2) a1⟩
    · exfalso
      have vpos : 0 < v := by rw [va]; exact V_pos F_normal F_pos _ _
      have ρpos : 0 < ρ := pos_iff_ne_zero.2 ρ0
      have ρle : ρ ≤ v := (arg_le F_normal F_pos _ ρ).trans h1
      have ρlt : ρ < v := lt_of_le_of_ne ρle ρv
      have eps : (ω : O) ^ v = v := eps_atom (pre_of_good hs)
      have prin : IsPrincipal (· + ·) v := by rw [← eps]; exact isPrincipal_add_omega0_opow _
      have one_lt : (1 : O) < v := (Order.one_le_iff_pos.2 ρpos).trans_lt ρlt
      have small : ∀ c ∈ ds, c < V F cs (eval y) := by
        intro c hc'
        rw [hcs, ← va]
        rcases List.mem_append.1 hc' with h | h
        · rw [(List.mem_replicate.1 h).2]; exact vpos
        · exact ((coord_le_A h 0).trans_lt (A_normal.strictMono ρpos)).trans_le h1
      have := lt_of_lex F_normal F_pos hlen.symm hgt small (by rw [hcs, ← va]; exact prin ρlt one_lt)
      rw [hds, hcs, ← va] at this
      exact absurd h2 (not_lt.2 this.le)
termination_by s => sizeOf s
decreasing_by all_goals (simp_wf <;> omega)

/-- Candidates for the least index. -/
def cands (s : Code) : List Code := .zero :: one :: (subs s).map (fun t => plus t one)

theorem cands_good {s : Code} (hs : s.Good) : ∀ t ∈ cands s, t.Good := by
  intro t ht
  simp only [cands, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | rfl | ⟨u, hu, rfl⟩
  · exact good_zero
  · exact one_spec.1
  · exact (succ_spec (good_of_mem_subs s hs u hu)).1

theorem iota_exists (hK : KOK K) (s : Code) (hs : s.Good) :
    ∃ t ∈ cands s, eval s < A K (eval t) ∧ ∀ x, eval s < A K x → eval t ≤ x := by
  let S := {x : O | eval s < A K x}
  have ne : S.Nonempty := ⟨eval s + 1, (lt_add_one _).trans_le (arg_le F_normal F_pos _ _)⟩
  set ι := sInf S
  have hι : eval s < A K ι := csInf_mem ne
  have least : ∀ x, eval s < A K x → ι ≤ x := fun x hx => csInf_le' hx
  have below : ∀ x < ι, A K x ≤ eval s := fun x hx => not_lt.1 (show ¬ eval s < A K x from notMem_of_lt_csInf' (s := S) hx)
  rcases Ordinal.zero_or_succ_or_isSuccLimit ι with h0 | ⟨ρ, hρ⟩ | hl
  · refine ⟨.zero, by simp [cands], ?_, fun x hx => ?_⟩
    · rw [eval_zero, ← h0]; exact hι
    · rw [eval_zero]; exact zero_le
  · rw [Order.succ_eq_add_one] at hρ
    have h1 := below ρ (hρ ▸ lt_add_one ρ)
    have h2 : eval s < A K (ρ+1) := hρ ▸ hι
    rcases floor_sub hK s hs ρ h1 h2 with rfl | ⟨u, hu, rfl⟩
    · refine ⟨one, by simp [cands], ?_, fun x hx => ?_⟩
      · rw [one_spec.2]; simpa using h2
      · rw [one_spec.2]; simpa [← hρ] using least x hx
    · have sp := succ_spec (good_of_mem_subs s hs u hu)
      have mem : plus u one ∈ cands s := by
        simp only [cands, List.mem_cons, List.mem_map]
        exact Or.inr (Or.inr ⟨u, hu, rfl⟩)
      refine ⟨plus u one, mem, ?_, fun x hx => ?_⟩
      · rw [sp.2]; exact h2
      · rw [sp.2, hρ]; exact least x hx
  · exfalso
    have := (isNormal_iff.1 (A_normal (K := K))).2 ι hl (eval s) below
    exact absurd hι (not_lt.2 this)

end sem

/-! ## The executable part -/

/-- The least code of a list (by value). -/
def pickMin : List Code → Code
  | [] => .zero
  | h :: tl => tl.foldl (fun a b => if less b a then b else a) h

theorem foldl_min : ∀ (tl : List Code) (a : Code), a.Good → (∀ b ∈ tl, b.Good) →
    let r := tl.foldl (fun a b => if less b a then b else a) a
    r ∈ a :: tl ∧ ∀ b ∈ a :: tl, eval r ≤ eval b
  | [], a, _, _ => by simp
  | b :: tl, a, ha, hb => by
    have gb := hb b (by simp)
    have gtl : ∀ c ∈ tl, c.Good := fun c hc => hb c (by simp [hc])
    simp only [List.foldl_cons]
    set m := if less b a then b else a
    have gm : m.Good := by simp only [m]; split <;> assumption
    have hm : eval m ≤ eval a ∧ eval m ≤ eval b ∧ (m = a ∨ m = b) := by
      simp only [m]
      split
      next h => exact ⟨((less_spec gb ha).1 h).le, le_rfl, Or.inr rfl⟩
      next h => exact ⟨le_rfl, not_lt.1 fun h' => h ((less_spec gb ha).2 h'), Or.inl rfl⟩
    obtain ⟨mem, le⟩ := foldl_min tl m gm gtl
    refine ⟨?_, fun c hc => ?_⟩
    · rcases List.mem_cons.1 mem with e | e
      · rcases hm.2.2 with h | h <;> rw [e, h] <;> simp
      · simp [e]
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact (le m (by simp)).trans hm.1
      rcases List.mem_cons.1 hc with rfl | hc
      · exact (le m (by simp)).trans hm.2.1
      · exact le c (by simp [hc])

/-- The least candidate index. -/
def iotaK (K : List Code) (s : Code) : Code :=
  pickMin ((cands s).filter (fun t => less s (.atom K t)))

theorem iotaK_spec {K : List Code} (hK : KOK K) {s : Code} (hs : s.Good) :
    (iotaK K s).Good ∧ eval s < A K (eval (iotaK K s)) ∧
      ∀ x, eval s < A K x → eval (iotaK K s) ≤ x := by
  have acc : ∀ t, t.Good → (less s (.atom K t) = true ↔ eval s < A K (eval t)) := by
    intro t ht
    rw [(main s (.atom K t)).1 hs ⟨hK.good, ht, hK.head⟩, eval_atom]
  obtain ⟨t, ht, lt, least⟩ := iota_exists hK s hs
  have gc := cands_good hs
  set l := (cands s).filter (fun t => less s (.atom K t))
  have gl : ∀ u ∈ l, u.Good := fun u hu => gc u (List.mem_filter.1 hu).1
  have tl : t ∈ l := List.mem_filter.2 ⟨ht, (acc t (gc t ht)).2 lt⟩
  obtain ⟨h, tl', hl⟩ : ∃ h tl', l = h :: tl' := by
    cases e : l with
    | nil => rw [e] at tl; simp at tl
    | cons h tl' => exact ⟨h, tl', rfl⟩
  have hl' : iotaK K s = tl'.foldl (fun a b => if less b a then b else a) h := by
    change pickMin l = _; rw [hl]; rfl
  obtain ⟨mem, le⟩ := foldl_min tl' h (gl h (by rw [hl]; simp))
    (fun b hb => gl b (by rw [hl]; simp [hb]))
  rw [← hl', ← hl] at mem le
  have mf := List.mem_filter.1 mem
  refine ⟨gc _ mf.1, (acc _ (gc _ mf.1)).1 mf.2, fun x hx => (le t tl).trans (least x hx)⟩

/-- Normal form of the value `A c`. -/
def normA (K : List Code) (c : Code) : Code :=
  if valid (.atom K c) then .atom K c
  else if less c (.atom K c) then (K.find? (fun k => !less k (.atom K c))).getD .zero
  else c

theorem normA_spec {K : List Code} (hK : KOK K) {c : Code} (hc : c.Good) :
    (normA K c).Good ∧ eval (normA K c) = A K (eval c) := by
  have pre : (Code.atom K c).Pre := ⟨hK.good, hc, hK.head⟩
  have ev : eval (.atom K c) = A K (eval c) := eval_atom K c
  unfold normA
  split
  next hv => exact ⟨(valid_iff _).1 hv, ev⟩
  next hv =>
    split
    next hlt =>
      have clt : eval c < A K (eval c) := ev ▸ ((main c _).1 hc pre).1 hlt
      have bad : ∃ k ∈ K, ¬ eval k < A K (eval c) := by
        by_contra hno
        push Not at hno
        exact hv ((valid_iff _).2 (good_atom.2 ⟨hK.good, hc, hK.head, fun k hk => ev ▸ hno k hk,
          ev ▸ clt⟩))
      obtain ⟨k, hk, nk⟩ := bad
      cases e : K.find? (fun k => !less k (.atom K c)) with
      | none =>
        rw [List.find?_eq_none] at e
        have := e k hk
        simp only [Bool.not_eq_true', Bool.not_eq_false] at this
        exact absurd (ev ▸ ((main k _).1 (hK.good k hk) pre).1 this) nk
      | some k' =>
        have hk' := List.mem_of_find?_eq_some e
        have pk := List.find?_some e
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at pk
        have nlt : ¬ eval k' < A K (eval c) := fun h => by
          have h' := ((main k' _).1 (hK.good k' hk') pre).2 (ev ▸ h)
          rw [pk] at h'
          exact Bool.false_ne_true h'
        refine ⟨hK.good k' hk', le_antisymm ?_ (not_lt.1 nlt)⟩
        exact coord_le_A (List.mem_map_of_mem hk') _
    next hlt =>
      have nlt : ¬ eval c < A K (eval c) := fun h =>
        hlt (((main c _).1 hc pre).2 (ev ▸ h))
      exact ⟨hc, le_antisymm (arg_le F_normal F_pos _ _) (not_lt.1 nlt)⟩

/-- **The next value of `A K` above `s`.** -/
def nextK (K : List Code) (s : Code) : Code := normA K (iotaK K s)

theorem nextK_spec {K : List Code} (hK : KOK K) {s : Code} (hs : s.Good) :
    (nextK K s).Good ∧
      IsLeast {z | eval s < z ∧ z ∈ Set.range (A K)} (eval (nextK K s)) := by
  obtain ⟨gi, lt, least⟩ := iotaK_spec hK hs
  obtain ⟨g, v⟩ := normA_spec hK gi
  show (normA K (iotaK K s)).Good ∧ IsLeast _ (eval (normA K (iotaK K s)))
  refine ⟨g, ⟨⟨v ▸ lt, ⟨_, v.symm⟩⟩, ?_⟩⟩
  rintro z ⟨hz, ⟨x, rfl⟩⟩
  rw [v]
  exact A_normal.monotone (least x hz)

end LogicUnity.CrossRepo.DeepTermCompare4

#print axioms LogicUnity.CrossRepo.DeepTermCompare4.floor_sub
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.iota_exists
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.iotaK_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.normA_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.nextK_spec
