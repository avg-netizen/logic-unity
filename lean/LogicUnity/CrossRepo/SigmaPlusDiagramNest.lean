import LogicUnity.CrossRepo.SigmaPlusDiagramLaws

/-! # Nested nonterminal facts: a suitable head in D⁺ is at least `ω^(ω+1)`

`Nest k t`: the quadruple `t = (p, p₁, q, q₁)` is a four-entry step-two fact
(nonterminal: its first image `q` is below its top `q₁`), and for `k > 0`
there is a `Nest (k-1)` strictly inside `(p, q)`.

* `Nest.witness`: a nest is a finite positive configuration; any map that
  is order-preserving and fact-preserving on its finite support carries it
  to a nest.
* `Nest.head_dvd`: the head of a `Nest k` is a multiple of `ω^(k+2)`. The
  head's own map fixes everything below it and sends it to `q`, so the
  inner nest is pulled back cofinally below the head.
* `suitable_nests`: a suitable fact at `a` puts nests of every depth
  cofinally below `a` (each is pulled back over the overlap itself).
* `suitable_member_dvd`: every member `y` (a fact `[y, z, a, a₁]/2`, which
  exist cofinally below `a`) heads nests of every depth, so `ω^ω ∣ y`.
* `suitable_head_ge_omega_pow`: `ω^ω * ω ≤ a`. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

open ReflectionCompletion Ordinal Order

section NestDefs

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

abbrev Quad (Ω : Type*) := Ω × Ω × Ω × Ω

def Quad.pts (t : Quad Ω) : List Ω := [t.1, t.2.1, t.2.2.1, t.2.2.2]

def Quad.app (h : Ω → Ω) (t : Quad Ω) : Quad Ω := (h t.1, h t.2.1, h t.2.2.1, h t.2.2.2)

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem Quad.pts_app (h : Ω → Ω) (t : Quad Ω) : (t.app h).pts = t.pts.map h := rfl

def Nest : ℕ → Quad Ω → Prop
  | 0, t => Fact t.pts 2
  | k+1, t => Fact t.pts 2 ∧ ∃ s : Quad Ω, t.1 < s.1 ∧ s.2.2.2 < t.2.2.1 ∧ Nest k s

theorem Nest.fact : ∀ {k : ℕ} {t : Quad Ω}, Nest k t → Fact t.pts 2
  | 0, _, N => N
  | _+1, _, N => N.1

omit [WellFoundedLT Ω] in
theorem quad_sorted' {t : Quad Ω} (sorted : t.pts.Pairwise (· < ·)) :
    t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 :=
  ⟨lt_of_idx (i := 0) (j := 1) sorted rfl rfl (by decide),
   lt_of_idx (i := 1) (j := 2) sorted rfl rfl (by decide),
   lt_of_idx (i := 2) (j := 3) sorted rfl rfl (by decide)⟩

theorem quad_sorted {t : Quad Ω} (A : Fact t.pts 2) :
    t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 :=
  quad_sorted' (fact_shape A).1.1

omit [WellFoundedLT Ω] in
theorem quad_bounds {t : Quad Ω} (s : t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2)
    {x : Ω} (hx : x ∈ t.pts) : t.1 ≤ x ∧ x ≤ t.2.2.2 := by
  obtain ⟨s1, s2, s3⟩ := s
  simp only [Quad.pts, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl, (s1.trans (s2.trans s3)).le⟩
  · exact ⟨s1.le, (s2.trans s3).le⟩
  · exact ⟨(s1.trans s2).le, s3.le⟩
  · exact ⟨(s1.trans (s2.trans s3)).le, le_rfl⟩

/-- A nest is a finite positive configuration. -/
theorem Nest.witness : ∀ {k : ℕ} {t : Quad Ω}, Nest k t →
    ∃ W : Finset Ω, (∀ x ∈ t.pts, x ∈ W) ∧ (∀ x ∈ W, t.1 ≤ x ∧ x ≤ t.2.2.2) ∧
      ∀ h : Ω → Ω, (∀ x ∈ W, ∀ y ∈ W, x < y → h x < h y) →
        (∀ ys : List Ω, (∀ y ∈ ys, y ∈ W) → Fact ys 2 → Fact (ys.map h) 2) →
        Nest k (t.app h)
  | 0, t, N => by
    classical
    refine ⟨t.pts.toFinset, fun x hx => List.mem_toFinset.mpr hx, ?_, ?_⟩
    · intro x hx
      exact quad_bounds (quad_sorted N) (List.mem_toFinset.mp hx)
    · intro h _ hf
      exact hf _ (fun y hy => List.mem_toFinset.mpr hy) N
  | k+1, t, N => by
    classical
    obtain ⟨A, s, ts, st, Ns⟩ := N
    obtain ⟨W, sub, inside, tr⟩ := Nest.witness Ns
    have so := quad_sorted A
    refine ⟨t.pts.toFinset ∪ W, ?_, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact quad_bounds so (List.mem_toFinset.mp hx)
      · obtain ⟨l1, l2⟩ := inside x hx
        exact ⟨ts.le.trans l1, l2.trans (st.trans so.2.2).le⟩
    · intro h ord hf
      have inT (x : Ω) (hx : x ∈ t.pts) : x ∈ t.pts.toFinset ∪ W :=
        Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
      have inW (x : Ω) (hx : x ∈ W) : x ∈ t.pts.toFinset ∪ W := Finset.mem_union_right _ hx
      refine ⟨hf _ (fun y hy => inT y hy) A, s.app h, ?_, ?_, ?_⟩
      · exact ord _ (inT _ (by simp [Quad.pts])) _ (inW _ (sub _ (by simp [Quad.pts]))) ts
      · exact ord _ (inW _ (sub _ (by simp [Quad.pts]))) _ (inT _ (by simp [Quad.pts])) st
      · exact tr h (fun x hx y hy xy => ord x (inW x hx) y (inW y hy) xy)
          (fun ys hys F => hf ys (fun y hy => inW y (hys y hy)) F)

/-- Pull a nest lying below the cap of a Σ₁⁺ map back through the map. -/
theorem Nest.pull {k : ℕ} {s : Quad Ω} (Ns : Nest k s) {e c : Ω} {h₀ h₁ : Bool}
    (f : PosMap (view Fact e h₀) (view Fact c h₁)) (K : Finset Ω) (Kc : ∀ x ∈ K, x ≤ c)
    (sc : s.2.2.2 < c) :
    ∃ h : Ω → Ω, (∀ x ∈ K, h x ≤ e) ∧
      (∀ x ∈ K ∪ s.pts.toFinset, ∀ y ∈ K ∪ s.pts.toFinset, x < y → h x < h y) ∧
      (∀ x ∈ K ∪ s.pts.toFinset, ∀ p : Point e, (f.fn p).val = x → h x = p.val) ∧
      Nest k (s.app h) := by
  classical
  obtain ⟨W, sub, inside, tr⟩ := Nest.witness Ns
  let F := K ∪ W
  have bounded : ∀ x ∈ F, x ≤ c := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Kc x hx
    · exact (inside x hx).2.trans sc.le
  obtain ⟨h, hb, hm, hp, hr⟩ := back_ambient f F bounded
  have toF (z : Ω) (hz : z ∈ K ∪ s.pts.toFinset) : z ∈ F := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_union_left _ hz
    · exact Finset.mem_union_right _ (sub z (List.mem_toFinset.mp hz))
  refine ⟨h, fun x hx => hb x (Finset.mem_union_left _ hx),
    fun x hx y hy xy => hm x (toF x hx) y (toF y hy) xy,
    fun x hx => hp x (toF x hx), ?_⟩
  · apply tr h (fun x hx y hy xy => hm x (Finset.mem_union_right _ hx) y
      (Finset.mem_union_right _ hy) xy)
    intro ys hys F
    have vis : Vis Fact c h₁ ys 2 := ⟨F, Or.inl (fun y hy => ((inside y (hys y hy)).2).trans_lt sc)⟩
    exact (hr ys 2 (fun y hy => Finset.mem_union_right _ (hys y hy)) vis).1

/-- **Nests of every depth below a suitable head.** -/
theorem suitable_nests {a a₁ e e₁ c : Ω} (S : Fact [a, a₁, e, e₁, c] 2) :
    ∀ k, ∀ u < a, ∃ s : Quad Ω, u < s.1 ∧ s.2.2.2 < a ∧ Nest k s := by
  classical
  have cof := (suitable_cofinal S).2
  obtain ⟨a', e', c', hd, hc, he, ae, _, ⟨sorted, _, _⟩, _, f, pins⟩ := fact_unpack S
  have aa : a = a' := Option.some.inj hd
  have ee : e = e' := Option.some.inj he
  have cc : c = c' := Option.some.inj hc
  subst aa ee cc
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at sorted
  obtain ⟨⟨a1, _, _, ac⟩, ⟨a1e, _, a1c⟩, ⟨_, ec⟩, _⟩ := sorted
  have m0 : (f.fn ⟨a, ae⟩).val = e := pins.row 0 _ _ rfl rfl
  -- lowering: a nest headed by a member `[y, z, a, a₁]` is moved strictly below `a`
  have lower : ∀ (k : ℕ) (y z : Ω), y < a → Nest k (y, z, a, a₁) →
      ∃ s : Quad Ω, s.1 = y ∧ s.2.2.2 < a ∧ Nest k s := by
    intro k y z ya N
    obtain ⟨h, _, hm, hp, Nh⟩ := Nest.pull N f {e} (by simp [ec.le]) a1c
    have yin : y ∈ ({e} : Finset Ω) ∪ (Quad.pts (y, z, a, a₁)).toFinset := by simp [Quad.pts]
    have ein : e ∈ ({e} : Finset Ω) ∪ (Quad.pts (y, z, a, a₁)).toFinset := by simp
    have a1in : a₁ ∈ ({e} : Finset Ω) ∪ (Quad.pts (y, z, a, a₁)).toFinset := by simp [Quad.pts]
    have hy : h y = y := hp y yin ⟨y, ya.le.trans ae⟩ (pins.fixed _ ya)
    have he : h e = a := hp e ein ⟨a, ae⟩ m0
    have lt := hm a₁ a1in e ein a1e
    rw [he] at lt
    exact ⟨Quad.app h (y, z, a, a₁), hy, lt, Nh⟩
  intro k
  induction k with
  | zero =>
    intro u ua
    obtain ⟨y, z, uy, yz, za, M⟩ := cof u ua
    obtain ⟨s, s1, s2, Ns⟩ := lower 0 y z (yz.trans za) M
    exact ⟨s, lt_of_lt_of_eq uy s1.symm, s2, Ns⟩
  | succ k ih =>
    intro u ua
    obtain ⟨y, z, uy, yz, za, M⟩ := cof u ua
    obtain ⟨s, ys, sa, Ns⟩ := ih y (yz.trans za)
    obtain ⟨s', s1, s2, Ns'⟩ := lower (k+1) y z (yz.trans za) ⟨M, s, ys, sa, Ns⟩
    exact ⟨s', lt_of_lt_of_eq uy s1.symm, s2, Ns'⟩

end NestDefs

/-! ## Ordinal bounds -/

theorem Nest.head_dvd : ∀ {k : ℕ} {t : Quad Ordinal.{0}}, Nest k t → ω ^ (k+2) ∣ t.1
  | 0, t, N => by
    show ω ^ 2 ∣ t.1
    rw [sq]
    exact (nonterminal_head_dvd (p := t.1) (q := t.2.1) (r := t.2.2.1) (s := t.2.2.2) N).2
  | k+1, t, N => by
    classical
    obtain ⟨A, s, ts, st, Ns⟩ := N
    have so := quad_sorted A
    have pos : (0 : Ordinal) < ω ^ (k+2) := by
      rw [← opow_natCast]; exact opow_pos _ omega0_pos
    show ω ^ ((k+2)+1) ∣ t.1
    rw [pow_succ]
    apply dvd_mul_omega_of_cofinal pos
    intro u up
    obtain ⟨p, e, c, hd, hc, he, pe, _, _, _, f, pins⟩ := fact_unpack A
    have pp : p = t.1 := (Option.some.inj hd).symm
    have ee : e = t.2.1 := (Option.some.inj he).symm
    have cc : c = t.2.2.2 := (Option.some.inj hc).symm
    subst pp ee cc
    have m0 : (f.fn ⟨t.1, pe⟩).val = t.2.2.1 := pins.row 0 _ _ rfl rfl
    have sc : s.2.2.2 < t.2.2.2 := st.trans so.2.2
    have K : ∀ x ∈ ({u, t.2.2.1} : Finset Ordinal.{0}), x ≤ t.2.2.2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (up.trans (so.1.trans (so.2.1.trans so.2.2))).le
      · exact so.2.2.le
    obtain ⟨h, _, hm, hp, Nh⟩ := Nest.pull Ns f {u, t.2.2.1} K sc
    have uin : u ∈ ({u, t.2.2.1} : Finset Ordinal.{0}) ∪ s.pts.toFinset := by simp
    have qin : t.2.2.1 ∈ ({u, t.2.2.1} : Finset Ordinal.{0}) ∪ s.pts.toFinset := by simp
    have s1in : s.1 ∈ ({u, t.2.2.1} : Finset Ordinal.{0}) ∪ s.pts.toFinset := by simp [Quad.pts]
    have hu : h u = u := hp u uin ⟨u, up.le.trans pe⟩ (pins.fixed _ up)
    have hq : h t.2.2.1 = t.1 := hp _ qin ⟨t.1, pe⟩ m0
    have ss := quad_sorted Ns.fact
    have l1 := hm u uin s.1 s1in (up.trans ts)
    have l2 := hm s.1 s1in t.2.2.1 qin ((ss.1.trans (ss.2.1.trans ss.2.2)).trans st)
    rw [hu] at l1
    rw [hq] at l2
    exact ⟨h s.1, l1, l2, Nest.head_dvd Nh⟩

theorem opow_omega_dvd {y : Ordinal.{0}} (h : ∀ n : ℕ, ω ^ n ∣ y) : ω ^ ω ∣ y := by
  have hpos : (ω : Ordinal.{0}) ^ ω ≠ 0 := (opow_pos _ omega0_pos).ne'
  have hqr := div_add_mod y (ω ^ ω)
  by_cases r0 : y % ω ^ ω = 0
  · exact ⟨y / ω ^ ω, by rw [r0, add_zero] at hqr; exact hqr.symm⟩
  exfalso
  have hr : y % ω ^ ω < ω ^ ω := mod_lt y hpos
  obtain ⟨c', hc', lt⟩ := (lt_opow_of_isSuccLimit omega0_pos.ne' isSuccLimit_omega0).mp hr
  obtain ⟨n, rfl⟩ := lt_omega0.mp hc'
  rw [opow_natCast] at lt
  have split : (ω : Ordinal.{0}) ^ ω = ω ^ n * ω ^ ω := by
    rw [← opow_natCast, ← opow_add, natCast_add_omega0]
  have d0 : ω ^ n ∣ (ω : Ordinal.{0}) ^ ω := ⟨ω ^ ω, split⟩
  have d1 : ω ^ n ∣ ω ^ ω * (y / ω ^ ω) := Dvd.dvd.mul_right d0 _
  have d2 : ω ^ n ∣ y % ω ^ ω := (dvd_add_iff d1).mp (by rw [hqr]; exact h n)
  exact absurd (le_of_dvd r0 d2) (not_le.mpr lt)

/-- Every member `[y, z, a, a₁]/2` of a suitable fact at `a` heads nests of
every depth, hence is a multiple of `ω^ω`. -/
theorem suitable_member_dvd {a a₁ e e₁ c y z : Ordinal.{0}} (S : Fact [a, a₁, e, e₁, c] 2)
    (M : Fact [y, z, a, a₁] 2) : ω ^ ω ∣ y := by
  apply opow_omega_dvd
  intro n
  have so := quad_sorted (t := (y, z, a, a₁)) M
  obtain ⟨s, ys, sa, Ns⟩ := suitable_nests S n y (so.1.trans so.2.1)
  have N : Nest (n+1) (y, z, a, a₁) := ⟨M, s, ys, sa, Ns⟩
  exact (pow_dvd_pow ω (by omega : n ≤ n+1+2)).trans (Nest.head_dvd N)

/-- **Lower bound.** The head of a suitable five-entry step-two fact of D⁺ is
a nonzero multiple of `ω^ω * ω = ω^(ω+1)`. -/
theorem suitable_head_ge_omega_pow {a a₁ e e₁ c : Ordinal.{0}} (S : Fact [a, a₁, e, e₁, c] 2) :
    ω ^ ω * ω ∣ a ∧ ω ^ ω * ω ≤ a := by
  have ha := (fact_head_dvd S rfl).1
  have d : ω ^ ω * ω ∣ a := by
    apply dvd_mul_omega_of_cofinal (opow_pos _ omega0_pos)
    intro u ua
    obtain ⟨y, z, uy, yz, za, M⟩ := (suitable_cofinal S).2 u ua
    exact ⟨y, uy, yz.trans za, suitable_member_dvd S M⟩
  exact ⟨d, le_of_dvd ha d⟩

theorem omega_pow_omega_mul_omega : (ω : Ordinal.{0}) ^ ω * ω = ω ^ (ω + 1) := by
  rw [← succ_eq_add_one, opow_succ]


end LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.suitable_nests
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Nest.head_dvd
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.suitable_head_ge_omega_pow
