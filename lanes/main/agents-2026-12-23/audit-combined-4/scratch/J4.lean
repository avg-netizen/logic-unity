import LogicUnity.CrossRepo.RoadCrossRootMainPlainJLev
/-! The condition ω·δ = δ in `LevelsAgree` is not necessary: J_ω[V] = L_ω[V] for every class V, and ω·ω ≠ ω. -/
namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal
set_option autoImplicit false
universe u

theorem sub_rank (V : Set ZFSet.{u}) (α : Ordinal.{u}) : ∀ x ∈ L V α, x.rank < α := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro x hx
    rw [L_eq, MainCoitPart.Rel.mem_lev] at hx
    obtain ⟨β, hβ, hx⟩ := hx
    rw [← def_eq, ← L_eq] at hx
    obtain ⟨n, φ, p, e⟩ := hx
    exact (ZFSet.rank_le_iff.mpr fun {y} hy => ih β hβ y ((e y).mp hy).1).trans_lt hβ

theorem rud_unary {V : Set ZFSet.{u}} {k : ℕ} {f : (Fin k → ZFSet.{u}) → ZFSet.{u}} (h : Rud V f) : Rud V fun x : Fin 1 → ZFSet.{u} => f fun _ => x 0 :=
  .comp h fun _ => .proj 0

theorem j_omega (V : Set ZFSet.{u}) : J V ω = RudCl V ∅ := by
  have := (j_clauses V).2.1 0
  rwa [mul_zero, zero_add, (j_clauses V).1] at this

theorem mem_j {V : Set ZFSet.{u}} {y : ZFSet.{u}} : y ∈ J V ω ↔ ∃ F : (Fin 1 → ZFSet.{u}) → ZFSet.{u}, Rud V F ∧ y = F fun _ => ∅ := by
  rw [j_omega]
  constructor
  · rintro ⟨k, f, hf, x, hx, rfl⟩
    refine ⟨_, rud_unary hf, congrArg f (funext fun i => ?_)⟩
    exact (hx i).elim (fun h => h.elim) fun h => (ZFSet.eq_empty _).mpr fun z hz => ((h z).mp hz).elim
  · rintro ⟨F, hF, rfl⟩
    exact ⟨1, F, hF, _, fun _ => .inr fun z => iff_of_false (ZFSet.notMem_empty z) (Set.notMem_empty z), rfl⟩

theorem j_insert {V : Set ZFSet.{u}} {x y : ZFSet.{u}} (hx : x ∈ J V ω) (hy : y ∈ J V ω) : insert y x ∈ J V ω := by
  obtain ⟨F, hF, rfl⟩ := mem_j.mp hx
  obtain ⟨G, hG, rfl⟩ := mem_j.mp hy
  have pr {A B : (Fin 1 → ZFSet.{u}) → ZFSet.{u}} (a : Rud V A) (b : Rud V B) : Rud V fun x => {A x, B x} := by
    have := Rud.comp (V := V) (g := ![A, B]) (Rud.pair 0 1) (fun i => by fin_cases i <;> assumption)
    exact this
  have un := Rud.union (V := V) (k := 0) (.proj 0)
  have := Rud.comp (V := V) (g := fun _ : Fin 1 => fun x => {F x, {G x, G x}}) un fun _ => pr hF (pr hG hG)
  refine mem_j.mpr ⟨_, this, ?_⟩
  ext z
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_sUnion, ZFSet.mem_range, Subtype.exists, ZFSet.mem_singleton, Fin.cons_zero]
  constructor
  · rintro (rfl | h)
    · exact ⟨_, ⟨_, .inr rfl, rfl⟩, ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
    · exact ⟨_, ⟨_, .inl rfl, rfl⟩, h⟩
  · rintro ⟨w, ⟨_, h, rfl⟩, hz⟩
    rcases h with rfl | rfl
    · exact .inr hz
    · rcases ZFSet.mem_insert_iff.mp hz with q | q
      · exact .inl q
      · exact .inl (ZFSet.mem_singleton.mp q)

theorem l_insert {V : Set ZFSet.{u}} {x y : ZFSet.{u}} (hx : x ∈ L V ω) (hy : y ∈ L V ω) : insert y x ∈ L V ω := by
  rw [L_limit V isSuccLimit_omega0] at hx hy
  obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨b, hb, hy⟩ := Set.mem_iUnion₂.mp hy
  rw [L_limit V isSuccLimit_omega0]
  have mo {c d : Ordinal.{u}} (l : c ≤ d) : L V c ⊆ L V d := by rw [L_eq, L_eq]; exact MainCoitPart.Rel.lev_mono l
  have tr : ∀ w ∈ L V (max a b), ∀ t ∈ w, t ∈ L V (max a b) := by rw [L_eq]; exact fun w hw t ht => MainCoitPart.Rel.lev_transitive _ w hw t ht
  have hx := mo (le_max_left a b) hx
  have hy := mo (le_max_right a b) hy
  refine Set.mem_iUnion₂.mpr ⟨Order.succ (max a b), isSuccLimit_omega0.succ_lt (max_lt ha hb), ?_⟩
  rw [L_succ]
  refine ⟨2, .imp (.imp (.eq 2 1) .false) (.mem 2 0), ![⟨x, hx⟩, ⟨y, hy⟩], fun z => ?_⟩
  rw [ZFSet.mem_insert_iff]
  constructor
  · rintro (rfl | h)
    · exact ⟨hy, fun f => (f rfl).elim⟩
    · exact ⟨tr _ hx _ h, fun _ => h⟩
  · rintro ⟨hz, f⟩
    by_cases e : z = y
    · exact .inl e
    · exact .inr (f fun q => e (congrArg Subtype.val q))

/-- A set that contains ∅ and is closed under insertion contains V_ω. -/
theorem hf_sub {U : Set ZFSet.{u}} (h0 : ∅ ∈ U) (hi : ∀ x ∈ U, ∀ y ∈ U, insert y x ∈ U) (x : ZFSet.{u}) (hx : x.rank < ω) : x ∈ U := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    have fin : {z | z ∈ x}.Finite := by
      obtain ⟨n, hn⟩ := lt_omega0.mp hx
      have c : ZFSet.card x < ℵ₀ := by
        refine (ZFSet.card_mono (ZFSet.subset_vonNeumann.mpr hn.le)).trans_lt ?_
        rw [ZFSet.card_vonNeumann]
        rw [preBeth_nat]; exact natCast_lt_aleph0
      have c2 : #x < ℵ₀ := by rw [ZFSet.cardinalMk_coe_sort]; exact lift_lt_aleph0.mpr c
      exact Set.finite_coe_iff.mp (lt_aleph0_iff_finite.mp c2)
    have : ∀ s : Set ZFSet.{u}, s.Finite → s ⊆ {z | z ∈ x} → ∃ y ∈ U, ∀ z, z ∈ y ↔ z ∈ s := by
      intro s hs
      induction s, hs using Set.Finite.induction_on with
      | empty => exact fun _ => ⟨∅, h0, fun z => iff_of_false (ZFSet.notMem_empty z) (Set.notMem_empty z)⟩
      | @insert a s _ _ ih2 =>
        intro sub
        obtain ⟨y, hy, e⟩ := ih2 fun z hz => sub (Set.mem_insert_of_mem _ hz)
        have ha : a ∈ x := sub (Set.mem_insert _ _)
        exact ⟨insert a y, hi y hy a (ih a ha ((ZFSet.rank_lt_of_mem ha).trans hx)), fun z => by rw [ZFSet.mem_insert_iff, e]; rfl⟩
    obtain ⟨y, hy, e⟩ := this _ fin subset_rfl
    rwa [show x = y from ZFSet.ext fun z => (e z).symm]

theorem agree_at_omega (V : Set ZFSet.{u}) : J V ω = L V ω := by
  have rj (x) (h : x ∈ J V ω) : x.rank < ω := by
    rw [j_omega, Jh.rudcl_iff (u := ∅) fun z => iff_of_false (ZFSet.notMem_empty z) (Set.notMem_empty z)] at h
    simpa using Jh.rank_fr h
  have e0 : (∅ : ZFSet.{u}) ∈ L V ω := by
    have := (kap_mem V 0 ω).mpr omega0_pos
    simpa using this
  have j0 : (∅ : ZFSet.{u}) ∈ J V ω := mem_j.mpr ⟨_, .proj 0, rfl⟩
  ext x
  exact ⟨fun h => hf_sub e0 (fun _ a _ b => l_insert a b) x (rj x h), fun h => hf_sub j0 (fun _ a _ b => j_insert a b) x (sub_rank V ω x h)⟩

theorem not_closed : (ω : Ordinal.{u}) * ω ≠ ω := fun e => by
  have : (ω : Ordinal.{u}) * 1 < ω * ω := by gcongr; exacts [omega0_pos, one_lt_omega0]
  rw [mul_one, e] at this; exact lt_irrefl _ this
end LogicUnity.CrossRepo.PlainMeas
#print axioms LogicUnity.CrossRepo.PlainMeas.agree_at_omega
#print axioms LogicUnity.CrossRepo.PlainMeas.not_closed
