import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdNeed
import LogicUnity.CrossRepo.RoadCrossRootMainMeasClosDef

/-!
# Normal names of points of the iterates of (order, +, ·)

A name N is a list of exponents, each a list of terms. `Nf N`: the exponents are normal and do not increase. `nx N`: the normal form.
* `ptx_nx`, `nx_nf`: it is normal and names the same point. `nf_inj`: a point has only one normal name.
* `add_core`, `mul_core`, `pow_core`: if one more summand, factor or power is put at the end of a normal name, a tail is absorbed and the rest stays.
-/

namespace LogicUnity.CrossRepo.MainMeasPcl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nf_iff nlt ren norm norm_dec norm_of_dec val val_norm)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff)
open LogicUnity.CrossRepo.MainMeasClos (nrm_snoc norm_snoc nrm_pre nf_mem nf_pre nrm_one)
open LogicUnity.CrossRepo.MainMeasFin
open RnKunenCoiterationFodor (Pt)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section
variable {I : Type v} [LinearOrder I]

/-- The normal form. -/
def nx (N : Tx I) : Tx I := (N.map nrm).foldr (put cmp) []

/-- The name is normal. -/
def Nf (N : Tx I) : Prop := (∀ L ∈ N, nrm L = L) ∧ Down cmp N

theorem Nf.nil : Nf ([] : Tx I) := ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
theorem Nf.one {L : Tm I} (n : nrm L = L) : Nf [L] := ⟨fun K hK => by rw [List.mem_singleton.mp hK]; exact n, List.pairwise_singleton _ _⟩
theorem Nf.pre {A B : Tx I} (n : Nf (A ++ B)) : Nf A := ⟨fun L hL => n.1 L (List.mem_append_left _ hL), (List.pairwise_append.mp n.2).1⟩

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

omit [LinearOrder I] in
theorem evx_sm (s : I → Pt θ) : ∀ N : Tx I, evx s N = sm (ev s) N
  | [] => rfl
  | L :: N => by rw [evx_cons, evx_sm s N]; rfl

theorem supp_le {L : Tm I} {F : Finset I} (H : ∀ t ∈ L, Over F t) : supp L ⊆ F := by
  intro i hi
  rw [supp, List.mem_toFinset, List.mem_filterMap] at hi
  obtain ⟨t, ht, e⟩ := hi
  exact H t ht i e

theorem cmp_right {F : Finset I} {s : I → Pt θ} (g : Fine h F s) : Right (cmp (I := I)) (ev s) (fun L => ∀ t ∈ L, Over F t) := fun _ _ ha hb =>
  cmp_fine h (fine_mono g (Finset.union_subset (supp_le ha) (supp_le hb)))

theorem nx_mem : ∀ {N : Tx I} {L : Tm I}, L ∈ nx N → ∃ K ∈ N, L = nrm K
  | [], L, hL => absurd hL List.not_mem_nil
  | K :: N, L, hL => by
    have hL : L ∈ put cmp (nrm K) (nx N) := hL
    have : L = nrm K ∨ L ∈ nx N := by
      cases e : nx N with
      | nil => rw [e] at hL; exact .inl (List.mem_singleton.mp hL)
      | cons b M =>
        rw [e] at hL
        simp only [put] at hL
        split at hL
        · exact .inr hL
        · exact List.mem_cons.mp hL
    rcases this with rfl | m
    · exact ⟨K, List.mem_cons_self, rfl⟩
    · obtain ⟨K', h', e⟩ := nx_mem m
      exact ⟨K', List.mem_cons_of_mem _ h', e⟩

theorem over_nrm {L : Tm I} {F : Finset I} (H : ∀ t ∈ L, Over F t) : ∀ t ∈ nrm L, Over F t := fun t ht => by
  obtain ⟨t', h', rfl⟩ := nrm_mem ht
  exact over_nf (H t' h')

theorem ev_nrm {L : Tm I} {F : Finset I} {s : I → Pt θ} (g : Fine h F s) (H : ∀ t ∈ L, Over F t) : ev s (nrm L) = ev s L := by
  rw [ev_sm h g (over_nrm H), ev_sm h g H, (nrm_spec h g H).2.2]

theorem nx_spec {F : Finset I} {s : I → Pt θ} (g : Fine h F s) : ∀ {N : Tx I}, (∀ L ∈ N, ∀ t ∈ L, Over F t) →
    (∀ L ∈ nx N, ∀ t ∈ L, Over F t) ∧ Down cmp (nx N) ∧ evx s (nx N) = evx s N
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, rfl⟩
  | L :: N, H => by
    obtain ⟨h1, h2, h3⟩ := nx_spec g (N := N) fun K hK => H K (List.mem_cons_of_mem _ hK)
    have hL := over_nrm (H L List.mem_cons_self)
    refine ⟨fun K hK => ?_, down_put (cmp_right h g) hL h1 h2, ?_⟩
    · obtain ⟨M, hM, rfl⟩ := nx_mem hK
      exact over_nrm (H M hM)
    · change evx s (put cmp (nrm L) (nx N)) = _
      rw [evx_sm, sm_put (cmp_right h g) hL h1, ← evx_sm, h3, evx_cons, ev_nrm h g (H L List.mem_cons_self)]

include r h in
theorem nx_down (N : Tx I) : Down cmp (nx N) := by
  obtain ⟨F, s, g, a, -, -⟩ := three r h N [] []
  exact (nx_spec h g (over_fl a)).2.1

/-- **The normal form is normal.** -/
theorem nx_nf (N : Tx I) : Nf (nx N) :=
  ⟨fun L hL => by obtain ⟨K, -, rfl⟩ := nx_mem hL; exact nrm_idem K, nx_down (isRegular_aleph_one.{0}) aleph0_lt_aleph_one N⟩

/-- **It names the same point.** -/
theorem ptx_nx (N : Tx I) : ptx r h (nx N) = ptx r h N := by
  refine ptx_eq r h fun F s g _ b => (nx_spec h g (over_fl b)).2.2

theorem nrm_of_ev {F : Finset I} {s : I → Pt θ} (g : Fine h F s) {L L' : Tm I} (a : ∀ t ∈ L, Over F t) (b : ∀ t ∈ L', Over F t) (e : ev s L = ev s L') :
    nrm L = nrm L' := by
  have r1 := isRegular_aleph_one.{0}
  have h1 := aleph0_lt_aleph_one.{0}
  have x := (cmp_right h g L L' a b).not.mpr e.not_lt
  have y := (cmp_right h g L' L b a).not.mpr e.symm.not_lt
  rw [cmp_iff r1 h1, not_lt] at x y
  exact (pt_eq_iff r1 h1 L L').mp (le_antisymm y x)

/-- **A point has only one normal name.** -/
theorem nf_inj {A B : Tx I} (a : Nf A) (b : Nf B) (e : ptx r h A = ptx r h B) : A = B := by
  obtain ⟨F, s, g, c, d, -⟩ := three r h A B []
  rw [eq_fine r h g c d, evx_sm, evx_sm] at e
  refine map_inj_on (ev s) (fun x hx y hy exy => ?_) (sm_inj (cmp_right h g) (over_fl c) (over_fl d) a.2 b.2 e)
  have := nrm_of_ev h g (over_fl c x hx) (over_fl d y hy) exy
  rwa [a.1 x hx, b.1 y hy] at this

theorem nx_of {A : Tx I} (a : Nf A) : nx A = A := nf_inj isRegular_aleph_one.{0} aleph0_lt_aleph_one (nx_nf A) a (ptx_nx _ _ A)

theorem normal (p : (times r h).Iter I) : ∃ N, Nf N ∧ ptx r h N = p := by
  obtain ⟨N, rfl⟩ := ptx_onto r h p
  exact ⟨nx N, nx_nf N, ptx_nx r h N⟩

/-! ### One more summand, factor or power -/

theorem nx_snoc {K : Tm I} (hK : nrm K = K) : ∀ A : Tx I, nx A = A → ∃ A0 A1, A = A0 ++ A1 ∧ nx (A ++ [K]) = A0 ++ [K]
  | [], _ => ⟨[], [], rfl, by change put cmp (nrm K) [] = _; rw [hK]; rfl⟩
  | L :: A, n => by
    have N : Nf (L :: A) := n ▸ nx_nf _
    have hL := N.1 L List.mem_cons_self
    obtain ⟨A0, A1, e, e'⟩ := nx_snoc hK A (nx_of ⟨fun M hM => N.1 M (List.mem_cons_of_mem _ hM), (List.pairwise_cons.mp N.2).2⟩)
    have e2 : nx (L :: A ++ [K]) = put cmp L (A0 ++ [K]) := by
      change put cmp (nrm L) (nx (A ++ [K])) = _
      rw [hL, e']
    cases A0 with
    | nil =>
      by_cases l : cmp L K = true
      · exact ⟨[], L :: A, rfl, by rw [e2]; simp [put, l]⟩
      · exact ⟨[L], A, rfl, by rw [e2]; simp [put, l]⟩
    | cons b A0 =>
      have l : cmp L b = false := (List.pairwise_cons.mp N.2).1 b (by rw [e]; simp)
      exact ⟨L :: b :: A0, A1, by rw [e]; rfl, by rw [e2]; simp [put, l]⟩

/-- **One more summand.** -/
theorem add_core {A : Tx I} {K : Tm I} (a : Nf A) (k : nrm K = K) :
    ∃ A0 A1, A = A0 ++ A1 ∧ Nf (A0 ++ [K]) ∧ ptx r h (A0 ++ [K]) = ptx r h (A ++ [K]) := by
  obtain ⟨A0, A1, e, e'⟩ := nx_snoc k A (nx_of a)
  exact ⟨A0, A1, e, e' ▸ nx_nf _, by rw [← e', ptx_nx]⟩

theorem ptx_nrm (L : Tm I) : ptx r h [nrm L] = ptx r h [L] := ptx_eq r h fun F s g _ b => by
  rw [evx_one, evx_one, ev_nrm h g (over_fl b L List.mem_cons_self)]

/-- **One more factor.** -/
theorem mul_core {Q : Tm I} {t : Nm I} (q : nrm Q = Q) (n : nf t = t) :
    ∃ Q0 Q1, Q = Q0 ++ Q1 ∧ nrm (Q0 ++ [t]) = Q0 ++ [t] ∧ ptx r h [Q0 ++ [t]] = ptx r h [Q ++ [t]] := by
  obtain ⟨A0, A1, e, e'⟩ := nrm_snoc n Q q
  exact ⟨A0, A1, e, e' ▸ nrm_idem _, by rw [← e', ptx_nrm]⟩

theorem ptx_mono_app (A B : Tx I) : ptx r h A ≤ ptx r h (A ++ B) := by
  obtain ⟨F, s, g, a, b, -⟩ := three r h A (A ++ B) []
  rw [le_fine r h g a b, evx_append]; exact le_self_add

theorem ptx_mono_one (L M : Tm I) : ptx r h [L] ≤ ptx r h [L ++ M] := by
  obtain ⟨F, s, g, a, b, -⟩ := three r h [L] [L ++ M] []
  rw [le_fine r h g a b, evx_one, evx_one, MainMeasSum.ev_append]
  exact opow_le_opow_right omega0_pos le_self_add

theorem ptx_mono_let (o : Option I) (l m : List ℕ) : ptx r h [[(o, l)]] ≤ ptx r h [[(o, l ++ m)]] := by
  rw [← not_lt, let_lt, MainMeasExp.nlt_iff]
  have : ¬ val.{0} (l ++ m) < val l := not_lt.mpr (by rw [val_append]; exact le_self_add)
  cases o with
  | none => exact this
  | some i => rintro (c | ⟨-, c⟩); exacts [lt_irrefl _ c, this c]

omit [LinearOrder I] in
/-- **One more power.** -/
theorem pow_core {t : Nm I} (n : nf t = t) (j : ℕ) : ∃ l0 l1, t.2 = l0 ++ l1 ∧ mj j t = (t.1, l0 ++ [j]) := by
  obtain ⟨l0, l1, e, e'⟩ := norm_snoc j t.2 (congrArg Prod.snd n)
  exact ⟨l0, l1, e, Prod.ext rfl e'⟩

end

end LogicUnity.CrossRepo.MainMeasPcl
