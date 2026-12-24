import LogicUnity.CrossRepo.RoadWeakBaseKcnSen
/-! Second reading of `RoadWeakBaseKcn*`: the hypothesis and the conclusion unfolded, with a term type of its own on ℕ. -/
set_option autoImplicit false
namespace AudKcn
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni RCA0 Ktc Kcn

/-- Terms over one constant, one symbol with one place, one with three. -/
inductive T3
  | c
  | g (x : T3)
  | f (x y z : T3)
/-- The embedding, by recursion on the second term, without the inductive type of C. -/
def le : T3 → T3 → Prop
  | s, .c => s = .c
  | s, .g y => le s y ∨ ∃ x, s = .g x ∧ le x y
  | s, .f a b d => le s a ∨ le s b ∨ le s d ∨ ∃ x y z, s = .f x y z ∧ le x a ∧ le y b ∧ le z d
def T3.toK : T3 → KTm
  | .c => .c
  | .g x => .g x.toK
  | .f x y z => .f x.toK y.toK z.toK
theorem nohk : ∀ t : T3, t.toK.NoHK
  | .c => trivial
  | .g x => nohk x
  | .f x y z => ⟨nohk x, nohk y, nohk z⟩
theorem of_nohk : ∀ s : KTm, s.NoHK → ∃ t : T3, t.toK = s
  | .c, _ => ⟨.c, rfl⟩
  | .g x, h => by obtain ⟨t, e⟩ := of_nohk x h; exact ⟨.g t, by rw [← e]; rfl⟩
  | .h _ _, h => h.elim
  | .k _ _, h => h.elim
  | .f x y z, h => by
      obtain ⟨a, e⟩ := of_nohk x h.1; obtain ⟨b, e'⟩ := of_nohk y h.2.1; obtain ⟨d, e''⟩ := of_nohk z h.2.2
      exact ⟨.f a b d, by rw [← e, ← e', ← e'']; rfl⟩
theorem le_iff' : ∀ t s : T3, le s t ↔ KTm.Le s.toK t.toK
  | .c, s => ⟨fun h => by rw [show s = .c from h]; exact .c, fun h => by cases s <;> first | rfl | (simp only [T3.toK] at h; cases h)⟩
  | .g y, s => ⟨fun h => by
        rcases h with h | ⟨x, rfl, h⟩
        · exact .g1 ((le_iff' y s).mp h)
        · exact .g ((le_iff' y x).mp h),
      fun h => by
        generalize e : s.toK = u at h
        simp only [T3.toK] at h
        cases h with
        | g h => cases s <;> simp only [T3.toK, reduceCtorEq, KTm.g.injEq] at e; subst e; exact .inr ⟨_, rfl, (le_iff' y _).mpr h⟩
        | g1 h => subst e; exact .inl ((le_iff' y s).mpr h)⟩
  | .f a b d, s => ⟨fun h => by
        rcases h with h | h | h | ⟨x, y, z, rfl, h1, h2, h3⟩
        · exact .f1 ((le_iff' a s).mp h)
        · exact .f2 ((le_iff' b s).mp h)
        · exact .f3 ((le_iff' d s).mp h)
        · exact .f ((le_iff' a x).mp h1) ((le_iff' b y).mp h2) ((le_iff' d z).mp h3),
      fun h => by
        generalize e : s.toK = u at h
        simp only [T3.toK] at h
        cases h with
        | f h1 h2 h3 =>
          cases s <;> simp only [T3.toK, reduceCtorEq, KTm.f.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          exact .inr (.inr (.inr ⟨_, _, _, rfl, (le_iff' a _).mpr h1, (le_iff' b _).mpr h2, (le_iff' d _).mpr h3⟩))
        | f1 h => subst e; exact .inl ((le_iff' a s).mpr h)
        | f2 h => subst e; exact .inr (.inl ((le_iff' b s).mpr h))
        | f3 h => subst e; exact .inr (.inr (.inl ((le_iff' d s).mpr h)))⟩
/-- **What `gfSent` says in ℕ**, with the own type. -/
theorem gf_nat : Tru standard gfSent ↔ ∀ s : ℕ → T3, ∃ i j, i < j ∧ le (s i) (s j) := by
  rw [gf_std]
  constructor
  · intro w s
    obtain ⟨i, j, l, e⟩ := w (fun n => (s n).toK) fun n => nohk _
    exact ⟨i, j, l, (le_iff' _ _).mpr e⟩
  · intro w s o
    choose t e using fun n => of_nohk (s n) (o n)
    obtain ⟨i, j, l, h⟩ := w t
    exact ⟨i, j, l, by rw [← e i, ← e j]; exact (le_iff' _ _).mp h⟩
/-- The hypothesis: the codes are the prints of their own canonical sources; covering is the embedding of the trees of the parsed sources. -/
theorem covc_unf (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 covcSent ↔ ∀ F : Set 𝔐.N, ∀ f : IsFun F, (∀ n, prs (f.val n) ≠ 0 ∧ prt (srcT (f.val n)) = f.val n) →
    ∃ i j, i < j ∧ (prs (f.val i) ≠ 0 ∧ prs (f.val j) ≠ 0 ∧ Emb (sh (srcT (f.val i))) (sh (srcT (f.val j)))) := tru_covcSent 𝔐
theorem closed : Prv RCA (covcSent ⟹ gfSent) ∧ Prv RCA (covcSent ⟹ cfSent) ∧ Prv RCA (ntSent ⟹ covcSent) ∧ Tru standard gfSent := ⟨covc_gf_prv, covc_cf_prv, nt_covc_prv, gfSent_nat⟩
#print axioms gf_nat
#print axioms covc_unf
#print axioms closed
#print axioms covc_between
#print axioms J_can
#print axioms Z_refl
#print axioms tm_red
end AudKcn
