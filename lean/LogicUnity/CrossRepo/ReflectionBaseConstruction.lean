import LogicUnity.CrossRepo.ReflectionBaseLadder
import LogicUnity.CrossRepo.ReflectionPortConstruction
import Mathlib.Tactic.FinCases

/-! A sufficient lower-world interface for the full two-row base.
Unlike the Clean two-leaf extension it needs a ladder of middle cuts:
the second pin moves the new boundary to the first upper point. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.BaseConstruction

open LogicUnity.TrackA.Raw
open ReflectionCertificates.PortConstruction
open LogicUnity.TrackA.Raw

variable {Ω : Type*} [LinearOrder Ω]

/-- The extra interface beyond the two-leaf port construction. -/
structure MiddleSupply {S : CleanRows.Sys Ω} (P : Reservoir S) where
  Mid : Ω → Prop
  /-- Sample all finitely tested lower and marked requirements at once. -/
  sample : ∀ F : Finset Ω, ∃ u, (∀ x ∈ F, x < u) ∧ Mid u ∧
    (∀ x ∈ F, ∀ y ∈ F, P.Port x y → Triple S x y u) ∧
    (∀ x ∈ F, Mid x → P.Port x u)
  /-- A marked cut can absorb the boundary itself while retaining
  every tested lower fact and port. -/
  cut : ∀ u, Mid u → ∀ F : Finset Ω, ∃ h : Ω → Ω,
    (∀ x ∈ F, h x < u) ∧
    (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
    (∀ x ∈ F, x < u → h x = x) ∧
    (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, Triple S x y z → Triple S (h x) (h y) (h z)) ∧
    (∀ x ∈ F, ∀ y ∈ F, P.Port x y → Triple S (h x) (h y) u)

inductive FactAt {S : CleanRows.Sys Ω} {P : Reservoir S} (M : MiddleSupply P) :
    List (World Ω) → ℕ → Prop
  | old {x y z} : Triple S x y z → FactAt M [lo x,lo y,lo z] 1
  | port {x y} : P.Port x y → FactAt M [lo x,lo y,hi 0] 1
  | marked {x} : M.Mid x → FactAt M [lo x,hi 0,hi 1] 1
  | first : FactAt M [hi 0,hi 1,hi 2] 1
  | second : FactAt M [hi 0,hi 1,hi 2,hi 3] 1

private theorem ll (x y : Ω) : lo x < lo y ↔ x < y := Sum.Lex.inl_lt_inl_iff
private theorem lh (x : Ω) (i : Fin 4) : lo x < hi i := Sum.Lex.inl_lt_inr _ _
private theorem hh (i j : Fin 4) : (hi i : World Ω) < hi j ↔ i < j :=
  Sum.Lex.inr_lt_inr_iff
private theorem not_hl (i : Fin 4) (x : Ω) : ¬ hi i < lo x :=
  not_lt_of_ge (lh x i).le
omit [LinearOrder Ω] in
private theorem lo_split (w : World Ω) : (∃ x, w = lo x) ∨ ∃ i, w = hi i := by
  rcases eq : ofLex w with x | i
  · exact Or.inl ⟨x,congrArg toLex eq⟩
  · exact Or.inr ⟨i,congrArg toLex eq⟩
private theorem below_zero {w : World Ω} (h : w < hi 0) : ∃ x, w = lo x := by
  rcases lo_split w with w | ⟨i,rfl⟩
  · exact w
  · exact False.elim (Nat.not_lt_zero _ ((hh i 0).1 h))

omit [LinearOrder Ω] in
private theorem lo_inj : Function.Injective (lo : Ω → World Ω) :=
  fun _ _ eq => Sum.inl.inj (congrArg ofLex eq)

private noncomputable def lower (F : Finset (World Ω)) : Finset Ω :=
  F.preimage lo lo_inj.injOn

omit [LinearOrder Ω] in
private theorem mem_lower {F : Finset (World Ω)} {x : Ω} : x ∈ lower F ↔ lo x ∈ F :=
  Finset.mem_preimage

private def mapOn (f : Ω → Ω) (g : Fin 4 → World Ω) (w : World Ω) : World Ω :=
  Sum.elim (lo ∘ f) g (ofLex w)

omit [LinearOrder Ω] in
@[simp] private theorem mapOn_lo (f : Ω → Ω) (g : Fin 4 → World Ω) (x : Ω) :
    mapOn f g (lo x) = lo (f x) := rfl
omit [LinearOrder Ω] in
@[simp] private theorem mapOn_hi (f : Ω → Ω) (g : Fin 4 → World Ω) (i : Fin 4) :
    mapOn f g (hi i) = g i := rfl

private structure Good {S : CleanRows.Sys Ω} {P : Reservoir S} (M : MiddleSupply P)
    (F : Finset (World Ω)) (a : World Ω) (h : World Ω → World Ω) : Prop where
  mono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y
  fix : ∀ x ∈ F, x < a → h x = x
  keep : ∀ ys l, FactAt M ys l → (∀ x ∈ ys, x ∈ F) → FactAt M (ys.map h) l

private theorem lower_good {S : CleanRows.Sys Ω} {P : Reservoir S} {M : MiddleSupply P}
    (F : Finset (World Ω)) (small : ∀ x ∈ F, ∃ y, x = lo y)
    {a b : Ω} {h : Ω → Ω} (H : FiniteReflect (Triple S) a b (lower F) h) :
    Good M F (lo a) (mapOn h hi) := by
  obtain ⟨hm,hf,_,hk⟩ := H
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy xy
    obtain ⟨x,rfl⟩ := small x hx
    obtain ⟨y,rfl⟩ := small y hy
    exact (ll ..).2 (hm x (mem_lower.2 hx) y (mem_lower.2 hy) ((ll ..).1 xy))
  · intro x hx lt
    obtain ⟨x,rfl⟩ := small x hx
    simp only [mapOn_lo, hf x (mem_lower.2 hx) ((ll ..).1 lt)]
  · intro xs l fact ins
    cases fact with
    | old f =>
      simpa only [List.map_cons,List.map_nil,mapOn_lo] using
        (FactAt.old (M := M) (hk _ (mem_lower.2 (ins _ (by simp)))
          _ (mem_lower.2 (ins _ (by simp))) _ (mem_lower.2 (ins _ (by simp))) f))
    | port f =>
      obtain ⟨_,eq⟩ := small (hi 0) (ins _ (by simp))
      cases congrArg ofLex eq
    | marked f =>
      obtain ⟨_,eq⟩ := small (hi 0) (ins _ (by simp))
      cases congrArg ofLex eq
    | first =>
      obtain ⟨_,eq⟩ := small (hi 0) (ins _ (by simp))
      cases congrArg ofLex eq
    | second =>
      obtain ⟨_,eq⟩ := small (hi 0) (ins _ (by simp))
      cases congrArg ofLex eq

private theorem at_marked {S : CleanRows.Sys Ω} {P : Reservoir S} (M : MiddleSupply P)
    {u : Ω} (U : M.Mid u) (F : Finset (World Ω))
    (before : ∀ x ∈ F, x < hi 1) :
    ∃ h, Good M F (lo u) h ∧ h (hi 0) = lo u := by
  obtain ⟨g,gbound,gm,gf,gold,gport⟩ := M.cut u U (lower F)
  let h : World Ω → World Ω := mapOn g (fun _ => lo u)
  have zero (i : Fin 4) (hm : hi i ∈ F) : i = 0 := by
    have x := (hh ..).1 (before _ hm)
    omega
  refine ⟨h,⟨?_,?_,?_⟩,rfl⟩
  · intro x hx y hy xy
    rcases lo_split x with ⟨x,rfl⟩ | ⟨i,rfl⟩ <;> rcases lo_split y with ⟨y,rfl⟩ | ⟨j,rfl⟩
    · exact (ll ..).2 (gm x (mem_lower.2 hx) y (mem_lower.2 hy) ((ll ..).1 xy))
    · exact (ll ..).2 (gbound x (mem_lower.2 hx))
    · exact False.elim (not_hl i y xy)
    · exact False.elim ((ne_of_lt ((hh ..).1 xy)) ((zero i hx).trans (zero j hy).symm))
  · intro x hx xu
    rcases lo_split x with ⟨x,rfl⟩ | ⟨i,rfl⟩
    · exact congrArg lo (gf x (mem_lower.2 hx) ((ll ..).1 xu))
    · exact False.elim (not_hl i u xu)
  · intro xs l fact ins
    have hf (i : Fin 4) (H : hi i ∈ F) : i < 1 := (hh ..).1 (before _ H)
    cases fact with
    | old f =>
      simpa only [h,List.map_cons,List.map_nil,mapOn_lo] using
        (FactAt.old (M := M)
          (gold _ (mem_lower.2 (ins _ (by simp))) _ (mem_lower.2 (ins _ (by simp)))
            _ (mem_lower.2 (ins _ (by simp))) f))
    | port f =>
      simpa only [h,List.map_cons,List.map_nil,mapOn_lo,mapOn_hi] using
        (FactAt.old (M := M) (gport _ (mem_lower.2 (ins _ (by simp)))
          _ (mem_lower.2 (ins _ (by simp))) f))
    | marked f => exact False.elim ((lt_irrefl _) (hf 1 (ins _ (by simp))))
    | first => exact False.elim ((by decide : ¬ (2 : Fin 4) < 1) (hf 2 (ins _ (by simp))))
    | second => exact False.elim ((by decide : ¬ (3 : Fin 4) < 1) (hf 3 (ins _ (by simp))))

private def upper (u : Ω) (i : Fin 4) : World Ω :=
  if i = 0 then lo u else hi (i-1)

private theorem upper_strict (u : Ω) {i j : Fin 4} (ij : i < j) :
    upper u i < upper u j := by
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact lh u 0
  · exact lh u 1
  · exact lh u 2
  · exact (hh 0 1).2 (by decide)
  · exact (hh 0 2).2 (by decide)
  · exact (hh 1 2).2 (by decide)

private theorem upper_good {S : CleanRows.Sys Ω} {P : Reservoir S} (M : MiddleSupply P)
    (F : Finset (World Ω)) (before : ∀ x ∈ F, x < hi 3) :
    ∃ h, Good M F (hi 0) h ∧ h (hi 1) = hi 0 ∧ h (hi 2) = hi 1 := by
  obtain ⟨u,above,um,ports,ladder⟩ := M.sample (lower F)
  let h := mapOn id (upper u)
  refine ⟨h,⟨?_,?_,?_⟩,rfl,rfl⟩
  · intro x hx y hy xy
    rcases lo_split x with ⟨x,rfl⟩ | ⟨i,rfl⟩ <;> rcases lo_split y with ⟨y,rfl⟩ | ⟨j,rfl⟩
    · exact xy
    · change lo x < upper u j
      unfold upper
      split_ifs
      · exact (ll ..).2 (above x (mem_lower.2 hx))
      · exact lh .. 
    · exact False.elim (not_hl i y xy)
    · exact upper_strict _ ((hh ..).1 xy)
  · intro x hx xa
    obtain ⟨x,rfl⟩ := below_zero xa
    rfl
  · intro xs l fact ins
    cases fact with
    | old f => exact FactAt.old f
    | port f =>
      exact FactAt.old (ports _ (mem_lower.2 (ins _ (by simp)))
        _ (mem_lower.2 (ins _ (by simp))) f)
    | marked f => exact FactAt.port (ladder _ (mem_lower.2 (ins _ (by simp))) f)
    | first => exact FactAt.marked um
    | second => exact False.elim (lt_irrefl _ (before _ (ins _ (by simp))))

private def Restores {S : CleanRows.Sys Ω} {P : Reservoir S} (M : MiddleSupply P)
    (xs : List (World Ω)) (l : ℕ) (F : Finset (World Ω)) : Prop :=
  ∃ h : World Ω → World Ω, (∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z) ∧
    (∀ y ∈ F, (∀ z ∈ xs, y < z) → h y = y) ∧
    (∀ i a b, xs[i]? = some a → xs[i+l]? = some b → b ∈ F → h b = a) ∧
    (∀ ys m, FactAt M ys m → (∀ y ∈ ys, y ∈ F) → FactAt M (ys.map h) m)

private theorem pair_restores {S : CleanRows.Sys Ω} {P : Reservoir S} {M : MiddleSupply P}
    {F : Finset (World Ω)} {a b : World Ω} {h : World Ω → World Ω}
    (H : Good M F a h) (pin : b ∈ F → h b = a) : Restores M [a,b] 1 F := by
  refine ⟨h,H.mono,fun x hx lt => H.fix x hx (lt _ (by simp)),?_,H.keep⟩
  intro i x y hx hy yy
  cases i with
  | zero =>
    have ex : a = x := Option.some.inj hx
    have ey : b = y := Option.some.inj hy
    subst x
    subst y
    exact pin yy
  | succ i => cases i <;> simp at hy

private theorem chain_restores {S : CleanRows.Sys Ω} {P : Reservoir S} {M : MiddleSupply P}
    {F : Finset (World Ω)} {a b c : World Ω} {h : World Ω → World Ω}
    (H : Good M F a h) (pin : h b = a) (pin₂ : h c = b) : Restores M [a,b,c] 1 F := by
  refine ⟨h,H.mono,fun x hx lt => H.fix x hx (lt _ (by simp)),?_,H.keep⟩
  intro i x y hx hy _
  cases i with
  | zero =>
    have ex : a = x := Option.some.inj hx
    have ey : b = y := Option.some.inj hy
    rwa [← ex, ← ey]
  | succ i =>
    cases i with
    | zero =>
      have ex : b = x := Option.some.inj hx
      have ey : c = y := Option.some.inj hy
      rwa [← ex, ← ey]
    | succ j => cases j <;> simp at hy

private theorem restore {S : CleanRows.Sys Ω} {P : Reservoir S} {M : MiddleSupply P}
    {ys : List (World Ω)} {l : ℕ} (A : FactAt M ys l) :
    ∀ xs top, ys = xs ++ [top] →
      ∀ F, (∀ x ∈ F, x < top) → Restores M xs l F := by
  classical
  cases A with
  | old f =>
    intro xs top eq F before
    have ex := congrArg List.dropLast eq
    have et := congrArg List.getLast? eq
    simp at ex et
    subst xs
    subst top
    have small (x) (hx : x ∈ F) : ∃ z, x = lo z := by
      rcases lo_split x with left | ⟨i,rfl⟩
      · exact left
      · exact False.elim (not_hl _ _ (before _ hx))
    have cut (x) (hx : x ∈ lower F) : x < _ := (ll ..).1 (before _ (mem_lower.1 hx))
    obtain ⟨h,H⟩ := lower_reflect S (P.ordered f).1 f (lower F) cut
    exact pair_restores (lower_good F small H) (fun bx => congrArg lo (H.2.2.1 (mem_lower.2 bx)))
  | port f =>
    intro xs top eq F before
    have ex := congrArg List.dropLast eq
    have et := congrArg List.getLast? eq
    simp at ex et
    subst xs
    subst top
    obtain ⟨h,H⟩ := P.reflect f (lower F)
    exact pair_restores (lower_good F (fun x hx => below_zero (before x hx)) H)
      (fun bx => congrArg lo (H.2.2.1 (mem_lower.2 bx)))
  | marked f =>
    intro xs top eq F before
    have ex := congrArg List.dropLast eq
    have et := congrArg List.getLast? eq
    simp at ex et
    subst xs
    subst top
    obtain ⟨h,H,p⟩ := at_marked M f F before
    exact pair_restores H (fun _ => p)
  | first =>
    intro xs top eq F before
    have ex := congrArg List.dropLast eq
    have et := congrArg List.getLast? eq
    simp at ex et
    subst xs
    subst top
    obtain ⟨h,H,p,_⟩ := upper_good M F (fun x hx => (before _ hx).trans ((hh ..).2 (by decide)))
    exact pair_restores H (fun _ => p)
  | second =>
    intro xs top eq F before
    have ex := congrArg List.dropLast eq
    have et := congrArg List.getLast? eq
    simp at ex et
    subst xs
    subst top
    obtain ⟨h,H,p,q⟩ := upper_good M F before
    exact chain_restores H p q

theorem step_one {S : CleanRows.Sys Ω} {P : Reservoir S} {M : MiddleSupply P}
    {xs : List (World Ω)} {l : ℕ} (A : FactAt M xs l) : l = 1 := by cases A <;> rfl

/-- The supplied port ladder is sufficient for the actual full base. -/
noncomputable def baseSystem {S : CleanRows.Sys Ω} {P : Reservoir S} (M : MiddleSupply P) :
    Sys (World Ω) where
  Fact := FactAt M
  reflect := fun xs c _ A F below => restore A xs c rfl F below
  pointer := by
    intro _ _ _ _ _ _ _ A
    exact False.elim ((by decide : (3 : ℕ) ≠ 1) (step_one A))

theorem base_cert {S : CleanRows.Sys Ω} {P : Reservoir S} (M : MiddleSupply P) :
    ∃ θ : ℕ → World Ω, Cert (baseSystem M) base θ := by
  let θ (i : ℕ) : World Ω := hi ⟨i%4,Nat.mod_lt _ (by decide)⟩
  refine ⟨θ,?_,?_⟩
  · intro i j ij bound
    have lt : j < 4 := by simpa [base] using Nat.lt_succ_of_le bound
    have il := ij.trans lt
    apply (hh ..).2
    change i%4 < j%4
    rwa [Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt lt]
  · intro row hr
    simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact FactAt.first
    · exact FactAt.second

end LogicUnity.CrossRepo.ReflectionCertificates.BaseConstruction

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BaseConstruction.base_cert
