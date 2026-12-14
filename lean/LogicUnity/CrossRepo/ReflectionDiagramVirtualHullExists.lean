import LogicUnity.CrossRepo.ReflectionDiagramVirtualHull
import LogicUnity.CrossRepo.ReflectionFiniteArityHull

/-! A countable family of finitary operations witnesses exact diagram-game
closure. Its indices are only formula codes, move kinds, and list lengths. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual

open FirstOrder FirstOrder.Language DiagramRecursion DiagramGame DiagramElementaryGame
open Cardinal Set

universe u
variable {Ω : Type u} [LinearOrder Ω]

private def codeSymbol (s : DiagramLanguage.language.Symbols) : ℕ × ℕ × Bool :=
  match s with
  | .inl ⟨_,f⟩ => Empty.elim f
  | .inr ⟨_,.lt⟩ => (0,0,false)
  | .inr ⟨n,.row _ l⟩ => (n,l,true)

private instance : Countable DiagramLanguage.language.Symbols := by
  apply Function.Injective.countable (f := codeSymbol)
  intro x y eq
  rcases x with ⟨_,f⟩ | ⟨_,r⟩
  · exact Empty.elim f
  rcases y with ⟨_,f⟩ | ⟨_,s⟩
  · exact Empty.elim f
  cases r <;> cases s <;> simp_all [codeSymbol]
  obtain ⟨rfl,rfl⟩ := eq
  rfl

private abbrev FormulaIndex := Σ n, DiagramLanguage.language.BoundedFormula Empty (n+1)

private instance : Countable FormulaIndex := by
  apply Function.Injective.countable (f := fun s : FormulaIndex =>
    (⟨s.1+1,s.2⟩ : Σ n, DiagramLanguage.language.BoundedFormula Empty n))
  rintro ⟨i,φ⟩ ⟨j,ψ⟩ h
  have eq : i = j := Nat.succ.inj (congrArg Sigma.fst h)
  subst j
  cases (Sigma.mk.inj h).2.eq
  rfl

private abbrev GameIndex := Bool × ℕ × ℕ × ℕ × Bool  -- view, step, row length, state length, trap
private abbrev Op := (Bool × FormulaIndex) ⊕ GameIndex

private abbrev Arg : Op → Type
  | .inl (_,⟨n,_⟩) => Option (Fin n)
  | .inr (_,_,n,k,_) => Fin 4 ⊕ (Fin n ⊕ (Fin k × Bool))

private instance (p : Op) : Fintype (Arg p) := by
  rcases p with ⟨mode,n,φ⟩ | ⟨mode,l,n,k,trap⟩
  · exact inferInstanceAs (Fintype (Option (Fin n)))
  · exact inferInstanceAs (Fintype (Fin 4 ⊕ (Fin n ⊕ (Fin k × Bool))))

private noncomputable def chooseView (R : Data Ω) (mode : Bool) {n : ℕ}
    (φ : DiagramLanguage.language.BoundedFormula Empty (n+1)) (d : Ω) (x : Fin n → Ω) :
    Finset Ω := by
  classical
  letI := DiagramLanguage.structureOf (view R d mode)
  exact if bd : ∀ i, x i ≤ d then
    if has : ∃ w : Point d, φ.Realize default (Fin.snoc (fun i => ⟨x i,bd i⟩) w) then
      {has.choose.val}
    else ∅
  else ∅

private noncomputable def chooseTrap {e c : Ω}
    (G : Arena (Position (Point e) (Point c)) (Point e) (Point c))
    (s : Position (Point e) (Point c)) : Finset Ω := by
  classical
  exact if h : s ∈ (losing_obstruction G).marked ∧ G.legal s then
    {((losing_obstruction G).trap s h.1 h.2).choose.val}
  else ∅

private noncomputable def chooseMove {e c : Ω}
    (G : Arena (Position (Point e) (Point c)) (Point e) (Point c))
    (s : Position (Point e) (Point c)) (x : Ω) : Finset Ω := by
  classical
  exact if h : ¬ Losing G s ∧ x ≤ e then
    {((not_losing_support G s h.1).2 ⟨x,h.2⟩).choose.val}
  else ∅

private noncomputable def chooseGame (R : Data Ω) (mode : Bool) (l : ℕ) (a e c : Ω)
    (xs : List Ω) {k : ℕ} (left right : Fin k → Ω) (trap : Bool) (q : Ω) : Finset Ω := by
  classical
  let G := request (view R e mode) (view R c mode) a xs l
  exact if b : (∀ i, left i ≤ e) ∧ (∀ i, right i ≤ c) then
    let s : Position (Point e) (Point c) :=
      List.ofFn (fun i => (⟨left i,b.1 i⟩,⟨right i,b.2 i⟩))
    if trap then chooseTrap G s else chooseMove G s q
  else ∅

private noncomputable def operation (R : Data Ω) : ∀ p, (Arg p → Ω) → Finset Ω
  | .inl (mode,⟨_,φ⟩), f => chooseView R mode φ (f none) (f ∘ some)
  | .inr (mode,l,_,_,trap), f => chooseGame R mode l
    (f (.inl 0)) (f (.inl 1)) (f (.inl 2)) (List.ofFn (fun i => f (.inr (.inl i))))
    (fun i => f (.inr (.inr (i,false)))) (fun i => f (.inr (.inr (i,true)))) trap (f (.inl 3))

private def OpsClosed (R : Data Ω) (A : Set Ω) : Prop :=
  ∀ p f, (∀ i, f i ∈ A) → ∀ y ∈ operation R p f, y ∈ A

private theorem viewClosed_of_ops {R : Data Ω} {A : Set Ω} (H : OpsClosed R A) :
    ViewClosed R A := by
  classical
  intro d mode
  letI := DiagramLanguage.structureOf (view R d.val mode)
  intro n φ x a good
  let p : Op := .inl (mode,⟨n,φ⟩)
  let f : Arg p → Ω := fun i => i.elim d.val (fun j => (pointIn (x j)).val)
  have inside (i : Arg p) : f i ∈ A := by
    change Option (Fin n) at i
    cases i with
    | none => exact d.prop
    | some j => exact (x j).val.prop
  have bd (i : Fin n) : (pointIn (x i)).val ≤ d.val := (pointIn (x i)).prop
  have has : ∃ w : Point d.val, φ.Realize default
      (Fin.snoc (fun i => ⟨(pointIn (x i)).val,bd i⟩) w) := ⟨a,good⟩
  have keep : has.choose.val ∈ A := H p f inside _ (by
    change has.choose.val ∈ chooseView R mode φ d.val (fun i => (pointIn (x i)).val)
    rw [chooseView,dif_pos bd,dif_pos has]
    simp)
  exact ⟨⟨⟨has.choose.val,keep⟩,has.choose.prop⟩,has.choose_spec⟩

private theorem game_choice_retained {R : Data Ω} {A : Set Ω} (H : OpsClosed R A)
    (a e c : A) (xs : List A) (l : ℕ) (mode trap : Bool)
    (s : Position (Point e) (Point c)) (q : A) {y : Ω}
    (w : y ∈ if trap then chooseTrap (upperGame R a e c xs l mode) (liftPos s)
      else chooseMove (upperGame R a e c xs l mode) (liftPos s) q.val) : y ∈ A := by
  classical
  let p : Op := .inr (mode,l,xs.length,s.length,trap)
  let fixed : Fin 4 → A := ![a,e,c,q]
  let f' : Arg p → A :=
    Sum.elim fixed (Sum.elim xs.get (fun ij => if ij.2 then
      (s.get ij.1).2.val else (s.get ij.1).1.val))
  let f := Subtype.val ∘ f'
  apply H p f (fun i => (f' i).prop) y
  let left (i : Fin s.length) := (s.get i).1.val.val
  let right (i : Fin s.length) := (s.get i).2.val.val
  have bd : (∀ i, left i ≤ e.val) ∧ (∀ i, right i ≤ c.val) :=
    ⟨fun i => (s.get i).1.prop,fun i => (s.get i).2.prop⟩
  have row_eq : List.ofFn (fun i => (xs.get i).val) = xs.map Subtype.val := by
    change List.ofFn (Subtype.val ∘ xs.get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  have state_eq : List.ofFn (fun i => (⟨left i,bd.1 i⟩,⟨right i,bd.2 i⟩)) = liftPos s := by
    unfold liftPos
    change List.ofFn ((fun p : Point e × Point c => (pointIn p.1,pointIn p.2)) ∘ s.get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  change y ∈ chooseGame R mode l a.val e.val c.val
    (List.ofFn (fun i => (xs.get i).val)) left right trap q.val
  rw [row_eq,chooseGame,dif_pos bd,state_eq]
  exact w

private theorem closed_of_ops {R : Data Ω} {A : Set Ω} (H : OpsClosed R A) : Closed R A := by
  classical
  refine ⟨viewClosed_of_ops H,?_⟩
  intro a e c xs l mode
  let G := upperGame R a e c xs l mode
  constructor
  · intro s live q
    have good : ¬ Losing G (liftPos s) ∧ q.val.val ≤ e.val := ⟨live,q.prop⟩
    let ans := (not_losing_support G (liftPos s) good.1).2 ⟨q.val.val,good.2⟩
    have keep : ans.choose.val ∈ A :=
      game_choice_retained H a e c xs l mode false s q.val (by
        change ans.choose.val ∈ chooseMove G (liftPos s) q.val.val
        rw [chooseMove,dif_pos good]
        simp)
    exact ⟨⟨⟨ans.choose.val,keep⟩,ans.choose.prop⟩,ans.choose_spec⟩
  · intro s dead legal
    have bad : liftPos s ∈ (losing_obstruction G).marked ∧ G.legal (liftPos s) := ⟨dead,legal⟩
    let req := (losing_obstruction G).trap (liftPos s) bad.1 bad.2
    have keep : req.choose.val ∈ A :=
      game_choice_retained H a e c xs l mode true s e (by
        change req.choose.val ∈ chooseTrap G (liftPos s)
        rw [chooseTrap,dif_pos bad]
        simp)
    exact ⟨⟨⟨req.choose.val,keep⟩,req.choose.prop⟩,fun r => req.choose_spec (pointIn r)⟩

/-- Exact game closure from the same ordinary small Skolem hull used for
the ternary result, without a rank sort or preservation assumed in advance. -/
theorem exists_closed_hull (R : Data Ω) {b : Ω} {B : Set Ω} {c : Cardinal.{u}}
    (reg : c.IsRegular) (unc : ℵ₀ < c) (loc : ∀ x < b, #(Iio x) < c)
    (seed : #B < c) :
    ∃ A : Set Ω, B ⊆ A ∧ #A < c ∧ Closed R A ∧
      (∀ x ∈ A, x < b → ∀ y < x, y ∈ A) := by
  classical
  let Arg' (k : ULift.{u} Op) := Arg k.down
  letI (k : ULift.{u} Op) : Fintype (Arg' k) := inferInstanceAs (Fintype (Arg k.down))
  have small : #(ULift.{u} Op) ≤ ℵ₀ := mk_le_aleph0
  obtain ⟨A,bin,smallA,ops,down⟩ := ReflectionSmallHull.exists_typed_hull (Arg := Arg')
    (fun k => operation R k.down) reg unc small loc seed
  exact ⟨A,bin,smallA,closed_of_ops (fun k => ops ⟨k⟩),down⟩

variable [WellFoundedLT Ω]

/-- A countable part of any full virtual ordinal diagram has an exact
countable realization in the original canonical system, for both
positive and negative rows. In particular the carrier can be made
countable without assuming that its large original rows had actual maps. -/
theorem exists_countable_exact [Nonempty Ω] {B : Set Ω} (small : B.Countable) :
    ∃ A : Set Ω, B ⊆ A ∧ Countable A ∧
      induced (DiagramVirtual.Fact (Ω := Ω)) A = DiagramRecursion.Fact := by
  classical
  let b : Ω := wellFounded_lt.min Set.univ Set.univ_nonempty
  let c : Cardinal.{u} := Order.succ ℵ₀
  have reg : c.IsRegular := Cardinal.isRegular_succ le_rfl
  have uncountable : ℵ₀ < c := Order.lt_succ _
  have loc : ∀ x < b, #(Iio x) < c := by
    intro x hx
    exact False.elim (wellFounded_lt.not_lt_min Set.univ (Set.mem_univ x) hx)
  have seed : #B < c := (mk_le_aleph0_iff.mpr small).trans_lt uncountable
  obtain ⟨A,bin,size,hull,-⟩ := exists_closed_hull (DiagramVirtual.Fact (Ω := Ω))
    reg uncountable loc seed
  have countable : Countable A := mk_le_aleph0_iff.mp (Order.lt_succ_iff.mp size)
  exact ⟨A,bin,countable,induced_ordinary hull⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual.exists_closed_hull

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual.exists_countable_exact
