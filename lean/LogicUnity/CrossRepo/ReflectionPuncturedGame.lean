import LogicUnity.CrossRepo.ReflectionPumpDouble

/-! Removing the least point costs two extra rounds: name it and
ensure the responder is least, then play only above it. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PuncturedGame

open Ordinal Order TaggedSumGame PumpConcatenation AllFiniteScales PoweredCuts
abbrev O := Ordinal.{0}

abbrev Above {X : Type*} [LT X] (a : X) := {x : X // a<x}

def aboveRows {X : Type*} [LT X] (R : List X → ℕ → Prop) (x : X)
    (xs : List (Above x)) (l : ℕ) : Prop := R (xs.map Subtype.val) l

private theorem cons_snoc {X : Type*} (u : X) {n : ℕ} (a : Fin n → X) (v : X) :
    (Fin.snoc (Fin.cons u a) v : Fin (n+2) → X) =
      Fin.cons (α:=fun _ : Fin (n+2) => X) u (Fin.snoc a v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [show (Fin.last n).succ=Fin.last (n+1) from Fin.ext rfl]
    · rw [show k.castSucc.succ=k.succ.castSucc from Fin.ext rfl]
      simp only [Fin.snoc_castSucc,Fin.cons_succ]
      rw [←show k.castSucc.succ=k.succ.castSucc from Fin.ext rfl,Fin.cons_succ,Fin.snoc_castSucc]

theorem restrict_above {X Y : Type*} [LT X] [LT Y]
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop} {d n : ℕ}
    {u : X} {v : Y} {a : Fin n → Above u} {b : Fin n → Above v}
    (g : Game R S d (Fin.cons u (Subtype.val ∘ a)) (Fin.cons v (Subtype.val ∘ b))) :
    Game (aboveRows R u) (aboveRows S v) d a b := by
  have atoms {d n} {a : Fin n → Above u} {b : Fin n → Above v}
      (g : Game R S d (Fin.cons u (Subtype.val ∘ a)) (Fin.cons v (Subtype.val ∘ b))) :
      Atomic (aboveRows R u) (aboveRows S v) a b := by
    refine ⟨?_,?_,?_⟩
    · intro i j
      have e := g.atomic.1 i.succ j.succ
      simpa [Subtype.ext_iff] using e
    · intro i j
      exact g.atomic.2.1 i.succ j.succ
    · intro k l ids
      have p := g.atomic.2.2 k l (Fin.succ ∘ ids)
      simp only [aboveRows,List.map_ofFn]
      exact p
  induction d generalizing n with
  | zero => exact atoms g
  | succ d ih =>
    refine ⟨atoms g,?_,?_⟩
    · intro x
      obtain ⟨y,gg⟩ := g.2.1 x.val
      have hy := (gg.atomic.2.1 0 (Fin.last (n+1))).mp (by
        have ez : (0:Fin (n+2))=(0:Fin (n+1)).castSucc := Fin.ext rfl
        rw [ez]; simpa using x.prop)
      have vy : v<y := by
        have ez : (0:Fin (n+2))=(0:Fin (n+1)).castSucc := Fin.ext rfl
        rw [ez] at hy
        simpa using hy
      let y' : Above v := ⟨y,vy⟩
      refine ⟨y',ih ?_⟩
      simpa only [cons_snoc,Fin.comp_snoc,y'] using gg
    · intro y
      obtain ⟨x,gg⟩ := g.2.2 y.val
      have hx := (gg.atomic.2.1 0 (Fin.last (n+1))).mpr (by
        have ez : (0:Fin (n+2))=(0:Fin (n+1)).castSucc := Fin.ext rfl
        rw [ez]; simpa using y.prop)
      have ux : u<x := by
        have ez : (0:Fin (n+2))=(0:Fin (n+1)).castSucc := Fin.ext rfl
        rw [ez] at hx
        simpa using hx
      let x' : Above u := ⟨x,ux⟩
      refine ⟨x',ih ?_⟩
      simpa only [cons_snoc,Fin.comp_snoc,x'] using gg

theorem puncture {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop} {d : ℕ}
    (u : X) (v : Y) (lu : ∀ x, u≤x) (lv : ∀ y, v≤y)
    (g : Game R S (d+2) Fin.elim0 Fin.elim0) :
    Game (aboveRows R u) (aboveRows S v) d Fin.elim0 Fin.elim0 := by
  obtain ⟨y,gg⟩ := g.2.1 u
  have eq : y=v := by
    by_contra! ne
    have lt := lt_of_le_of_ne (lv y) (Ne.symm ne)
    obtain ⟨x,p⟩ := gg.2.2 v
    have ux := p.atomic.2.1 (Fin.last 1) (Fin.castSucc (Fin.last 0))
    simp only [Fin.snoc_last,Fin.snoc_castSucc] at ux
    exact (not_lt_of_ge (lu x)) (ux.mpr lt)
  subst y
  apply restrict_above
  have ea : (Fin.snoc (Fin.elim0 : Fin 0 → X) u) = Fin.cons (α:=fun _ : Fin 1 => X) u (Subtype.val ∘ (Fin.elim0 : Fin 0 → Above u)) := by
    funext i
    have ie : i=Fin.last 0 := Fin.ext (by have h := i.isLt; change i.val=0; omega)
    subst i
    rfl
  have eb : (Fin.snoc (Fin.elim0 : Fin 0 → Y) v) = Fin.cons (α:=fun _ : Fin 1 => Y) v (Subtype.val ∘ (Fin.elim0 : Fin 0 → Above v)) := by
    funext i
    have ie : i=Fin.last 0 := Fin.ext (by have h := i.isLt; change i.val=0; omega)
    subst i
    rfl
  rw [←ea,←eb]
  exact gg.weaken

def PuncturedRows (c : O) (xs : List (Set.Ioo (0:O) c)) (l : ℕ) : Prop := Fact (xs.map Subtype.val) l

noncomputable def puncturedIso {c : O} (cp : 0<c) :
    RowIso (aboveRows (OpenRows c) (⟨0,cp⟩ : Set.Iio c)) (PuncturedRows c) where
  equiv := ⟨fun x => ⟨x.val.val,x.prop,x.val.prop⟩,
    fun x => ⟨⟨x.val,x.prop.2⟩,x.prop.1⟩,fun _ => rfl,fun _ => rfl⟩
  order _ _ := Iff.rfl
  rows xs l := by
    unfold aboveRows OpenRows PuncturedRows
    rw [List.map_map,List.map_map]
    rfl

theorem punctured_open {u v : O} {d : ℕ} (up : 0<u) (vp : 0<v)
    (g : Game (OpenRows u) (OpenRows v) (d+2) Fin.elim0 Fin.elim0) :
    Game (PuncturedRows u) (PuncturedRows v) d Fin.elim0 Fin.elim0 :=
  unpointed_transport (puncturedIso up) (puncturedIso vp)
    (puncture ⟨0,up⟩ ⟨0,vp⟩ (fun x => show (0:O)≤x.val from zero_le) (fun x => show (0:O)≤x.val from zero_le) g)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PuncturedGame

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PuncturedGame.punctured_open
