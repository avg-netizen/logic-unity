import LogicUnity.CrossRepo.StepwiseCollapsingSyntax

/-! A kernel-checked interpretation of the uniform
stepwise comparator. The ordinal collapsing facts
are explicit premises from the source theory, not
axioms added to Lean. No proof is inferred from a
finite set of numeric fixtures. -/
namespace LogicUnity.CrossRepo.StepwiseCollapsingSyntax
open Ordinal
open scoped Ordinal
abbrev O := Ordinal.{0}

structure Primitive where
  omega : ℕ→O
  theta : ℕ→O→O
  increasing : StrictMono omega
  pos : ∀ i,0 < omega i
  omega_principal : ∀ i, IsPrincipal (·+·) (omega i)
  bands : ∀ {i a},a < omega (i+2) → omega i≤theta i a ∧ theta i a < omega (i+1)
  principal : ∀ {i a},a < omega (i+2) → IsPrincipal (·+·) (theta i a)
  injective : ∀ {i a b},a < omega (i+2) → b < omega (i+2) → theta i a=theta i b → a=b

variable {A : Primitive}

noncomputable def Code.eval (A : Primitive) : Code→O
  | .zero=>0
  | .cons i a r=>A.theta i (a.eval A)+r.eval A

noncomputable def Code.headValue (A : Primitive) : Code→O
  | .zero=>0
  | .cons i a _=>A.theta i (a.eval A)

def Code.Good (A : Primitive) : Code→Prop
  | .zero=>True
  | .cons i a r=>a.Good A ∧ r.Good A ∧ a.eval A < A.omega (i+2) ∧
    r.headValue A≤A.theta i (a.eval A)

theorem Code.Good.head {i : ℕ} {a r : Code} (x : (.cons i a r : Code).Good A) :
    (Code.theta i a).Good A := ⟨x.1,trivial,x.2.2.1,zero_le⟩

theorem Code.Good.visible (i : ℕ) {x : Code} (v : x.Good A) :
    ∀ t∈x.visible i,t.1.Good A := by
  induction x with
  | zero => simp [Code.visible]
  | cons j a b ha hb =>
    intro t mem
    change a.Good A ∧ b.Good A ∧ _ at v
    unfold Code.visible at mem
    rcases List.mem_append.mp mem with m|m
    · split at m
      · obtain rfl := List.mem_singleton.mp m
        exact Code.Good.head v
      · split at m
        · obtain ⟨u,mu,e⟩ := List.mem_map.mp m
          rw [←e]
          exact ha v.1 _ mu
        · exact False.elim (by simp at m)
    · obtain ⟨u,mu,e⟩ := List.mem_map.mp m
      rw [←e]
      exact hb v.2.1 _ mu

theorem Code.head_le (x : Code) : x.headValue A≤x.eval A := by
  cases x with
  | zero => rfl
  | cons => exact le_self_add

theorem Code.eval_lt_principal {x : Code} {b : O} (v : x.Good A) (h : x.headValue A < b)
    (pb : IsPrincipal (·+·) b) : x.eval A < b := by
  induction x with
  | zero => exact h
  | cons i a r _ ih =>
    exact pb h (ih v.2.1 (v.2.2.2.trans_lt h))

private theorem eval_lt_from_head {i j : ℕ} {a b r s : Code}
    (u : (.cons i a r : Code).Good A) (v : (.cons j b s : Code).Good A)
    (lt : A.theta i (a.eval A) < A.theta j (b.eval A)) :
    (.cons i a r : Code).eval A < (.cons j b s : Code).eval A :=
  (Code.eval_lt_principal u lt (A.principal v.2.2.1)).trans_le (Code.head_le _)

structure Presentation extends Primitive where
  compareTheta : ∀ {i : ℕ} {a b : Code},a.Good toPrimitive → b.Good toPrimitive →
    a.eval toPrimitive < omega (i+2) → b.eval toPrimitive < omega (i+2) →
    (theta i (a.eval toPrimitive) < theta i (b.eval toPrimitive) ↔
      (a.eval toPrimitive < b.eval toPrimitive ∧
        ∀ t∈a.visible i,t.1.eval toPrimitive < theta i (b.eval toPrimitive)) ∨
      ∃ t∈b.visible i,theta i (a.eval toPrimitive)≤t.1.eval toPrimitive)

private theorem bands_lt (A : Primitive) {i j : ℕ} (ij : i < j) {a b : O}
    (da : a < A.omega (i+2)) (db : b < A.omega (j+2)) :
    A.theta i a < A.theta j b :=
  (A.bands da).2.trans_le ((A.increasing.monotone (by omega : i+1≤j)).trans (A.bands db).1)

/-- The total comparator decides exact equality and
ordering, including the support-reversal case of
Wilken's term comparison. -/
theorem cmp_sound (M : Presentation) (x y : Code) (u : x.Good M.toPrimitive) (v : y.Good M.toPrimitive) :
    (x.cmp y=.lt ↔ x.eval M.toPrimitive < y.eval M.toPrimitive) ∧
    (x.cmp y=.eq ↔ x.eval M.toPrimitive=y.eval M.toPrimitive) := by
  let A := M.toPrimitive
  cases x with
  | zero =>
    cases y with
    | zero => rw [Code.cmp];simp [Code.eval]
    | cons j b s =>
      have pos : 0 < (Code.cons j b s).eval A :=
        (A.pos j).trans_le ((A.bands v.2.2.1).1.trans (Code.head_le _))
      rw [Code.cmp]
      change (Ordering.lt=.lt ↔ 0<(Code.cons j b s).eval A) ∧
        (Ordering.lt=.eq ↔ 0=(Code.cons j b s).eval A)
      simp [pos,pos.ne]
  | cons i a r =>
    cases y with
    | zero =>
      have pos : 0 < (Code.cons i a r).eval A :=
        (A.pos i).trans_le ((A.bands u.2.2.1).1.trans (Code.head_le _))
      rw [Code.cmp]
      change (Ordering.gt=.lt ↔ (Code.cons i a r).eval A<0) ∧
        (Ordering.gt=.eq ↔ (Code.cons i a r).eval A=0)
      simp [pos.ne']
    | cons j b s =>
      rw [Code.cmp]
      rcases lt_trichotomy i j with ij|ij|ij
      · have lt := eval_lt_from_head u v (bands_lt A ij u.2.2.1 v.2.2.1)
        have cmp : compare i j=.lt := Nat.compare_eq_lt.mpr ij
        simp [cmp,lt,lt.ne]
      · subst j
        have cmp : compare i i=.eq := Nat.compare_eq_eq.mpr rfl
        rw [cmp]
        have ra := cmp_sound M a b u.1 v.1
        by_cases e : a.cmp b=.eq
        · simp only [e,if_true]
          have ab := ra.2.mp e
          have r0 := cmp_sound M r s u.2.1 v.2.1
          have th : A.theta i (a.eval A)=A.theta i (b.eval A) := congrArg (A.theta i) ab
          change (_ ↔ A.theta i (a.eval A)+r.eval A < A.theta i (b.eval A)+s.eval A) ∧
            (_ ↔ A.theta i (a.eval A)+r.eval A=A.theta i (b.eval A)+s.eval A)
          rw [th,(Ordinal.isNormal_add_right _).strictMono.lt_iff_lt,
            (Ordinal.isNormal_add_right _).strictMono.injective.eq_iff]
          exact r0
        simp only [e,if_false]
        have Astar :
            (a.visible i).all (fun t=>t.1.cmp (.cons i b .zero)==.lt)=true ↔
              ∀ t∈a.visible i,t.1.eval A < A.theta i (b.eval A) := by
          rw [List.all_eq_true]
          apply forall₂_congr
          intro t mt
          rw [beq_iff_eq,(cmp_sound M t.1 (.cons i b .zero) (u.1.visible i t mt) v.head).1]
          simp only [Code.eval,add_zero]
          rfl
        have Bstar :
            (b.visible i).any (fun t=>(.cons i a .zero : Code).cmp t.1 != .gt)=true ↔
              ∃ t∈b.visible i,A.theta i (a.eval A)≤t.1.eval A := by
          rw [List.any_eq_true]
          suffices h : ∀ t∈b.visible i,(((.cons i a .zero : Code).cmp t.1 != .gt)=true ↔
              A.theta i (a.eval A)≤t.1.eval A) by
            constructor
            · rintro ⟨t,mt,eq⟩
              exact ⟨t,mt,(h t mt).mp eq⟩
            · rintro ⟨t,mt,eq⟩
              exact ⟨t,mt,(h t mt).mpr eq⟩
          intro t mt
          have rel := cmp_sound M (.cons i a .zero) t.1 u.head (v.1.visible i t mt)
          cases c : (.cons i a .zero : Code).cmp t.1
          · have p := rel.1.mp c
            simp [Code.eval] at p
            simpa [c] using p.le
          · have p := rel.2.mp c
            simp [Code.eval] at p
            simpa [c] using (show A.theta i (a.eval A)≤t.1.eval A from p.le)
          · have p : ¬A.theta i (a.eval A)≤t.1.eval A := by
              intro h
              rcases lt_or_eq_of_le h with m|m
              · have q := rel.1.mpr (by simpa [Code.eval] using m)
                rw [c] at q
                contradiction
              · have q := rel.2.mpr (by simpa [Code.eval] using m)
                rw [c] at q
                contradiction
            simp [p]
        have ord := M.compareTheta u.1 v.1 u.2.2.1 v.2.2.1
        have cond := (or_congr (and_congr ra.1 Astar) Bstar).trans ord.symm
        by_cases hlt : A.theta i (a.eval A) < A.theta i (b.eval A)
        · rw [if_pos (cond.mpr hlt)]
          have hh := eval_lt_from_head u v hlt
          simp [hh,hh.ne]
        · rw [if_neg (fun yes=>hlt (cond.mp yes))]
          have hne : A.theta i (a.eval A)≠A.theta i (b.eval A) :=
            fun h=>e (ra.2.mpr (A.injective u.2.2.1 v.2.2.1 h))
          have hgt : A.theta i (b.eval A) < A.theta i (a.eval A) := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
          have hh := eval_lt_from_head v u hgt
          simp [hh.not_gt,hh.ne']
      · have lt := eval_lt_from_head v u (bands_lt A ij v.2.2.1 u.2.2.1)
        have cmp : compare i j=.gt := Nat.compare_eq_gt.mpr ij
        simp [cmp,lt.not_gt,lt.ne']
termination_by x.bulk+y.bulk
decreasing_by
  all_goals
    subst_vars
    try simp only [Code.bulk]
    try have hr := Code.bulk_pos r
    try have hs := Code.bulk_pos s
    first | (have := t.2;omega) | omega

#print axioms cmp_sound
end LogicUnity.CrossRepo.StepwiseCollapsingSyntax
