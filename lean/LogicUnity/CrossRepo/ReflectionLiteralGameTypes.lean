import LogicUnity.CrossRepo.ReflectionPoweredCuts

/-! The full native signed tuple language on any exact finite-height
initial chart has the same finite game types as the ternary reduct. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LiteralGameTypes
open Ordinal Order AllFiniteScales TripleGameTypes PoweredCuts
abbrev O := Ordinal.{0}

theorem open_rows_determined {c : O} (cl : c≤limit) : Determined (OpenRows c) := by
  intro k l a
  let v := fun i => (a i).val
  change Fact ((List.ofFn a).map Subtype.val) l ↔ _
  rw [List.map_ofFn]
  change Fact (List.ofFn v) l ↔ _
  have inc : (List.ofFn v).Pairwise (· < ·) ↔ ∀ i j : Fin k, i<j → a i<a j := by
    rw [List.pairwise_iff_getElem]
    constructor
    · intro p i j ij
      have q := p i.val j.val (by simpa only [List.length_ofFn] using i.prop)
        (by simpa only [List.length_ofFn] using j.prop) ij
      rw [List.getElem_ofFn,List.getElem_ofFn] at q
      exact q
    · intro p i j hi hj ij
      rw [List.getElem_ofFn,List.getElem_ofFn]
      exact p ⟨i,by simpa only [List.length_ofFn] using hi⟩
        ⟨j,by simpa only [List.length_ofFn] using hj⟩ ij
  have shape (big : 3≤k) :
      Fact (List.ofFn v) l ↔ (∀ i j : Fin k, i<j → a i<a j) ∧ k=l+1 ∧ 2≤l ∧
        PairAtSomeScale (v ⟨0,by omega⟩) (v ⟨k-1,by omega⟩) := by
    have last : (List.ofFn v).getLast?=some (v ⟨k-1,by omega⟩) := by
      rw [List.getLast?_eq_getElem?,List.length_ofFn,List.getElem?_ofFn,dif_pos (by omega)]
    rw [exact_below_limit ((a ⟨k-1,by omega⟩).prop.trans_le cl) last]
    simp only [ShapeAtSomeScale,inc,List.length_ofFn,List.head?_eq_getElem?,List.getElem?_ofFn,
      dif_pos (show 0<k by omega),Option.some.injEq,exists_eq_left']
  have tern {i j t : Fin k} (ij : a i<a j) (jt : a j<a t) :
      OpenRows c [a i,a j,a t] 2 ↔ PairAtSomeScale (v i) (v t) := by
    change Fact [v i,v j,v t] 2 ↔ _
    rw [exact_below_limit ((a t).prop.trans_le cl) (show [v i,v j,v t].getLast?=some (v t) from rfl)]
    have h₁ : v i<v j := ij
    have h₂ : v j<v t := jt
    simp [ShapeAtSomeScale,h₁,h₂,h₁.trans h₂]
  constructor
  · intro f
    have big : 3≤k := List.length_ofFn (f:=v) ▸ (fact_shape f).2
    obtain ⟨inc',len,steps,pair⟩ := (shape big).mp f
    refine ⟨inc',len,steps,fun i j t ei ej et => ?_⟩
    have it : i=⟨0,by omega⟩ := Fin.ext ei
    have tt : t=⟨k-1,by omega⟩ := Fin.ext (by change t.val=k-1; omega)
    have pp : PairAtSomeScale (v i) (v t) :=
      Eq.mpr (congrArg₂ PairAtSomeScale (congrArg v it) (congrArg v tt)) pair
    exact (tern (inc' i j (by exact show i.val<j.val by omega))
      (inc' j t (by exact show j.val<t.val by omega))).mpr pp
  · rintro ⟨pp,len,steps,all⟩
    have big : 3≤k := by omega
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,by omega⟩
    let t : Fin k := ⟨k-1,by omega⟩
    have ij : i<j := by change 0<1; omega
    have jt : j<t := by change 1<k-1; omega
    exact (shape big).mpr ⟨pp,len,steps,(tern (pp i j ij) (pp j t jt)).mp
      (all i j t rfl rfl (by change k-1=l; omega))⟩

theorem cofinal_colour {m d : ℕ} :
    ∃ h : ℕ → ℕ, StrictMono h ∧
      ∀ j, colour (OpenRows (powered (h j) m)) d Fin.elim0 =
        colour (OpenRows (powered (h 0) m)) d Fin.elim0 := by
  classical
  letI := colourFinite d 0
  let f := fun h => colour (OpenRows (powered h m)) d (Fin.elim0 : Fin 0 → Set.Iio (powered h m))
  obtain ⟨t,ti⟩ := Finite.exists_infinite_fiber f
  have inf : ∀ b : ℕ, ∃ x, b<x ∧ f x=t := by
    intro b
    by_contra! none
    let embed : (f ⁻¹' {t} : Set ℕ) → Fin (b+1) := fun x =>
      ⟨x.val,Nat.lt_succ_of_le (le_of_not_gt (fun ht => none _ ht x.prop))⟩
    have ei : Function.Injective embed := by
      intro a b eq
      apply Subtype.ext
      exact congrArg Fin.val eq
    letI : Finite ↥(f ⁻¹' {t} : Set ℕ) := Finite.of_injective _ ei
    exact ti.false
  let g : ℕ → ℕ := Nat.rec (Classical.choose (inf 0)) (fun _ x => Classical.choose (inf x))
  have gm : StrictMono g := strictMono_nat_of_lt_succ (fun n => (Classical.choose_spec (inf (g n))).1)
  have gt : ∀ n, f (g n)=t := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (inf 0)).2
    | succ n => exact (Classical.choose_spec (inf (g n))).2
  exact ⟨g,gm,fun n => (gt n).trans (gt 0).symm⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LiteralGameTypes

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LiteralGameTypes.open_rows_determined
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LiteralGameTypes.cofinal_colour
