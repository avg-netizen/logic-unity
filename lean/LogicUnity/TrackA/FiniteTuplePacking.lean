import LogicUnity.TrackA.BinaryPacking

/-!
# All finite coordinate programs over the binary packing algebra

The type Tuple A n stores n+1 coordinates (no empty arity is needed).
A tuple projection, including permutations and repeated inputs, is
compiled into the same pairing program in the source and target.
-/
namespace LogicUnity.TrackA.FiniteTuplePacking

open LogicUnity.TrackA.BinaryPacking

def Tuple (A : Type*) : ℕ → Type _
  | 0 => A
  | n+1 => A × Tuple A n

def code {A : Type*} (p : A × A ≃ A) : ∀ n, Tuple A n ≃ A
  | 0 => Equiv.refl A
  | n+1 => (Equiv.prodCongr (Equiv.refl A) (code p n)).trans p

def get {A : Type*} : ∀ n, Tuple A n → Fin (n+1) → A
  | 0, x, _ => x
  | n+1, x, i => Fin.cases x.1 (get n x.2) i

def ofFn {A : Type*} : ∀ n, (Fin (n+1) → A) → Tuple A n
  | 0, x => x 0
  | n+1, x => (x 0,ofFn n (fun i => x i.succ))

def select (root : Program) : ∀ n, Fin (n+1) → Program
  | 0, _ => root
  | n+1, i => Fin.cases (.left root) (select (.right root) n) i

def assemble : ∀ n, (Fin (n+1) → Program) → Program
  | 0, ts => ts 0
  | n+1, ts => .pair (ts 0) (assemble n (fun i => ts i.succ))

theorem select_eval {A : Type*} (p : A × A ≃ A) (root : Program)
    (n : ℕ) (j : Fin (n+1)) (a : A) :
    (select root n j).eval p a = get n ((code p n).symm (root.eval p a)) j := by
  induction n generalizing root with
  | zero => rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change (select (.right root) n i).eval p a =
        get n ((code p n).symm (p.symm (root.eval p a)).2) i
      exact ih (.right root) i

theorem assemble_eval {A : Type*} (p : A × A ≃ A)
    (n : ℕ) (ts : Fin (n+1) → Program) (a : A) :
    (assemble n ts).eval p a = code p n (ofFn n (fun i => (ts i).eval p a)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change p ((ts 0).eval p a,(assemble n (fun j => ts j.succ)).eval p a) =
      p ((ts 0).eval p a,code p n (ofFn n (fun j => (ts j.succ).eval p a)))
    rw [ih]

def pickCoords {A : Type*} {n m : ℕ} (pick : Fin (m+1) → Fin (n+1))
    (t : Tuple A n) : Tuple A m :=
  ofFn m (fun i => get n t (pick i))

def coordProgram {n m : ℕ} (pick : Fin (m+1) → Fin (n+1)) : Program :=
  assemble m (fun i => select .input n (pick i))

theorem coordProgram_eval {A : Type*} (p : A × A ≃ A) {n m : ℕ}
    (pick : Fin (m+1) → Fin (n+1)) :
    (coordProgram pick).eval p = code p m ∘ pickCoords pick ∘ (code p n).symm := by
  funext a
  unfold coordProgram
  rw [assemble_eval]
  simp only [select_eval,Program.eval,id_eq,Function.comp_apply,pickCoords]

def tail {A : Type*} {n : ℕ} (x : Tuple A (n+1)) : Tuple A n := x.2

theorem tailProgram_eval {A : Type*} (p : A × A ≃ A) (n : ℕ) :
    (Program.right .input).eval p = code p n ∘ tail ∘ (code p (n+1)).symm := by
  funext a
  change (p.symm a).2 = code p n ((code p n).symm (p.symm a).2)
  exact (Equiv.apply_symm_apply _ _).symm

variable {A B : Type*} (J : BinaryMap A B) (p : A × A ≃ A)

noncomputable def canonical (n : ℕ) (S : Set (Tuple A n)) : Set (Tuple B n) :=
  J.coded (code p n) (code (J.targetCode p).symm n) S

/-- The canonical finite levels commute with every substitution of
coordinates, not just injective selections. -/
theorem canonical_coordinates {n m : ℕ} (pick : Fin (m+1) → Fin (n+1))
    (S : Set (Tuple A m)) :
    canonical J p n (pickCoords pick ⁻¹' S) =
      pickCoords pick ⁻¹' canonical J p m S := by
  unfold canonical
  apply J.coded_preimage
  intro y
  rw [← coordProgram_eval p pick,J.lift_program,coordProgram_eval (J.targetCode p).symm pick]
  simp [Function.comp_apply]

/-- The canonical levels commute with existential projection of the
first coordinate. Dropping another coordinate follows by a permutation. -/
theorem canonical_quantifier (n : ℕ) (S : Set (Tuple A (n+1))) :
    canonical J p n (tail '' S) = tail '' canonical J p (n+1) S := by
  unfold canonical
  apply J.coded_image
  intro y
  rw [← tailProgram_eval p n,J.lift_program,tailProgram_eval (J.targetCode p).symm n]
  simp [Function.comp_apply]

theorem canonical_binary_eq (R : Rel A) : canonical J p 1 R = J.send R := by
  ext ⟨a,b⟩
  change (J.targetCode p).symm (a,b) ∈ J.predicate (p.symm ⁻¹' R) ↔
    (a,b) ∈ J.send R
  rw [J.image_via_code,Equiv.apply_symm_apply]
  rfl


/-- Direct images for arbitrary finite coordinate selections, including
dropping any subset of variables in a single existential projection. -/
theorem canonical_project_coords {n m : ℕ} (pick : Fin (m+1) → Fin (n+1))
    (S : Set (Tuple A n)) :
    canonical J p m (pickCoords pick '' S) =
      pickCoords pick '' canonical J p n S := by
  unfold canonical
  apply J.coded_image
  intro y
  rw [← coordProgram_eval p pick,J.lift_program,coordProgram_eval (J.targetCode p).symm pick]
  simp [Function.comp_apply]

theorem canonical_univ (n : ℕ) : canonical J p n Set.univ = Set.univ := by
  have eq : test (Set.univ : Set A) = diag := by
    ext ⟨a,b⟩
    simp
  ext y
  simp [canonical,BinaryMap.coded,BinaryMap.predicate,eq,J.id_pres]

theorem canonical_inter (n : ℕ) (S T : Set (Tuple A n)) :
    canonical J p n (S∩T) = canonical J p n S ∩ canonical J p n T := by
  have eq (L R : Set A) : test (L∩R) = test L ∩ test R := by
    ext ⟨a,b⟩
    simp only [mem_test,Set.mem_inter_iff]
    tauto
  ext y
  simp only [canonical,BinaryMap.coded,BinaryMap.predicate,Set.mem_preimage,
    Set.preimage_inter,Set.mem_setOf_eq,eq,J.inter_pres,Set.mem_inter_iff]

theorem canonical_compl (compl : ∀ R : Rel A, J.send Rᶜ = (J.send R)ᶜ)
    (n : ℕ) (S : Set (Tuple A n)) :
    canonical J p n Sᶜ = (canonical J p n S)ᶜ := by
  have eq (L : Set A) : test Lᶜ = diag ∩ (test L)ᶜ := by
    ext ⟨a,b⟩
    simp only [mem_test,mem_diag,Set.mem_compl_iff,Set.mem_inter_iff]
    tauto
  ext y
  simp only [canonical,BinaryMap.coded,BinaryMap.predicate,Set.mem_preimage,
    Set.preimage_compl,Set.mem_setOf_eq,eq,J.inter_pres,J.id_pres,compl,
    Set.mem_inter_iff,mem_diag,true_and,Set.mem_compl_iff]

/-- The unary map already specified by lower cylinders agrees with the
unary coded interpretation. -/
theorem canonical_unary_eq (L : Set A → Set B)
    (cyl : ∀ S : Set A, J.send (Prod.fst ⁻¹' S) = Prod.fst ⁻¹' L S)
    (S : Set A) : canonical J p 0 S = L S := by
  have e : test S = diag ∩ (Prod.fst ⁻¹' S) := by
    ext ⟨a,b⟩
    simp only [mem_test,Set.mem_inter_iff,mem_diag,Set.mem_preimage]
  change J.predicate S = L S
  ext b
  simp only [BinaryMap.predicate,Set.mem_setOf_eq,e,J.inter_pres,J.id_pres,cyl,
    Set.mem_inter_iff,mem_diag,Set.mem_preimage,true_and]

end LogicUnity.TrackA.FiniteTuplePacking
