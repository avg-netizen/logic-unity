import LogicUnity.CrossRepo.ReflectionForestHeight

/-! A canonical recursive ZFC candidate for a ternary reflector. At top
c only facts with earlier top are read, and all images stay below the middle point.
The recursion gives reflection as a theorem. Nontrivial membership
problems, in particular twoLeaf, are separate. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

variable {Ω : Type*} [LinearOrder Ω]

/-- The finite witness test, with a strict rank cut on the images. -/
def EarlierReflect (a b c : Ω) (old : Ω → Ω → Ω → Prop) : Prop :=
  a < b ∧ b < c ∧
  ∀ F : Finset Ω, (∀ x ∈ F, x < c) →
    ∃ h : Ω → Ω,
      (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, x < a → h x = x) ∧
      (b ∈ F → h b = a) ∧
      (∀ x ∈ F, h x < b) ∧
      (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, old x y z → old (h x) (h y) (h z))

variable [WellFoundedLT Ω]

noncomputable def T (a b c : Ω) : Prop :=
  wellFounded_lt.fix (C := fun _ : Ω => Ω → Ω → Prop)
    (fun c prev a b => EarlierReflect a b c
      (fun x y z => if h : z < c then prev z h x y else False)) c a b

theorem unfold_T (a b c : Ω) : T a b c ↔
    EarlierReflect a b c (fun x y z => z < c ∧ T x y z) := by
  unfold T at *
  rw [WellFounded.fix_eq]
  have equality :
      (fun x y z => if _h : z < c then
          wellFounded_lt.fix (C := fun _ : Ω => Ω → Ω → Prop)
            (fun v prev a b => EarlierReflect a b v
              (fun x y z => if h : z < v then prev z h x y else False)) z x y
        else False) =
      (fun x y z => z < c ∧
          wellFounded_lt.fix (C := fun _ : Ω => Ω → Ω → Prop)
            (fun v prev a b => EarlierReflect a b v
              (fun x y z => if h : z < v then prev z h x y else False)) z x y) := by
    funext x y z
    by_cases h : z < c <;> simp [h]
  simp only [equality]

/-- Condensation can use uniqueness: if a well-order with a ternary relation
satisfies all the defining finite clauses in both directions, its relation
is the canonical recursive one. -/
theorem unique (R : Ω → Ω → Ω → Prop)
    (eq : ∀ a b c, R a b c ↔ EarlierReflect a b c (fun x y z => z < c ∧ R x y z)) :
    ∀ a b c, R a b c ↔ T a b c := by
  intro a b c
  induction c using WellFoundedLT.induction generalizing a b with
  | ind c ih =>
    rw [eq, unfold_T]
    have earlier : (fun x y z => z < c ∧ R x y z) =
        (fun x y z => z < c ∧ T x y z) := by
      funext x y z
      exact propext (and_congr_right (fun lz => ih z lz x y))
    rw [earlier]

/-- For a fixed first pair the accepted tops form an initial interval above
the middle. The image bound makes the same finite witnesses reusable. -/
theorem top_down {a b c d : Ω} (f : T a b c) (bd : b < d) (dc : d < c) :
    T a b d := by
  obtain ⟨ab, _, reflect⟩ := (unfold_T a b c).mp f
  refine (unfold_T a b d).mpr ⟨ab, bd, ?_⟩
  intro F below
  obtain ⟨h,hm,fixed,pin,bnd,keep⟩ := reflect F (fun x hx => (below x hx).trans dc)
  refine ⟨h,hm,fixed,pin,bnd,?_⟩
  intro x hx y hy z hz old
  exact ⟨(bnd z hz).trans bd, (keep x hx y hy z hz ⟨old.1.trans dc,old.2⟩).2⟩

/-- Cofinal previous tops suffice at a limit: each finite test already
appears below one previous top. -/
theorem top_cofinal {a b c : Ω} (ab : a < b) (bc : b < c)
    (prev : ∀ q < c, ∃ d, q < d ∧ d < c ∧ T a b d) : T a b c := by
  classical
  refine (unfold_T a b c).mpr ⟨ab,bc,?_⟩
  intro F below
  let G := insert b F
  have Gne : G.Nonempty := ⟨b,by simp [G]⟩
  let q := G.max' Gne
  have qlt : q < c := by
    have mem : q ∈ G := Finset.max'_mem G Gne
    rcases Finset.mem_insert.mp mem with e | e
    · simpa [e] using bc
    · exact below q e
  obtain ⟨d, qd, dc, fd⟩ := prev q qlt
  have lt : ∀ x ∈ F, x < d :=
    fun x hx => (Finset.le_max' G x (Finset.mem_insert_of_mem hx)).trans_lt qd
  obtain ⟨_,bd,r⟩ := (unfold_T a b d).mp fd
  obtain ⟨h,hm,fixed,pin,bnd,keep⟩ := r F lt
  refine ⟨h,hm,fixed,pin,bnd,?_⟩
  intro x hx y hy z hz old
  exact ⟨(bnd z hz).trans (bd.trans dc), (keep x hx y hy z hz ⟨lt z hz,old.2⟩).2⟩

def Act (xs : List Ω) (l : ℕ) : Prop :=
  ∃ a b c, xs = [a,b,c] ∧ l = 1 ∧ T a b c

@[simp] theorem act_triple (a b c : Ω) : Act [a,b,c] 1 ↔ T a b c := by
  constructor
  · rintro ⟨x,y,z,e,_,t⟩
    simp at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact t
  · exact fun t => ⟨a,b,c,rfl,rfl,t⟩

/-- Every strictly earlier-top recursive system produced by this definition
satisfies the Clean reflection interface, on any well-order. -/
noncomputable def system : CleanRows.Sys Ω where
  Act := Act
  reflect := by
    intro xs top l active F below
    obtain ⟨a,b,c,shape,rfl,t⟩ := active
    have et : top = c := by simpa using congrArg List.getLast? shape
    have ex : xs = [a,b] := by simpa using congrArg List.dropLast shape
    subst top
    subst xs
    obtain ⟨h, hm, hf, hp, hc, keep⟩ := (unfold_T a b c).mp t |>.2.2 F below
    refine ⟨h,hm,?_,?_,?_⟩
    · intro x hx cut
      exact hf x hx (cut a (by simp))
    · intro i x y ha hb hy
      cases i with
      | zero =>
        have ea : a = x := Option.some.inj ha
        have eb : b = y := Option.some.inj hb
        subst x
        subst y
        exact hp hy
      | succ i => cases i <;> simp at hb
    · intro ys m fact ins
      obtain ⟨x,y,z,rfl,rfl,zf⟩ := fact
      have fx : x ∈ F := ins x (by simp)
      have fy : y ∈ F := ins y (by simp)
      have fz : z ∈ F := ins z (by simp)
      exact ⟨h x,h y,h z,rfl,rfl,(keep x fx y fy z fz ⟨below z fz,zf⟩).2⟩

/-! ### The first nonempty stage on an ordinal initial segment -/

open Ordinal Order
open ForestHeight

theorem earliest_top {κ : Ordinal.{0}} {a b c : Points κ} (t : T a b c) :
    (ω + 1) + 1 ≤ c.val := by
  classical
  obtain ⟨ab,bc,reflect⟩ := (unfold_T a b c).mp t
  obtain ⟨h,hm,_,pin,_,_⟩ := reflect {a,b} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ab.trans bc
    · exact bc)
  have low : h a < a := by simpa [pin (by simp)] using hm a (by simp) b (by simp) ab
  have pos : 0 < a.val := zero_le.trans_lt low
  have hω := fact_gap (system (Ω := Points κ)) ab bc ((act_triple a b c).2 t) 0 pos
  have hω' : ω ≤ a.val := by simpa using hω
  have bbound : ω + 1 ≤ b.val := add_one_le_iff.mpr (hω'.trans_lt ab)
  have next : (ω + 1) + 1 ≤ b.val + 1 := by
    simpa only [succ_eq_add_one] using Order.succ_le_succ bbound
  exact next.trans (add_one_le_iff.mpr bc)

private def firstHeight : Ordinal.{0} := ((ω+1)+1)+1
def firstHead : Points firstHeight := ⟨ω, by
  change (ω : Ordinal) < ((ω+1)+1)+1
  exact (lt_add_one _).trans ((lt_add_one _).trans (lt_add_one _))⟩
def firstMiddle : Points firstHeight := ⟨ω+1, by
  change (ω : Ordinal)+1 < ((ω+1)+1)+1
  exact (lt_add_one _).trans (lt_add_one _)⟩
def firstTop : Points firstHeight := ⟨(ω+1)+1, by
  change ((ω : Ordinal)+1)+1 < ((ω+1)+1)+1
  exact lt_add_one _⟩

/-- The canonical recursion is not empty. This is its first possible top. -/
theorem first_fact : T firstHead firstMiddle firstTop := by
  classical
  have ab : firstHead < firstMiddle := by exact lt_add_one ω
  have bc : firstMiddle < firstTop := by exact lt_add_one (ω+1)
  refine (unfold_T ..).mpr ⟨ab, bc, ?_⟩
  intro F below
  let small := insert 0 ((F.filter (· < firstHead)).image Subtype.val)
  have sn : small.Nonempty := ⟨0, by simp [small]⟩
  let z := small.max' sn
  have zlt : z < ω := by
    have hm : z ∈ small := Finset.max'_mem small sn
    simp only [small, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hm
    rcases hm with e | ⟨w, ⟨_, hw⟩, e⟩
    · simp [e]
    · rw [← e]
      exact hw
  have qlt : z+1 < ω := by
    rw [← succ_eq_add_one]
    exact isSuccLimit_omega0.succ_lt zlt
  let q : Points firstHeight := ⟨z+1, qlt.trans firstHead.prop⟩
  have qlow : q < firstHead := qlt
  have ltq : ∀ x ∈ F, x < firstHead → x < q := by
    intro x hx xa
    have m : x.val ∈ small := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,xa⟩, rfl⟩)
    exact (Finset.le_max' small _ m).trans_lt (lt_add_one z)
  have classify : ∀ x ∈ F, x < firstHead ∨ x = firstHead ∨ x = firstMiddle := by
    intro x hx
    have lt : x.val < (ω+1)+1 := below x hx
    have le : x.val ≤ ω+1 := lt_add_one_iff.mp lt
    rcases lt_or_eq_of_le le with before | eq
    · have le' : x.val ≤ ω := lt_add_one_iff.mp before
      rcases lt_or_eq_of_le le' with lt' | eq'
      · exact Or.inl lt'
      · exact Or.inr (Or.inl (Subtype.ext eq'))
    · exact Or.inr (Or.inr (Subtype.ext eq))
  let h (x : Points firstHeight) := if x < firstHead then x else if x = firstHead then q else firstHead
  have hsmall (x) (hx : x < firstHead) : h x = x := by simp [h,hx]
  have ha : h firstHead = q := by simp [h]
  have hb : h firstMiddle = firstHead := by simp [h,not_lt_of_ge ab.le,ab.ne']
  refine ⟨h, ?_, fun x _ hx => hsmall x hx, fun _ => hb, ?_, ?_⟩
  · intro x hx y hy xy
    rcases classify x hx with xlow | rfl | rfl
    · rcases classify y hy with ylow | rfl | rfl
      · rwa [hsmall _ xlow,hsmall _ ylow]
      · rw [hsmall _ xlow,ha]
        exact ltq x hx xlow
      · rwa [hsmall _ xlow,hb]
    · rcases classify y hy with ylow | rfl | rfl
      · exact (lt_asymm xy ylow).elim
      · exact (lt_irrefl _ xy).elim
      · simpa [ha,hb] using qlow
    · rcases classify y hy with ylow | rfl | rfl
      · exact (lt_asymm ab (xy.trans ylow)).elim
      · exact (lt_asymm xy ab).elim
      · exact (lt_irrefl _ xy).elim
  · intro x hx
    rcases classify x hx with xl | rfl | rfl
    · rw [hsmall _ xl]
      exact xl.trans ab
    · rw [ha]
      exact qlow.trans ab
    · rw [hb]
      exact ab
  · intro x _ y _ t _ old
    exact (not_lt_of_ge (earliest_top old.2) old.1).elim

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.system

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.first_fact

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.unique

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.top_down
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.top_cofinal
