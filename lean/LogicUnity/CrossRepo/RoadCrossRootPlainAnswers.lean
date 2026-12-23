import LogicUnity.CrossRepo.RoadCrossRootPlainClasses
import LogicUnity.CrossRepo.RoadCrossRootOpsMeet

/-! # What the programs answer on the classes `OrdP`, `OrdK`, `OrdC`, in the words of section 1 of the exposition -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open Ordinal
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (TreeBase OrdP OrdK OrdC Ix vl valP askB leafPB leafK leafC nameK nameCl tabS tabS_ok cmpC HasT HasN)
open BOPath.Above.Product (epsStep epsilon_jump)
open LogicUnity.CrossRepo.RoadCrossRoot.Walk (CutAddr denotesE cmpE cmpE_spec)

private abbrev O := Ordinal.{0}
variable {P Q R : Tape} {k : ℕ} {x y : O}

/-! ## The searches for "is P in the class?" -/

theorem search {lf : Tape → Bool} {C : Prop} (c : Calc.Gen.Cls lf P ↔ C) :
    (∀ k b, askB lf k P = some b → (b = true ↔ C)) ∧
      (Valid P → (∃ x, PlainRank P x) → ∃ N, ∀ k ≥ N, (askB lf k P).isSome = true) := by
  constructor
  · intro k b h
    cases b with
    | true => exact iff_of_true rfl (c.mp (Calc.Gen.askB_in k h))
    | false => exact iff_of_false (by simp) fun p => Calc.Gen.askB_cls (c.mpr p) k h
  · rintro v ⟨x,r⟩
    exact (Calc.Gen.askB_halts (valid_iff.mp v) ⟨x,(plainRank_iff v).mp r⟩).up

/-- **`OrdP`: the search.** An answer is right, for every tape and every k; on a valid tape with a rank there is an answer for all large k. -/
theorem classP_search : (∀ k b, askB leafPB k P = some b → (b = true ↔ ClassP TreeBase P)) ∧
    (Valid P → (∃ x, PlainRank P x) → ∃ N, ∀ k ≥ N, (askB leafPB k P).isSome = true) := search (Calc.Gen.clsP_iff.trans classP_iff.symm)

/-- **`OrdK`: the search**, in the same way. -/
theorem classK_search : (∀ k b, askB leafK k P = some b → (b = true ↔ ClassK TreeBase P)) ∧
    (Valid P → (∃ x, PlainRank P x) → ∃ N, ∀ k ≥ N, (askB leafK k P).isSome = true) := search (Calc.Gen.cls_iff.trans classK_iff.symm)

/-- **`OrdC`: the search**, in the same way. -/
theorem classC_search : (∀ k b, askB leafC k P = some b → (b = true ↔ ClassC TreeBase P)) ∧
    (Valid P → (∃ x, PlainRank P x) → ∃ N, ∀ k ≥ N, (askB leafC k P).isSome = true) := search (Calc.Gen.clsC_iff.trans classC_iff.symm)

/-! ## `OrdP`: a term for the rank -/

theorem term_rank {t : Te Ix} (h : Calc.Gen.RanksT P t) : ∀ x, PlainRank P x ↔ x = vl t := fun x => by
  rw [plainRank_iff (valid_iff.mpr h.valid)]
  exact ⟨fun a => Raw.hasRankRaw_unique a h.rank,fun a => a ▸ h.rank⟩

/-- An answer of the reader means that the tape is in the class. -/
theorem valP_in : ∀ (k : ℕ) {P : Tape} {t : Te Ix}, valP k P = some t → OrdP P
  | 0, _, _, h => by cases h
  | k+1, P, t, h => by
    have ih := @valP_in k
    unfold valP at h
    split at h
    swap; · cases h
    next V =>
    have V := RawBLPWellFormed.valid_iff_syntax.mpr V
    rcases Compose.Tm.orElse_cases h with h|h
    · rcases Compose.Tm.orElse_cases h with h|h
      · rcases Compose.Tm.orElse_cases h with h|h
        · exact Calc.Gen.clsP_iff.mp (.leaf V (by rw [leafPB,h]; rfl))
        · unfold Calc.Gen.omegaV at h
          dsimp only at h
          split at h
          swap; · cases h
          next c =>
          obtain ⟨e,s,d,l⟩ := c
          obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
          rw [e]
          exact .times (ih p) ((Calc.stableOK_iff (ih p).valid).mp s) (Calc.isolatedOK_iff.mp d) l
      · obtain ⟨c,h⟩ := Calc.firstSome_some h
        unfold Calc.Gen.sumV at h
        dsimp only at h
        split at h
        swap; · cases h
        next c =>
        obtain ⟨_,e,s,d⟩ := c
        obtain ⟨u,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v,q,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [e]
        exact .add (ih p) (ih q) ((Calc.stableOK_iff (ih p).valid).mp s) (Calc.isolatedOK_iff.mp d)
    · obtain ⟨Q,c,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u,p,rfl⟩ := Option.map_eq_some_iff.mp h
      exact .back (ih p) V (Compose.childOf_iff.mp c)

/-- **The program on `OrdP`, in plain terms.** If `P` is in the class, the program gives one and the same term for all large k, and the value of this
term is the only rank of `P`. -/
theorem classP_answer (h : ClassP TreeBase P) : ∃ t N, (∀ k ≥ N, valP k P = some t) ∧ ∀ x, PlainRank P x ↔ x = vl t := by
  obtain ⟨N,e⟩ := (classP_iff.mp h).found
  obtain ⟨t,q⟩ := Option.isSome_iff_exists.mp (e N le_rfl)
  have s := Calc.Gen.valP_sound N q
  refine ⟨t,N,fun k l => ?_,term_rank s⟩
  obtain ⟨t',q'⟩ := Option.isSome_iff_exists.mp (e k l)
  rw [q',(Calc.Gen.valP_sound k q').unique s]

/-- **Every answer is right**, on every tape and for every k: the tape is in the class, and the value of the term is its only rank. -/
theorem classP_right {t : Te Ix} (h : valP k P = some t) : ClassP TreeBase P ∧ ∀ x, PlainRank P x ↔ x = vl t :=
  ⟨classP_iff.mpr (valP_in k h),term_rank (Calc.Gen.valP_sound k h)⟩

/-- **Comparison on `OrdP`**: the order of two answers is the order of the ranks. -/
theorem classP_compare {j : ℕ} {s t : Te Ix} (h : valP j P = some s) (h' : valP k Q = some t) (hx : PlainRank P x) (hy : PlainRank Q y) :
    (Te.cmp s t).Compares x y := by
  rw [((classP_right h).2 x).mp hx,((classP_right h').2 y).mp hy]
  exact Te.cmp_spec (Calc.Gen.valP_sound _ h).nf (Calc.Gen.valP_sound _ h').nf

/-! ## `OrdK`: a name of the rank -/

/-- The name of the text for a name of the library. -/
def ofName (i : CutAddr) : ℕ × List Move := (i.1,i.2.map ofStep)

theorem ofName_iff (i : CutAddr) (x : O) : Names (ofName i).1 (ofName i).2 x ↔ denotesE epsStep i x := by
  have e : (i.2.map ofStep).map Move.step = i.2 := by
    rw [List.map_map]
    refine (List.map_congr_left fun s _ => ?_).trans (List.map_id _)
    cases s <;> rfl
  unfold ofName
  rw [names_eq,e]

theorem name_rank {i : CutAddr} (v : RawBLPWellFormed.Valid P) (h : ∃ x, Raw.HasRankRaw P x ∧ denotesE epsStep i x) :
    ∃ x, (∀ y, PlainRank P y ↔ y = x) ∧ ∀ y, Names (ofName i).1 (ofName i).2 y ↔ y = x := by
  obtain ⟨x,r,d⟩ := h
  refine ⟨x,fun y => ?_,fun y => ?_⟩
  · rw [plainRank_iff (valid_iff.mpr v)]
    exact ⟨fun a => Raw.hasRankRaw_unique a r,fun a => a ▸ r⟩
  · rw [ofName_iff]
    refine ⟨fun a => ?_,fun a => a ▸ d⟩
    obtain ⟨A,w,r⟩ := a
    obtain ⟨B,w',r'⟩ := d
    obtain rfl := Option.some.inj (w.symm.trans w')
    exact Raw.hasRankRaw_unique r r'

/-- **Every name that the program answers is right**, on every tape and for every k: the tape has exactly one rank, and the name is a name of it. -/
theorem classK_right {i : CutAddr} (h : nameK k P = some i) :
    Valid P ∧ ∃ x, (∀ y, PlainRank P y ↔ y = x) ∧ ∀ y, Names (ofName i).1 (ofName i).2 y ↔ y = x := by
  obtain ⟨v,h⟩ := Joint.nameJ_sound Joint.all_closed (fun _ h => Calc.Gen.clauseK_sound h) trivial h
  exact ⟨valid_iff.mpr v,name_rank v h⟩

/-- **The program on `OrdK`, in plain terms.** If `P` is in the class, the program answers for all large k with a name of the only rank of `P`.
(The names for different k may differ.) -/
theorem classK_answer (h : ClassK TreeBase P) : ∃ x N, (∀ y, PlainRank P y ↔ y = x) ∧
    ∀ k ≥ N, ∃ i, nameK k P = some i ∧ ∀ y, Names (ofName i).1 (ofName i).2 y ↔ y = x := by
  have h := classK_iff.mp h
  obtain ⟨N,a⟩ := Joint.nameJ_halts (g:=Calc.Gen.clauseK) (K:=fun P => RawBLPWellFormed.Valid P ∧ Joint.Low P ∧ Calc.Gen.WideK P) Joint.low_closed
    (fun _ h => Calc.Gen.clauseK_sound h) (fun h => Calc.Gen.clauseK_settles h.1 h.2.2) (Joint.low_leaves h (OrdK.low h)) (OrdK.low h)
  have one : ∀ k ≥ N, ∃ i, nameK k P = some i := fun k l => Option.isSome_iff_exists.mp (a k l)
  obtain ⟨i,q⟩ := one N le_rfl
  obtain ⟨_,x,r,_⟩ := classK_right q
  refine ⟨x,N,r,fun k l => ?_⟩
  obtain ⟨i,q⟩ := one k l
  obtain ⟨_,x',r',d⟩ := classK_right q
  obtain rfl := (r x').mp ((r' x').mpr rfl)
  exact ⟨i,q,d⟩

/-- **Comparison on `OrdK`**: from two answers a program returns the order of the ranks. -/
theorem classK_compare {j : ℕ} {a b : CutAddr} (h : nameK j P = some a) (h' : nameK k Q = some b) (hx : PlainRank P x) (hy : PlainRank Q y) :
    (cmpE epsStep a b).Compares x y := by
  obtain ⟨_,u,r,d⟩ := classK_right h
  obtain ⟨_,w,s,e⟩ := classK_right h'
  obtain rfl := (r x).mp hx
  obtain rfl := (s y).mp hy
  exact cmpE_spec epsilon_jump ((ofName_iff _ _).mp ((d _).mpr rfl)) ((ofName_iff _ _).mp ((e _).mpr rfl))

/-! ## `OrdC`: rank, and where the comparison answers -/

/-- Every tape of `OrdC` has exactly one rank, and it is below `H`. -/
theorem classC_rank (h : ClassC TreeBase P) : ∃ x < H, ∀ y, PlainRank P y ↔ y = x := by
  obtain ⟨x,r,l⟩ := (classC_iff.mp h).low
  refine ⟨x,by rw [H_eq]; exact l,fun y => ?_⟩
  rw [plainRank_iff h.valid]
  exact ⟨fun a => Raw.hasRankRaw_unique a r,fun a => a ▸ r⟩

/-- The name program of `OrdC` with its standard table answers on `P`, for some k. -/
def Named (P : Tape) : Prop := ∃ k, (nameCl tabS k P).isSome = true

/-- `P` is in `OrdP`, `Q` is named, and some tape that is both has its rank between theirs. -/
def Between (P Q : Tape) : Prop := ClassP TreeBase P ∧ Named Q ∧ ∃ R, ClassP TreeBase R ∧ Named R ∧
  ∃ x y z, PlainRank P x ∧ PlainRank Q y ∧ PlainRank R z ∧ ((x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x))

/-- The tapes of `OrdK` are named, and an answer of the name program is a name of the only rank. -/
theorem named_spec : (ClassK TreeBase P → Named P) ∧ ∀ k i, nameCl tabS k P = some i →
    Valid P ∧ ∃ x, (∀ y, PlainRank P y ↔ y = x) ∧ ∀ y, Names (ofName i).1 (ofName i).2 y ↔ y = x := by
  refine ⟨fun h => ((classK_iff.mp h).named (A:=tabS)).hasN tabS_ok,fun k i h => ?_⟩
  obtain ⟨v,h⟩ := Calc.Gen.nameCl_sound tabS_ok h
  exact ⟨valid_iff.mpr v,name_rank v h⟩

theorem Named.valid (h : Named P) : Valid P := by
  obtain ⟨k,h⟩ := h
  obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp h
  exact (named_spec.2 k i h).1

theorem hasT_iff : HasT P ↔ ClassP TreeBase P := by
  rw [classP_iff]
  refine ⟨fun ⟨k,h⟩ => ?_,fun h => h.hasT⟩
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
  exact valP_in k h

theorem between_iff : Calc.Gen.MidT tabS P Q ↔ Between P Q := by
  unfold Calc.Gen.MidT Between
  rw [hasT_iff]
  refine and_congr_right fun p => and_congr_right fun q => exists_congr fun R => ?_
  rw [hasT_iff]
  refine and_congr_right fun r => and_congr_right fun _ => ?_
  simp only [plainRank_iff p.valid,plainRank_iff (Named.valid q),plainRank_iff r.valid]

/-- **The comparison of the library, in plain terms**: it answers for some k exactly if both tapes are named, both are in `OrdP`, or a tape that is
both lies between them. No membership in `OrdC` is assumed. -/
theorem classC_compare_iff : (∃ k, (cmpC tabS k P Q).isSome = true) ↔
    (Named P ∧ Named Q) ∨ (ClassP TreeBase P ∧ ClassP TreeBase Q) ∨ Between P Q ∨ Between Q P := by
  rw [Calc.Gen.cmpC_iff tabS_ok,hasT_iff,hasT_iff,between_iff,between_iff]
  rfl

/-- **Every answer of the comparison is right.** -/
theorem classC_compare {o : Ordering} (h : cmpC tabS k P Q = some o) (hx : PlainRank P x) (hy : PlainRank Q y) : o.Compares x y := by
  have v : Valid P ∧ Valid Q := by
    rcases classC_compare_iff.mp ⟨k,by rw [h]; rfl⟩ with ⟨p,q⟩|⟨p,q⟩|⟨p,q,_⟩|⟨p,q,_⟩
    exacts [⟨p.valid,q.valid⟩,⟨p.valid,q.valid⟩,⟨p.valid,q.valid⟩,⟨q.valid,p.valid⟩]
  exact Calc.Gen.cmpC_spec tabS_ok h ((plainRank_iff v.1).mp hx) ((plainRank_iff v.2).mp hy)

end LogicUnity.CrossRepo.RoadCrossRoot.Plain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classP_search
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classK_search
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classC_search
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classP_answer
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classP_right
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classP_compare
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classK_answer
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classK_right
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classK_compare
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classC_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.named_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classC_compare_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classC_compare
