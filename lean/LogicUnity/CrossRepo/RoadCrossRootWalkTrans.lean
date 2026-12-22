import LogicUnity.CrossRepo.RoadCrossRootWalkCut
import LogicUnity.CrossRepo.RoadCrossRootAllMixed

/-!
# CROSS-ROOT: the Mixed translator and the normal form, on names with cuts

* `transMixedC`: the translator `transMixed` with its last step, the scan `atRoot` over all
  path codes, replaced by the navigator on the tape that `writeExpr` has built.
  `transMixedC_sound`, `transMixedC_described`, `transMixedC_total`, `transMixedC_domain`:
  the same guarantees as for `transMixed`, with a name with cuts as output.
* `child_unique`, `name_unique`: in one root, all names of one ordinal name the same tape.
  So the navigator on the named tape is a normal form: `normC`, `normC_same` (names of equal
  value in one root have the same normal form, at every fuel), `normC_halts`, `normC_iff`.
* `lowerC`, `lowerC_sound`, `lowerC_halts`, `boundary_cut`, `lower_test`: moving a name to a
  smaller root is the navigator from that root on the same tape; whether it is possible is
  one comparison with the name of the boundary, itself returned by the navigator.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open Mixed.Normal
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U B R X W : Pat} {a b : O} {fuel : ℕ}
variable {u : Expr} {p : Mixed}

/-! ## The Mixed translator with a name with cuts as output -/

/-- `transMixed` with the scan over path codes replaced by the navigator. -/
def transMixedC (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (Mixed.Normal.describe (T 5) P).bind fun u =>
    ((writeExpr T u).run fuel).bind fun r =>
      (nameFor T fuel (lastStage u) (stem ++ r.1)).map fun ms => (lastStage u,ms)

theorem transMixedC_sound (g : Jumps T F) {i : CutAddr} (k : transMixedC T fuel P = some i) :
    acceptsC T i = true ∧ Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesC T i x ∧ x < height F := by
  obtain ⟨u,r,m⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨out,w,m2⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp m2
  obtain ⟨v,rp,d,_⟩ := Mixed.Normal.describe_in g r
  obtain ⟨out',hit,rc⟩ := write_spec g (described_printable g r) d
  obtain rfl : out' = out := hit.unique ⟨fuel,w⟩
  obtain ⟨acc,_,x,rx,dx,lt⟩ := nameCut_sound g (nameFor_sound hn)
  rw [hasRankRaw_unique rx rc.block.rank] at dx lt
  exact ⟨acc,v,_,rp,dx,lt⟩

theorem transMixedC_mono {fuel' : ℕ} {i : CutAddr} (l : fuel ≤ fuel')
    (k : transMixedC T fuel P = some i) : transMixedC T fuel' P = some i := by
  obtain ⟨u,r,m⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨out,w,m2⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp m2
  rw [transMixedC,r,Option.bind_some,(writeExpr T u).stays l w,Option.bind_some,
    nameFor_mono l hn]
  rfl

theorem transMixedC_described (g : Jumps T F) (k : Mixed.Normal.describe (T 5) P = some u) :
    ∃ fuel ms, transMixedC T fuel P = some (lastStage u,ms) ∧
      denotesC T (lastStage u,ms) (u.val F) := by
  obtain ⟨_,_,d,_⟩ := Mixed.Normal.describe_in g k
  obtain ⟨out,⟨f1,w⟩,rc⟩ := write_spec g (described_printable g k) d
  obtain ⟨c,_,z⟩ := atRoot_hits g rc.here
  obtain ⟨f2,ms,hn,hc⟩ := nameFor_complete g z
  refine ⟨max f1 f2,ms,?_,?_⟩
  · rw [transMixedC,k,Option.bind_some,(writeExpr T u).stays (le_max_left f1 f2) w,
      Option.bind_some,nameFor_mono (le_max_right f1 f2) hn]
    rfl
  · obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound g hc
    rwa [hasRankRaw_unique rx rc.block.rank] at dx

/-- On every legal Mixed term the translator returns a name with cuts of its rank, at the
root of the last stage of its normal form. -/
theorem transMixedC_total (g : Jumps T F) (v : p.legal) :
    ∃ fuel ms, transMixedC T fuel (p.tape T) = some (lastStage (form p),ms) ∧
      denotesC T (lastStage (form p),ms) (p.rank F) := by
  obtain ⟨k,ms,c,d⟩ := transMixedC_described g (describe_out g v)
  rw [(form_data g p).2.2] at d
  exact ⟨k,ms,c,d⟩

theorem transMixedC_domain (g : Jumps T F) :
    (∃ fuel i, transMixedC T fuel P = some i) ↔
      (Mixed.Normal.describe (T 5) P).isSome = true := by
  constructor
  · rintro ⟨_,_,k⟩
    obtain ⟨u,r,_⟩ := Option.bind_eq_some_iff.mp k
    exact Option.isSome_iff_exists.mpr ⟨u,r⟩
  intro k
  obtain ⟨u,r⟩ := Option.isSome_iff_exists.mp k
  obtain ⟨n,ms,c,_⟩ := transMixedC_described g r
  exact ⟨n,_,c⟩

/-! ## One root, one ordinal, one tape -/

theorem no_cycle {α : Type} {r : α → α → Prop} {x : α} (h : Acc r x) :
    ¬ Relation.TransGen r x x := by
  have t := h.transGen
  clear h
  induction t with
  | intro x _ ih => exact fun c => ih x c c

theorem reaches_antisymm (h : Root P) (w : Reaches P Q) (v : Reaches Q P) : P = Q := by
  by_contra ne
  obtain ⟨x,rx⟩ := h.ranked
  have t1 := (Relation.reflTransGen_iff_eq_or_transGen.mp w).resolve_left ne
  have t2 := (Relation.reflTransGen_iff_eq_or_transGen.mp v).resolve_left (Ne.symm ne)
  exact no_cycle (raw_calls_accessible rx) (t2.trans t1)

/-- In the cone of a root, two successor calls whose children have the same rank have the
same child. -/
theorem child_unique (h : Root N) {Q₁ Q₂ : Pat} (w₁ : Reaches N Q₁) (w₂ : Reaches N Q₂)
    (c₁ : Raw.case Q₁ = .successor) (c₂ : Raw.case Q₂ = .successor)
    (r₁ : HasRankRaw Q₁.dropLast a) (r₂ : HasRankRaw Q₂.dropLast a) :
    Q₁.dropLast = Q₂.dropLast := by
  obtain ⟨x,rx⟩ := h.ranked
  have acc := raw_calls_accessible rx
  have key : ∀ {A C : Pat}, Reaches N A → Reaches N C → Raw.case A = .successor →
      Raw.case C = .successor → HasRankRaw A.dropLast a → HasRankRaw C.dropLast a →
      Reaches A.dropLast C.dropLast := by
    intro A C wa wc ca cc ra rc
    have sc : rawStep C 0 = some C.dropLast := by simp [rawStep,cc]
    have t := cone_chain acc h (wc.trans (Reaches.call ⟨0,sc⟩)) wa rc (.succ ca ra)
      (lt_add_one a)
    rcases reach_cases t with e|⟨D,⟨i,ei⟩,rb⟩
    · have bad := hasRankRaw_unique (HasRankRaw.succ ca ra) (e ▸ rc)
      exact absurd bad (lt_add_one a).ne'
    · have eq : A.dropLast = D := by
        by_cases i0 : i = 0
        · simpa [rawStep,ca,i0] using ei
        · simp [rawStep,ca,i0] at ei
      exact eq ▸ rb
  have s₁ : rawStep Q₁ 0 = some Q₁.dropLast := by simp [rawStep,c₁]
  exact reaches_antisymm (h.reached (w₁.trans (Reaches.call ⟨0,s₁⟩)))
    (key w₁ w₂ c₁ c₂ r₁ r₂) (key w₂ w₁ c₂ c₁ r₂ r₁)

/-- **In one root, all names of one ordinal name the same tape.** -/
theorem name_unique (g : Jumps T F) {i j : CutAddr} (e : i.1 = j.1) (p : denotesC T i a)
    (q : denotesC T j a) : nameCut T i = nameCut T j := by
  obtain ⟨Q₁,w₁,c₁,r₁⟩ := p
  obtain ⟨Q₂,w₂,c₂,r₂⟩ := q
  have h := (rootAt g i.1).1
  rw [← e] at w₂
  have u := child_unique h (cwalk_reach h w₁) (cwalk_reach h w₂) c₁ c₂ r₁ r₂
  rw [nameCut_iff.mpr ⟨Q₁,w₁,c₁,rfl⟩,nameCut_iff.mpr ⟨Q₂,e ▸ w₂,c₂,rfl⟩,u]

/-- The normal form of a name with cuts: the navigator on the tape it names. -/
def normC (T : ℕ → Pat) (fuel : ℕ) (i : CutAddr) : Option CutAddr :=
  (nameCut T i).bind fun U => (nameFor T fuel i.1 U).map fun ms => (i.1,ms)

/-- Names of the same ordinal in the same root have the same normal form, at every fuel. -/
theorem normC_same (g : Jumps T F) {i j : CutAddr} (e : i.1 = j.1) (p : denotesC T i a)
    (q : denotesC T j a) (fuel : ℕ) : normC T fuel i = normC T fuel j := by
  rw [normC,normC,name_unique g e p q,e]

theorem normC_sound (g : Jumps T F) {i k : CutAddr} (h : normC T fuel i = some k)
    (p : denotesC T i a) : k.1 = i.1 ∧ denotesC T k a := by
  obtain ⟨U,e,m⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp m
  obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound g (nameFor_sound hn)
  obtain ⟨_,_,y,ry,dy,_⟩ := nameCut_sound g e
  obtain ⟨Q,w,c,r⟩ := p
  obtain ⟨Q',w',c',r'⟩ := dy
  obtain rfl : Q = Q' := Option.some.inj (w.symm.trans w')
  rw [hasRankRaw_unique rx ry,hasRankRaw_unique r' r] at dx
  exact ⟨rfl,dx⟩

theorem normC_halts (g : Jumps T F) {i : CutAddr} (p : denotesC T i a) :
    ∃ fuel k, normC T fuel i = some k := by
  obtain ⟨Q,w,c,r⟩ := p
  have e : nameCut T i = some Q.dropLast := nameCut_iff.mpr ⟨Q,w,c,rfl⟩
  obtain ⟨fuel,ms,hn⟩ := nameFor_of_cut g e
  exact ⟨fuel,(i.1,ms),by rw [normC,e,Option.bind_some,hn]; rfl⟩

/-- Equality of ordinals in one root is equality of normal forms. -/
theorem normC_iff (g : Jumps T F) {i j k k' : CutAddr} (e : i.1 = j.1) (p : denotesC T i a)
    (q : denotesC T j b) (h : normC T fuel i = some k) (h' : normC T fuel j = some k') :
    k = k' ↔ a = b := by
  constructor
  · rintro rfl
    obtain ⟨Q,w,_,r⟩ := (normC_sound g h p).2
    obtain ⟨Q',w',_,r'⟩ := (normC_sound g h' q).2
    obtain rfl : Q = Q' := Option.some.inj (w.symm.trans w')
    exact hasRankRaw_unique r r'
  · rintro rfl
    exact Option.some.inj (h.symm.trans ((normC_same g e p q fuel).trans h'))

/-! ## Another root -/

/-- The name of the same ordinal in root `m`: the navigator from the root `m` on the same
tape. -/
def lowerC (T : ℕ → Pat) (fuel : ℕ) (i : CutAddr) (m : ℕ) : Option CutAddr :=
  (nameCut T i).bind fun U => (nameFor T fuel m U).map fun ms => (m,ms)

theorem lowerC_sound (g : Jumps T F) {i k : CutAddr} {m : ℕ} (h : lowerC T fuel i m = some k)
    (p : denotesC T i a) : k.1 = m ∧ denotesC T k a := by
  obtain ⟨U,e,z⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp z
  obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound g (nameFor_sound hn)
  obtain ⟨_,_,y,ry,dy,_⟩ := nameCut_sound g e
  obtain ⟨Q,w,c,r⟩ := p
  obtain ⟨Q',w',c',r'⟩ := dy
  obtain rfl : Q = Q' := Option.some.inj (w.symm.trans w')
  rw [hasRankRaw_unique rx ry,hasRankRaw_unique r' r] at dx
  exact ⟨rfl,dx⟩

/-- If the ordinal of a name of root `n` is below the rank of a smaller root `m`, the tape it
names is named in root `m`, and the navigator returns there. -/
theorem lowerC_halts (g : Jumps T F) {i : CutAddr} {m : ℕ} (l : m ≤ i.1) (p : denotesC T i a)
    (lt : a < ceilingAt (stage F m)) : ∃ fuel k, lowerC T fuel i m = some k := by
  obtain ⟨c,Q',w',c',r'⟩ := (named (dataAt g m).2).mpr lt
  obtain ⟨Q,w,cq,r⟩ := p
  have hn := (rootAt g i.1).1
  have down : Reaches (family T i.1) (family T m) :=
    reach_pre hn (ordered l) (rootAt g m).1.valid.base_len
  have u := child_unique hn (cwalk_reach hn w) (down.trans (walk_reach w')) cq c' r r'
  have e : nameCut T i = some Q.dropLast := nameCut_iff.mpr ⟨Q,w,cq,rfl⟩
  have e' : nameChild T (m,c) = some Q.dropLast := childAt_iff.mpr ⟨Q',w',c',u.symm⟩
  obtain ⟨fuel,ms,hm,_⟩ := nameFor_complete g e'
  exact ⟨fuel,(m,ms),by rw [lowerC,e,Option.bind_some,hm]; rfl⟩

/-- The rank of a smaller root has a name with cuts in every larger root: the navigator on
the smaller root itself. -/
theorem boundary_cut (g : Jumps T F) {m n : ℕ} (l : m < n) :
    ∃ fuel bs, nameFor T fuel n (family T m) = some bs ∧
      denotesC T (n,bs) (ceilingAt (stage F m)) := by
  have hn := rootAt g n
  have hm := rootAt g m
  have pre : family T m <+: family T n := ordered l.le
  have len : (family T m).length < (family T n).length := by
    rcases Nat.lt_or_ge (family T m).length (family T n).length with x|x
    · exact x
    · have eq := pre.eq_of_length_le x
      have same := hasRankRaw_unique hm.2 (eq ▸ hn.2)
      exact absurd same (ceiling_strict g l).ne
  obtain ⟨xs,k⟩ := prefix_named hn.2 hn.1 hm.2 pre hm.1.valid.base_len len
  have e : nameChild T (n,number xs) = some (family T m) := by
    rw [← k]
    exact nameChild_code T (n,xs)
  obtain ⟨fuel,bs,hb,hc⟩ := nameFor_complete g e
  obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound g hc
  rw [hasRankRaw_unique rx hm.2] at dx
  exact ⟨fuel,bs,hb,dx⟩

/-- Whether a name of root `n` can be moved to the smaller root `m` is decided by one
comparison with the name of the boundary. -/
theorem lower_test (g : Jumps T F) {m n : ℕ} {ms bs : List Step} (p : denotesC T (n,ms) a)
    (q : denotesC T (n,bs) (ceilingAt (stage F m))) :
    ltCut T (n,ms) (n,bs) = true ↔ ∃ k, denotes T (m,k) a :=
  (comparisonC g p q).trans (named (dataAt g m).2).symm

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.lowerC_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.lowerC_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.boundary_cut
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.lower_test

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedC_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedC_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedC_described
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedC_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedC_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.child_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.name_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.normC_same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.normC_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.normC_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.normC_iff
