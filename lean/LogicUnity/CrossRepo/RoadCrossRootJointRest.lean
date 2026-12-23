import LogicUnity.CrossRepo.RoadCrossRootJointProgram
/-!
# The closure of a clause, and the tapes that remain

* `JointInput K`: composite inputs and `K`, closed under isolated sums, ω-pointers and unary
  calls. `nameJ_halts`: over a clause that settles on `K` the translator returns on it.
* `Prime`: a limit tape that is no composite input, no isolated sum of two proper summands and
  no ω-pointer over a stable isolated body. `joint_of_primes`: a valid ranked tape lies in the
  closure as soon as its prime parts lie in `K`. `translator_of_primes`: a clause that is sound
  on the tapes below the height and settles on the prime ones gives a translator for all.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds
variable {P Q U D : Pat} {x y : O} {i j : CutAddr} {S K K' : Pat → Prop} {g : Clause}

/-! ## The closure -/

inductive JointInput (K : Pat → Prop) : Pat → Prop
  | mixed {P : Pat} (r : recognized epsStep P = true) : JointInput K P
  | path {P : Pat} {n : ℕ} (r : Reaches (family epsStep n) P) : JointInput K P
  | pure {P : Pat} (v : Valid P) (q : RawNodeProjection.Pure P) : JointInput K P
  | block {U : Pat} {x : O} (p : Assembled U x) : JointInput K (stem++U)
  | extra {P : Pat} (v : Valid P) (k : K P) : JointInput K P
  | add {U D : Pat} (u : JointInput K U) (v : JointInput K (base++D))
      (s : Stable U) (h : Isolated D) : JointInput K (inflate U D)
  | times {D : Pat} (u : JointInput K (base++D)) (s : Stable (base++D))
      (h : Isolated D) (l : 0<D.length) : JointInput K (omegaPointer D)
  | back {P Q : Pat} (q : JointInput K Q) (v : Valid P) (w : Unary P Q) : JointInput K P

theorem JointInput.valid (h : JointInput K P) : Valid P := by
  induction h with
  | mixed r => exact (Covered.mixed (T:=epsStep) r).valid epsilon_jump
  | path r => exact (Covered.path (T:=epsStep) r).valid epsilon_jump
  | pure v _ => exact v
  | block p => exact p.block.root.valid
  | extra v _ => exact v
  | add _ _ _ _ u v => exact inflate_valid u v
  | times _ _ _ l u => exact omega_valid u l
  | back _ v _ _ => exact v

theorem JointInput.mono (k : ∀ P, K P → K' P) (h : JointInput K P) : JointInput K' P := by
  induction h with
  | mixed r => exact .mixed r
  | path r => exact .path r
  | pure v q => exact .pure v q
  | block p => exact .block p
  | extra v h => exact .extra v (k _ h)
  | add _ _ s h u v => exact .add u v s h
  | times _ s h l u => exact .times u s h l
  | back _ v w q => exact .back q v w

theorem recipe_joint : ∀ (a : Recipe) {P : Pat}, a.replay epsStep = some P → JointInput K P
  | .mixed Q, P, l => by
    unfold Recipe.replay at l
    split at l
    next r => obtain rfl := Option.some.inj l; exact .mixed r
    next => cases l
  | .path n ys, P, l => .path (walk_reach l)
  | .add u v, P, l => by
    unfold Recipe.replay at l
    obtain ⟨U,a,l⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨V,b,l⟩ := Option.bind_eq_some_iff.mp l
    split at l
    next c =>
      obtain rfl := Option.some.inj l
      obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp c
      have vu := Covered.valid (T:=epsStep) epsilon_jump ⟨u,a⟩
      have vv := Covered.valid (T:=epsStep) epsilon_jump ⟨v,b⟩
      exact .add (recipe_joint u a) (by rw [peel vv]; exact recipe_joint v b)
        ((stableOK_iff vu).mp s) (isolatedOK_iff.mp t)
    next => cases l
  | .times v, P, l => by
    unfold Recipe.replay at l
    obtain ⟨V,b,l⟩ := Option.bind_eq_some_iff.mp l
    split at l
    next c =>
      obtain rfl := Option.some.inj l
      obtain ⟨c,k⟩ := Bool.and_eq_true_iff.mp c
      obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp c
      have vv := Covered.valid (T:=epsStep) epsilon_jump ⟨v,b⟩
      exact .times (by rw [peel vv]; exact recipe_joint v b)
        (by rw [peel vv]; exact (stableOK_iff vv).mp s) (isolatedOK_iff.mp t) (of_decide_eq_true k)
    next => cases l
  | .back Q v, P, l => by
    unfold Recipe.replay at l
    obtain ⟨V,b,l⟩ := Option.bind_eq_some_iff.mp l
    split at l
    next c =>
      obtain rfl := Option.some.inj l
      obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp c
      exact .back (recipe_joint v b) (valid_iff_syntax.mpr s) (of_decide_eq_true t)
    next => cases l

/-- The closure contains every composite input. -/
theorem of_composite (h : CompositeInput P) : JointInput K P := by
  induction h with
  | old c => exact recipe_joint c.choose c.choose_spec
  | pure v q => exact .pure v q
  | block p => exact .block p
  | add _ _ s h u v => exact .add u v s h
  | times _ s h l u => exact .times u s h l
  | back _ v w q => exact .back q v w

/-! ## Halting -/

def SettlesOn (K : Pat → Prop) (g : Clause) : Prop := ∀ {P}, K P → Some' fun f => g f P

theorem leaf_done (v : Valid P) (h : Some' fun f => leafJ g f P) : Done g P :=
  .alt v (K:=0) fun _ _ => ⟨h.choose,fun f l => orElse_right (h.choose_spec f l)⟩

theorem JointInput.done (cl : Closed S) (sd : SoundOn S g) (st : SettlesOn K g)
    (h : JointInput K P) : S P → Done g P := by
  induction h with
  | @mixed P r =>
    intro _
    obtain ⟨f,i,e⟩ := (transMixedQ_domain epsilon_jump).mpr r
    exact leaf_done ((Covered.mixed (T:=epsStep) r).valid epsilon_jump) ⟨f,fun f' hf =>
      orElse_left (orElse_right (by rw [transMixedQ_mono hf e]; rfl))⟩
  | path r =>
    intro _
    obtain ⟨f,e⟩ := endpointE_halts epsilon_jump r
    exact leaf_done ((Covered.path (T:=epsStep) r).valid epsilon_jump) ⟨f,fun f' hf =>
      orElse_left (orElse_left (e f' hf))⟩
  | pure v q => exact fun _ => .pure v q
  | block p => exact fun _ => .block p
  | extra v k =>
    intro _
    obtain ⟨f,e⟩ := st k
    exact leaf_done v ⟨f,fun f' hf => orElse_right
      (firstSome_hits (c:=f) (e f le_rfl) (Nat.lt_succ_of_le hf))⟩
  | add u v s h p q =>
    intro hS
    obtain ⟨a,b⟩ := cl.sum u.valid s v.valid h hS
    exact .sum cl sd hS (p a) (q b) u.valid v.valid s h
  | times u s h l p =>
    exact fun hS => .times cl sd hS (p (cl.body u.valid s h l hS)) u.valid s h l
  | back _ v w p => exact fun hS => .back cl sd hS (p (cl.unary v w hS)) v w

/-- **Halting on the closure.** -/
theorem nameJ_halts (cl : Closed S) (sd : SoundOn S g) (st : SettlesOn K g)
    (h : JointInput K P) (hS : S P) :
    ∃ N, ∀ fuel, N ≤ fuel → (nameJ g fuel P).isSome = true := by
  obtain ⟨K,d⟩ := h.done cl sd st hS
  obtain ⟨N,d⟩ := d K le_rfl
  exact ⟨max N K,fun f hf => firstSome_hits (c:=K) (d f (by omega)) (by omega)⟩

/-! ## A limit law as a clause -/

def ofLaw (f : LimitCodeC) : Clause := fun n P =>
  if patternSyntax P = true then (f P n).map toE else none

theorem ofLaw_sound {f : LimitCodeC} (h : LimitLawOnC K f) : SoundOn Low (ofLaw f) := by
  rintro P n i ⟨x,r,l⟩ e
  unfold ofLaw at e
  split at e
  next v =>
    obtain ⟨j,e',rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨x,r,denotesE_of (h.safe ⟨valid_iff_syntax.mpr v,r,l⟩ e')⟩
  next => cases e

theorem ofLaw_settles {f : LimitCodeC} (h : LimitLawOnC K f) :
    SettlesOn (fun P => Valid P ∧ K P) (ofLaw f) := by
  rintro P ⟨v,k⟩
  obtain ⟨N,h⟩ := h.solves k
  refine ⟨N,fun f l => ?_⟩
  dsimp only
  rw [ofLaw,if_pos (valid_iff_syntax.mp v),Option.isSome_map]
  exact h f l

/-- **Every limit law extends to the closure of its class.** -/
theorem law_extends {f : LimitCodeC} (h : LimitLawOnC K f) (c : JointInput K P)
    (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ i, nameJ (ofLaw f) fuel P = some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  have c' : JointInput (fun P => Valid P ∧ K P) P := by
    clear t low
    induction c with
    | mixed r => exact .mixed r
    | path r => exact .path r
    | pure v q => exact .pure v q
    | block p => exact .block p
    | extra v h => exact .extra v ⟨v,h⟩
    | add _ _ s h u v => exact .add u v s h
    | times _ s h l u => exact .times u s h l
    | back _ v w q => exact .back q v w
  obtain ⟨N,a⟩ := nameJ_halts low_closed (ofLaw_sound h) (ofLaw_settles h) c' low
  refine ⟨N,fun f l => ?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a f l)
  obtain ⟨_,y,r,d⟩ := nameJ_sound low_closed (ofLaw_sound h) low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ d⟩

/-! ## The rest -/

/-- `Q` is met by the recursion from `P`. -/
inductive Part : Pat → Pat → Prop
  | refl (P : Pat) : Part P P
  | unary {P P' Q : Pat} (w : Unary P P') (h : Part P' Q) : Part P Q
  | left {U D Q : Pat} (u : Valid U) (s : Stable U) (d : Isolated D) (h : Part U Q) : Part (inflate U D) Q
  | right {U D Q : Pat} (u : Valid U) (s : Stable U) (d : Isolated D) (h : Part (base++D) Q) :
      Part (inflate U D) Q
  | body {D Q : Pat} (s : Stable (base++D)) (d : Isolated D) (h : Part (base++D) Q) :
      Part (omegaPointer D) Q

/-- A limit tape that no rule of the recursion takes apart. -/
structure Prime (P : Pat) : Prop where
  valid : Valid P
  limit : Raw.case P = .limit
  outside : ¬ CompositeInput P
  sum : ∀ U D, P = inflate U D → D ≠ [] → 2 < U.length → Valid U → Stable U →
    Valid (base++D) → ¬ Isolated D
  omega : ∀ D, P = omegaPointer D → Stable (base++D) → ¬ Isolated D

theorem base_pure : RawNodeProjection.Pure base := by
  unfold RawNodeProjection.Pure; decide

/-- **A valid ranked tape lies in the closure as soon as its prime parts lie in the class.** -/
theorem joint_of_primes (v : Valid P) (r : Ranked P) (h : ∀ Q, Part P Q → Prime Q → K Q) :
    JointInput K P := by
  revert h
  refine parts_induction (C:=fun P => (∀ Q, Part P Q → Prime Q → K Q) → JointInput K P)
    ?_ v r
  intro P v r one two three h
  have go : ∀ Q, Unary P Q → JointInput K P := fun Q w =>
    .back (one Q w fun R p => h R (.unary w p)) v w
  cases c : Raw.case P with
  | del => exact go P.dropLast (.inl ⟨c,rfl⟩)
  | successor => exact go P.dropLast (.inr (.inr ⟨c,rfl⟩))
  | M =>
    obtain ⟨x,r⟩ := r
    cases r with
    | trans _ m _ => exact go _ (.inr (.inl ⟨c,m⟩))
    | zero c' => rw [c] at c'; cases c'
    | del c' _ => rw [c] at c'; cases c'
    | succ c' _ => rw [c] at c'; cases c'
    | lim _ _ c' _ _ => rw [c] at c'; cases c'
  | zero =>
    have l := to_base r.choose_spec v
    rcases reaches_head l with e|⟨m,Q,e,_⟩
    · rw [←e]; exact .pure (e ▸ v) base_pure
    · simp [rawStep,c] at e
  | limit =>
    by_cases a : CompositeInput P
    · exact of_composite a
    by_cases b : ∃ U D, P = inflate U D ∧ D ≠ [] ∧ 2 < U.length ∧ Valid U ∧ Stable U ∧
        Valid (base++D) ∧ Isolated D
    · obtain ⟨U,D,rfl,dn,lu,vu,su,vd,d⟩ := b
      obtain ⟨p,q⟩ := two U D rfl dn lu vu su vd d
      exact .add (p fun R k => h R (.left vu su d k)) (q fun R k => h R (.right vu su d k)) su d
    by_cases b' : ∃ D, P = omegaPointer D ∧ Stable (base++D) ∧ Isolated D
    · obtain ⟨D,rfl,s,d⟩ := b'
      obtain ⟨vd,l⟩ := omega_body v
      exact .times (three D rfl vd s d l fun R k => h R (.body s d k)) s d l
    exact .extra v (h P (.refl P) ⟨v,c,a,
      fun U D e dn lu vu su vd d => b ⟨U,D,e,dn,lu,vu,su,vd,d⟩,fun D e s d => b' ⟨D,e,s,d⟩⟩)

/-- So a tape outside the closure has a prime part outside the class. -/
theorem prime_part (v : Valid P) (r : Ranked P) (h : ¬ JointInput K P) :
    ∃ Q, Part P Q ∧ Prime Q ∧ ¬ K Q := by
  by_contra n
  exact h (joint_of_primes v r fun Q p q => by_contra fun k => n ⟨Q,p,q,k⟩)

/-- Parts of a tape below the height are below the height. -/
theorem Part.low (p : Part P Q) : Valid P → Low P → Valid Q ∧ Low Q := by
  induction p with
  | refl => exact fun v l => ⟨v,l⟩
  | unary w _ ih => exact fun v l => ih (raw_call_valid v (unary_step w)) (low_closed.unary v w l)
  | left vu s d _ ih =>
    intro v l
    exact ih vu (low_closed.sum vu s (deflate_valid vu v) d l).1
  | right vu s d _ ih =>
    intro v l
    exact ih (deflate_valid vu v) (low_closed.sum vu s (deflate_valid vu v) d l).2
  | body s d _ ih =>
    intro v l
    obtain ⟨vd,p⟩ := omega_body v
    exact ih vd (low_closed.body vd s d p l)

/-- **CROSS-ROOT reduced to prime tapes.** A clause that is sound on the tapes ranked below the
height and settles on the prime ones gives a translator for every tape below the height. -/
theorem translator_of_primes (sd : SoundOn Low g)
    (st : SettlesOn (fun P => Prime P ∧ Low P) g) (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ i, nameJ g fuel P = some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  have c : JointInput (fun P => Prime P ∧ Low P) P :=
    joint_of_primes t.1 ⟨_,t.2.1⟩ fun Q p q => ⟨q,(p.low t.1 low).2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed sd st c low
  refine ⟨N,fun f l => ?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a f l)
  obtain ⟨_,y,r,d⟩ := nameJ_sound low_closed sd low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ d⟩

/-- **The shape of the rest.** A ranked prime tape reaches a deletion, or is an ω-pointer tape
whose body starts with the leaf row and is unstable or not isolated, or is a closing row over
the stem. -/
theorem Prime.shape (p : Prime P) (r : Ranked P) :
    (∃ Q, Reaches P Q ∧ Raw.case Q = .del) ∨
      (∃ D, P = omegaPointer (nodeRow 0 3 :: D) ∧
        ¬ (Stable (base++nodeRow 0 3 :: D) ∧ Isolated (nodeRow 0 3 :: D))) ∨
      ∃ U S, P = stem++closeAt U S := by
  rcases nodel_limit_split p.valid p.limit r with d|⟨_,_,⟨D,e⟩|c⟩
  · exact .inl d
  · exact .inr (.inl ⟨D,e,fun h => p.omega _ e h.1 h.2⟩)
  · exact .inr (.inr c)

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.law_extends
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.joint_of_primes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.translator_of_primes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Joint.Prime.shape
