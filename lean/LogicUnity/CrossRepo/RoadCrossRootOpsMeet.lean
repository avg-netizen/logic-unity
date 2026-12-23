import LogicUnity.CrossRepo.RoadCrossRootOpsNames

/-!
# CROSS-ROOT: comparison in the common class, by names and by terms

* `cl_term`: the ordinal of a term is in `Cl A` if the ranks of its letters are; so terms over the table have names (`term_name`).
* `cmpC A f P Q`: comparison of two tapes: by names, by terms over descriptions, or by a third tape that has both and lies between.
  **`cmpC_spec`**: every answer is right. **`cmpC_iff`**: exactly where there is an answer.
* `canonC`: canonical tapes on the named tapes: `canonC_spec`, `canonC_iff`.
* `gap_silent`: with the standard table the product and power rules are silent at every rank from `ε_(ε₀)` up to the seed.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te Some' AtomsOk Cl opR opR_sound opR_settles opR_only named_iff cl_op cl_pos cl_gap opens_eps)
open Joint (JointInput)
variable {U V W P Q R : Pat} {x y z : O} {n k f : ℕ} {i j : CutAddr} {A : ℕ → Pat}

/-! ## Terms and names -/

/-- Every letter of the term has a rank in the closure. -/
def LettersIn (A : ℕ → Pat) : Te Ix → Prop
  | .z => True
  | .pw e r => LettersIn A e ∧ LettersIn A r
  | .ep D r => Cl A D.d.rank ∧ LettersIn A r

/-- **A term whose letters are in the table has its ordinal in the closure.** -/
theorem cl_term : ∀ {t : Te Ix}, LettersIn A t → Cl A (vl t)
  | .z, _ => .zero
  | .pw _ _, h => .add (.exp (cl_term h.1)) (cl_term h.2)
  | .ep D r, h => by rw [vl_ep]; exact .add h.1 (cl_term h.2)

/-- **Every term with attained letters has exactly one canonical name.** (Existence.) -/
theorem term_name {t : Te Ix} (h : AllAtt t) : ∃! j, CanAt j (vl t) := by
  obtain ⟨j,q,u⟩ := canon_all (all_height h)
  exact ⟨j,q,u⟩

/-- **At products and powers of ranks of terms over the table the rule answers.** -/
theorem term_rule (ok : AtomsOk epsStep A) (o : Compose.Op) {s t : Te Ix} (hs : LettersIn A s) (ht : LettersIn A t)
    (d : denotesE epsStep i (vl s)) (e : denotesE epsStep j (vl t)) : ∃ f, (opR epsStep A o f i j).isSome = true :=
  (rule_iff ok o d e).mpr ⟨cl_term hs,cl_term ht⟩

/-- **Where the standard table fails below the seed**: a product or a power with a rank from `ε_(ε₀)` up to the seed gets no answer. -/
theorem gap_silent (o : Compose.Op) (d : denotesE epsStep i x) (e : denotesE epsStep j y)
    (h : (ε_ (ε₀) ≤ x ∧ x < coreBound) ∨ (ε_ (ε₀) ≤ y ∧ y < coreBound)) : ∀ f, opR epsStep tabS o f i j = none := by
  intro f
  by_contra c
  obtain ⟨a,b⟩ := (rule_iff tabS_ok o d e).mp ⟨f,Option.isSome_iff_ne_none.mpr c⟩
  rcases h with h|h
  · exact h.1.not_gt ((cl_gap epsilon_jump epsilon_jump opens_eps opens_eps h.2).mp a)
  · exact h.1.not_gt ((cl_gap epsilon_jump epsilon_jump opens_eps opens_eps h.2).mp b)

/-! ## Comparison -/

/-- The first term, and the first name, found below a budget. -/
def pickTe (f : ℕ) (P : Pat) : Option (Te Ix) := firstSome (fun m => valP m P) f
def pickN (A : ℕ → Pat) (f : ℕ) (P : Pat) : Option CutAddr := firstSome (fun m => nameCl A m P) f

/-- The term program answers, the name program answers. -/
def HasT (P : Pat) : Prop := ∃ m, (valP m P).isSome = true
def HasN (A : ℕ → Pat) (P : Pat) : Prop := ∃ m, (nameCl A m P).isSome = true

theorem OrdP.hasT (h : OrdP P) : HasT P := h.some
theorem NamedC.hasN (ok : AtomsOk epsStep A) (h : NamedC A P) : HasN A P := by
  obtain ⟨N,a⟩ := nameCl_halts ok h
  exact ⟨N,a N le_rfl⟩

theorem pickTe_spec {t : Te Ix} (h : pickTe f P = some t) : RanksT P t := (firstSome_some h).elim fun _ h => valP_sound _ h
theorem pickN_spec (ok : AtomsOk epsStep A) (h : pickN A f P = some i) : ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  (firstSome_some h).elim fun _ h => (nameCl_sound ok h).2

theorem pickTe_hit (h : HasT P) : ∃ N, ∀ f, N ≤ f → ∃ t, pickTe f P = some t := by
  obtain ⟨m,h⟩ := h
  exact ⟨m+1,fun f l => Option.isSome_iff_exists.mp (firstSome_hits h (by omega))⟩
theorem pickN_hit (h : HasN A P) : ∃ N, ∀ f, N ≤ f → ∃ i, pickN A f P = some i := by
  obtain ⟨m,h⟩ := h
  exact ⟨m+1,fun f l => Option.isSome_iff_exists.mp (firstSome_hits (f:=fun m => nameCl A m P) h (by omega))⟩
theorem pickTe_has {t : Te Ix} (h : pickTe f P = some t) : HasT P := (firstSome_some h).elim fun m h => ⟨m,by rw [h]; rfl⟩
theorem pickN_has (h : pickN A f P = some i) : HasN A P := (firstSome_some h).elim fun m h => ⟨m,by rw [h]; rfl⟩

/-- Two comparisons with a middle ordinal. -/
def joinO : Ordering → Ordering → Option Ordering
  | .lt, .gt => none
  | .gt, .lt => none
  | .eq, o => some o
  | .lt, _ => some .lt
  | .gt, _ => some .gt

theorem joinO_spec {a b o : Ordering} (p : a.Compares x z) (q : b.Compares z y) (h : joinO a b = some o) : o.Compares x y := by
  cases a <;> cases b <;> cases h <;> simp only [Ordering.Compares] at p q ⊢
  · exact p.trans q
  · exact q ▸ p
  · exact p ▸ q
  · exact p.trans q
  · exact p ▸ q
  · exact q ▸ p
  · exact q.trans p

theorem joinO_hit {a b : Ordering} (p : a.Compares x z) (q : b.Compares z y) (h : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) :
    (joinO a b).isSome = true := by
  cases a <;> cases b <;> simp only [Ordering.Compares] at p q <;> first | rfl | skip
  · rcases h with h|h
    · exact absurd q h.2.not_gt
    · exact absurd p h.2.not_gt
  · rcases h with h|h
    · exact absurd p h.1.not_gt
    · exact absurd q h.1.not_gt

/-- The `n`-th tape. -/
def nthT (n : ℕ) : Pat := (Encodable.decode (α:=Pat) n).getD []
theorem nthT_all (P : Pat) : ∃ n, nthT n = P := ⟨Encodable.encode P,by rw [nthT,Encodable.encodek]; rfl⟩

/-- `P` by its term, `Q` by its name, and a tape between that has both. -/
def cmpMid (A : ℕ → Pat) (f : ℕ) (P Q : Pat) : Option Ordering :=
  (pickTe f P).bind fun t => (pickN A f Q).bind fun j => firstSome (fun n =>
    (pickTe f (nthT n)).bind fun s => (pickN A f (nthT n)).bind fun i => joinO (Te.cmp t s) (cmpE epsStep i j)) f

/-- **Comparison of two tapes**, with a budget. -/
def cmpC (A : ℕ → Pat) (f : ℕ) (P Q : Pat) : Option Ordering :=
  ((((pickN A f P).bind fun i => (pickN A f Q).map fun j => cmpE epsStep i j).orElse
    fun _ => (pickTe f P).bind fun s => (pickTe f Q).map fun t => Te.cmp s t).orElse
    fun _ => cmpMid A f P Q).orElse fun _ => (cmpMid A f Q P).map Ordering.swap

theorem cmpMid_spec (ok : AtomsOk epsStep A) {o : Ordering} (h : cmpMid A f P Q = some o) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    o.Compares x y := by
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,h⟩ := firstSome_some h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
  have T := pickTe_spec ht
  have S := pickTe_spec hs
  obtain ⟨y',ry,dj⟩ := pickN_spec ok hj
  obtain ⟨z,rz,di⟩ := pickN_spec ok hi
  obtain rfl := hasRankRaw_unique ry hy
  obtain rfl := hasRankRaw_unique S.rank rz
  rw [hasRankRaw_unique hx T.rank]
  exact joinO_spec (Te.cmp_spec T.nf S.nf) (cmpE_spec epsilon_jump di dj) h

/-- **Every answer is right.** -/
theorem cmpC_spec (ok : AtomsOk epsStep A) {o : Ordering} (h : cmpC A f P Q = some o) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    o.Compares x y := by
  rcases Compose.Tm.orElse_cases h with h|h
  · rcases Compose.Tm.orElse_cases h with h|h
    · rcases Compose.Tm.orElse_cases h with h|h
      · obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨a,ra,da⟩ := pickN_spec ok hi
        obtain ⟨b,rb,db⟩ := pickN_spec ok hj
        rw [hasRankRaw_unique hx ra,hasRankRaw_unique hy rb]
        exact cmpE_spec epsilon_jump da db
      · obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
        have S := pickTe_spec hs
        have T := pickTe_spec ht
        rw [hasRankRaw_unique hx S.rank,hasRankRaw_unique hy T.rank]
        exact Te.cmp_spec S.nf T.nf
    · exact cmpMid_spec ok h hx hy
  · obtain ⟨o',h',rfl⟩ := Option.map_eq_some_iff.mp h
    exact Ordering.compares_swap.mpr (cmpMid_spec ok h' hy hx)

/-- `P` has a term, `Q` a name, and some tape with both has its rank between theirs. -/
def MidT (A : ℕ → Pat) (P Q : Pat) : Prop := HasT P ∧ HasN A Q ∧ ∃ R, HasT R ∧ HasN A R ∧
  ∃ x y z, HasRankRaw P x ∧ HasRankRaw Q y ∧ HasRankRaw R z ∧ ((x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x))

theorem mid_hit (ok : AtomsOk epsStep A) (h : MidT A P Q) : ∃ f, (cmpMid A f P Q).isSome = true := by
  obtain ⟨p,q,R,a,b,x,y,z,hx,hy,hz,l⟩ := h
  obtain ⟨N₁,h₁⟩ := pickTe_hit p
  obtain ⟨N₂,h₂⟩ := pickN_hit q
  obtain ⟨N₃,h₃⟩ := pickTe_hit a
  obtain ⟨N₄,h₄⟩ := pickN_hit b
  obtain ⟨n,rfl⟩ := nthT_all R
  refine ⟨N₁+N₂+N₃+N₄+n+1,?_⟩
  obtain ⟨t,ht⟩ := h₁ (N₁+N₂+N₃+N₄+n+1) (by omega)
  obtain ⟨j,hj⟩ := h₂ (N₁+N₂+N₃+N₄+n+1) (by omega)
  obtain ⟨s,hs⟩ := h₃ (N₁+N₂+N₃+N₄+n+1) (by omega)
  obtain ⟨i,hi⟩ := h₄ (N₁+N₂+N₃+N₄+n+1) (by omega)
  have T := pickTe_spec ht
  have S := pickTe_spec hs
  obtain ⟨y',ry,dj⟩ := pickN_spec ok hj
  obtain ⟨z',rz,di⟩ := pickN_spec ok hi
  obtain rfl := hasRankRaw_unique ry hy
  obtain rfl := hasRankRaw_unique rz hz
  obtain rfl := hasRankRaw_unique S.rank rz
  obtain rfl := hasRankRaw_unique T.rank hx
  unfold cmpMid
  rw [ht,hj]
  refine firstSome_hits (c:=n) ?_ (by omega)
  rw [hs,hi]
  exact joinO_hit (Te.cmp_spec T.nf S.nf) (cmpE_spec epsilon_jump di dj) l

theorem mid_of (ok : AtomsOk epsStep A) (h : (cmpMid A f P Q).isSome = true) : MidT A P Q := by
  obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,h⟩ := firstSome_some h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
  have T := pickTe_spec ht
  have S := pickTe_spec hs
  obtain ⟨y,ry,dj⟩ := pickN_spec ok hj
  obtain ⟨z,rz,di⟩ := pickN_spec ok hi
  obtain rfl := hasRankRaw_unique S.rank rz
  refine ⟨pickTe_has ht,pickN_has hj,nthT n,pickTe_has hs,pickN_has hi,_,_,_,T.rank,ry,rz,?_⟩
  have p := Te.cmp_spec T.nf S.nf
  have q := cmpE_spec epsilon_jump di dj
  revert p q h
  generalize Te.cmp t s = a
  generalize cmpE epsStep i j = b
  intro h p q
  cases a <;> cases b <;> cases h <;> simp only [Ordering.Compares] at p q
  · exact .inl ⟨p.le,q.le⟩
  · exact .inl ⟨p.le,q.le⟩
  · exact .inl ⟨p.le,q.le⟩
  · exact .inl ⟨p.le,q.le⟩
  · exact .inr ⟨q.le,p.ge⟩
  · exact .inr ⟨q.ge,p.le⟩
  · exact .inr ⟨q.le,p.le⟩

/-- **Exactly where the comparison answers**: both tapes have names, both have terms, or a tape with both lies between them. -/
theorem cmpC_iff (ok : AtomsOk epsStep A) : (∃ f, (cmpC A f P Q).isSome = true) ↔
    (HasN A P ∧ HasN A Q) ∨ (HasT P ∧ HasT Q) ∨ MidT A P Q ∨ MidT A Q P := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp h
    rcases Compose.Tm.orElse_cases h with h|h
    · rcases Compose.Tm.orElse_cases h with h|h
      · rcases Compose.Tm.orElse_cases h with h|h
        · obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨j,hj,_⟩ := Option.map_eq_some_iff.mp h
          exact .inl ⟨pickN_has hi,pickN_has hj⟩
        · obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨t,ht,_⟩ := Option.map_eq_some_iff.mp h
          exact .inr (.inl ⟨pickTe_has hs,pickTe_has ht⟩)
      · exact .inr (.inr (.inl (mid_of ok (Option.isSome_iff_exists.mpr ⟨_,h⟩))))
    · obtain ⟨o,h,_⟩ := Option.map_eq_some_iff.mp h
      exact .inr (.inr (.inr (mid_of ok (Option.isSome_iff_exists.mpr ⟨_,h⟩))))
  · rintro (⟨p,q⟩|⟨p,q⟩|h|h)
    · obtain ⟨N,p⟩ := pickN_hit p
      obtain ⟨M,q⟩ := pickN_hit q
      obtain ⟨i,hi⟩ := p (N+M) (by omega)
      obtain ⟨j,hj⟩ := q (N+M) (by omega)
      exact ⟨N+M,orElse_some' (orElse_some' (orElse_some' (by rw [hi,hj]; rfl)))⟩
    · obtain ⟨N,p⟩ := pickTe_hit p
      obtain ⟨M,q⟩ := pickTe_hit q
      obtain ⟨i,hi⟩ := p (N+M) (by omega)
      obtain ⟨j,hj⟩ := q (N+M) (by omega)
      exact ⟨N+M,orElse_some' (orElse_some' (orElse_some (by rw [hi,hj]; rfl)))⟩
    · obtain ⟨f,h⟩ := mid_hit ok h
      exact ⟨f,orElse_some' (orElse_some h)⟩
    · obtain ⟨f,h⟩ := mid_hit ok h
      exact ⟨f,orElse_some (by rw [Option.isSome_map]; exact h)⟩

/-- **On `OrdP` and on the named tapes the comparison answers**; between them if a rank of `OrdZ` lies between. -/
theorem cmpC_halts (ok : AtomsOk epsStep A) (h : (OrdP P ∧ OrdP Q) ∨ (NamedC A P ∧ NamedC A Q) ∨
    (OrdP P ∧ NamedC A Q ∧ ∃ R x y z, OrdZ R ∧ HasRankRaw P x ∧ HasRankRaw Q y ∧ HasRankRaw R z ∧ ((x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)))) :
    ∃ f, (cmpC A f P Q).isSome = true := by
  refine (cmpC_iff ok).mpr ?_
  rcases h with ⟨p,q⟩|⟨p,q⟩|⟨p,q,R,x,y,z,r,hx,hy,hz,l⟩
  · exact .inr (.inl ⟨p.hasT,q.hasT⟩)
  · exact .inl ⟨p.hasN ok,q.hasN ok⟩
  · exact .inr (.inr (.inl ⟨p.hasT,q.hasN ok,R,r.toP.hasT,(r.toK.named (A:=A)).hasN ok,x,y,z,hx,hy,hz,l⟩))

/-! ## Canonical tapes on the named tapes -/

/-- The first name found for a tape. -/
def findNm (A : ℕ → Pat) (P : Pat) (h : HasN A P) : CutAddr := (nameCl A (Nat.find h) P).get (Nat.find_spec h)

theorem findNm_spec (ok : AtomsOk epsStep A) (h : HasN A P) : ∃ x, HasRankRaw P x ∧ denotesE epsStep (findNm A P h) x :=
  (nameCl_sound ok (Option.some_get _).symm).2

/-- **The canonical tape** of a tape with a name: the end of the walk of the canonical name. -/
def canonC (A : ℕ → Pat) (P : Pat) (h : HasN A P) : Pat := ((canO (findNm A P h)).map tapeN).getD []

theorem canonC_name (ok : AtomsOk epsStep A) (h : HasN A P) (r : HasRankRaw P x) : ∃ j, CanAt j x ∧ canonC A P h = tapeN j := by
  obtain ⟨y,s,d⟩ := findNm_spec ok h
  obtain rfl := hasRankRaw_unique s r
  obtain ⟨j,e,c⟩ := canO_spec d
  exact ⟨j,c,by rw [canonC,e]; rfl⟩

/-- It is in `OrdK` and has the same rank. -/
theorem canonC_spec (ok : AtomsOk epsStep A) (h : HasN A P) (r : HasRankRaw P x) : OrdK (canonC A P h) ∧ HasRankRaw (canonC A P h) x := by
  obtain ⟨j,c,e⟩ := canonC_name ok h r
  rw [e]; exact tapeN_spec c.1

/-- **Equal canonical tapes exactly for equal ranks.** -/
theorem canonC_iff (ok : AtomsOk epsStep A) (h : HasN A P) (k : HasN A Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) :
    x = y ↔ canonC A P h = canonC A Q k := by
  constructor
  · rintro rfl
    obtain ⟨i,c,e⟩ := canonC_name ok h r
    obtain ⟨j,d,q⟩ := canonC_name ok k s
    rw [e,q,c.unique d]
  · intro e
    have a := (canonC_spec ok h r).2
    rw [e] at a
    exact hasRankRaw_unique a (canonC_spec ok k s).2

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpC_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpC_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.gap_silent
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.canonC_iff
