import LogicUnity.CrossRepo.RoadCrossRootOpsUnique

/-!
# CROSS-ROOT: the canonical names as a decidable linear order with sum, ·ω, subtraction and predecessor

`CNam`: the canonical names. `CNam.ord a`: the ordinal of a name (a notion for proofs, not a program).
* `ord_inj`, `ord_lt`, `ord_onto`, **`ordIso`**: `CNam` is order isomorphic to the ordinals below `height εF`. The order is decided by `ltE` (`cmp_names`).
* Programs that always answer, by search over the budget: `0`, `1`, `a + b`, `n • a`, `mulW a`, `a - b`, `kindC a`, `predC a`, with the exact ordinals
  **`ord_add`**, **`ord_nsmul`**, **`ord_mulW`**, **`ord_sub`**, **`kindC_spec`**, **`ord_predC`**.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (named_iff)
open Order (IsSuccLimit)
variable {P Q : Pat} {x y : O} {i j : CutAddr}

/-- **The canonical names.** -/
def CNam : Type := {j : CutAddr // ∃ i, ∃ h : isName i = true, j = canN i h}
instance : DecidableEq CNam := inferInstanceAs (DecidableEq {j : CutAddr // ∃ i, ∃ h : isName i = true, j = canN i h})

/-- The canonical form of a name. -/
def mkNm (i : CutAddr) (h : isName i = true) : CNam := ⟨canN i h,i,h,rfl⟩

namespace CNam
variable {a b c : CNam}

theorem has_ord (a : CNam) : ∃ x, denotesE epsStep a.1 x := by
  obtain ⟨_,i,h,rfl⟩ := a
  obtain ⟨x,d⟩ := isName_iff.mp h
  exact ⟨x,canN_spec h d⟩

/-- The ordinal of a canonical name. -/
noncomputable def ord (a : CNam) : O := a.has_ord.choose
theorem ord_spec (a : CNam) : denotesE epsStep a.1 a.ord := a.has_ord.choose_spec
theorem ord_eq (d : denotesE epsStep a.1 x) : a.ord = x := denotesE_unique a.ord_spec d
theorem isN (a : CNam) : isName a.1 = true := isName_iff.mpr ⟨_,a.ord_spec⟩

theorem ord_mk (h : isName i = true) (d : denotesE epsStep i x) : (mkNm i h).ord = x := ord_eq (canN_spec h d)

/-- **Equal ordinals, equal names.** -/
theorem ord_inj (e : a.ord = b.ord) : a = b := by
  have da := a.ord_spec
  have db := b.ord_spec
  rw [e] at da
  obtain ⟨_,i,h,rfl⟩ := a
  obtain ⟨_,j,k,rfl⟩ := b
  obtain ⟨u,du⟩ := isName_iff.mp h
  obtain ⟨v,dv⟩ := isName_iff.mp k
  obtain rfl := denotesE_unique (canN_spec h du) da
  obtain rfl := denotesE_unique (canN_spec k dv) db
  exact Subtype.ext (canN_eq h k du dv)

theorem ord_iff : a = b ↔ a.ord = b.ord := ⟨fun e => e ▸ rfl,ord_inj⟩
theorem ord_lt (a : CNam) : a.ord < height εF := low_of_name a.ord_spec
theorem ord_onto (l : x < height εF) : ∃ a : CNam, a.ord = x := by
  obtain ⟨i,d⟩ := (named_iff epsilon_jump).mpr l
  exact ⟨mkNm i (isName_iff.mpr ⟨x,d⟩),ord_mk _ d⟩

/-- The canonical form of a canonical name is itself. -/
theorem mk_self (a : CNam) (h : isName a.1 = true) : mkNm a.1 h = a := ord_inj (ord_mk h a.ord_spec)

/-! ## Order -/

instance : LT CNam := ⟨fun a b => a.ord < b.ord⟩
instance : LE CNam := ⟨fun a b => a.ord ≤ b.ord⟩
theorem lt_ord : a < b ↔ a.ord < b.ord := .rfl
theorem le_ord : a ≤ b ↔ a.ord ≤ b.ord := .rfl
instance decLt (a b : CNam) : Decidable (a < b) := decidable_of_iff (ltE epsStep a.1 b.1 = true) (comparisonE epsilon_jump a.ord_spec b.ord_spec)
instance decLe (a b : CNam) : Decidable (a ≤ b) := decidable_of_iff (¬ b < a) (not_lt (α:=O))

/-- **The names in their order**, with the comparison as decision. -/
instance : LinearOrder CNam where
  le_refl a := le_refl a.ord
  le_trans _ _ _ := le_trans (α:=O)
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (α:=O)
  le_antisymm _ _ h k := ord_inj (le_antisymm (α:=O) h k)
  le_total a b := le_total a.ord b.ord
  toDecidableLE := decLe
  toDecidableLT := decLt
  toDecidableEq := inferInstance

/-- **`cmpE` is the comparison of the order.** -/
theorem cmp_names (a b : CNam) : (cmpE epsStep a.1 b.1).Compares a b := by
  have h := cmpE_spec epsilon_jump a.ord_spec b.ord_spec
  revert h
  cases cmpE epsStep a.1 b.1
  exacts [id,ord_inj,id]

/-- **The names are the ordinals below the height**, in their order. -/
noncomputable def ordIso : CNam ≃o Set.Iio (height εF) where
  toEquiv := .ofBijective (fun a => ⟨a.ord,a.ord_lt⟩)
    ⟨fun _ _ h => ord_inj (congrArg Subtype.val h),fun x => (ord_onto x.2).imp fun _ h => Subtype.ext h⟩
  map_rel_iff' := .rfl

instance : WellFoundedLT CNam := ⟨InvImage.wf ord wellFounded_lt⟩

/-! ## Search over the budget -/

/-- Some budget gives an answer, and every answer names `x`. -/
def RunOk (p : ℕ → Option CutAddr) (x : O) : Prop := (∃ f, (p f).isSome = true) ∧ ∀ f i, p f = some i → denotesE epsStep i x

/-- The canonical form of the first answer. -/
def runNm (p : ℕ → Option CutAddr) (h : ∃ x, RunOk p x) : CNam :=
  have e : ∃ f, (p f).isSome = true := h.elim fun _ h => h.1
  mkNm ((p (Nat.find e)).get (Nat.find_spec e)) (h.elim fun x h => isName_iff.mpr ⟨x,h.2 _ _ (Option.some_get _).symm⟩)

theorem ord_runNm {p : ℕ → Option CutAddr} (h : ∃ x, RunOk p x) (k : RunOk p x) : (runNm p h).ord = x :=
  ord_mk _ (k.2 _ _ (Option.some_get _).symm)

theorem settle_some {p : ℕ → Option CutAddr} (h : Walk.Settles p i) : ∃ f, (p f).isSome = true := by
  obtain ⟨N,h⟩ := h
  exact ⟨N,by rw [h N le_rfl]; rfl⟩

/-- The name of an ordinal from a test which names lie above it. -/
def ofCut (lt : CutAddr → Bool) (h : ∃ x, x < height εF ∧ Cut epsStep x lt) : CNam :=
  runNm (nameOfCut epsStep lt) (h.imp fun _ h => ⟨settle_some (nameOfCut_settles epsilon_jump h.2 h.1).choose_spec.1,
    fun _ _ e => nameOfCut_sound epsilon_jump h.2 e⟩)

theorem ord_ofCut {lt : CutAddr → Bool} (h : ∃ x, x < height εF ∧ Cut epsStep x lt) (l : x < height εF) (k : Cut epsStep x lt) :
    (ofCut lt h).ord = x :=
  ord_runNm _ ⟨settle_some (nameOfCut_settles epsilon_jump k l).choose_spec.1,fun _ _ e => nameOfCut_sound epsilon_jump k e⟩

/-- A test on canonical names as a test on names. -/
def onN (t : CNam → Bool) (i : CutAddr) : Bool := if h : isName i = true then t (mkNm i h) else false

theorem onN_cut {t : CNam → Bool} (h : ∀ c : CNam, t c = true ↔ x < c.ord) : Cut epsStep x (onN t) := fun i c d => by
  have k := isName_iff.mpr ⟨c,d⟩
  rw [onN,dif_pos k,h,ord_mk k d]

/-! ## Zero, one, sum and finite multiples -/

theorem baseK_in : OrdK base := by
  have h := Walk.Fits.tape_reach epsilon_jump (Fits.nil (ceilingRows epsStep 0))
  exact .path (n:=0) h
theorem stemK_in : OrdK stem := .path (stem_reach epsilon_jump)

/-- The canonical name of the rank of a tape of `OrdK`. -/
def ofTape (P : Pat) (p : OrdK P) : CNam := mkNm (nameOf P p) (nameOf_is p)
theorem ofTape_val (p : OrdK P) : (ofTape P p).1 = canM P p := rfl
theorem ord_ofTape (p : OrdK P) (r : HasRankRaw P x) : (ofTape P p).ord = x := ord_eq (canM_spec p r)

instance : Zero CNam := ⟨ofTape base baseK_in⟩
instance : One CNam := ⟨ofTape stem stemK_in⟩
theorem ord_zero : (0 : CNam).ord = 0 := ord_ofTape baseK_in (.zero (by decide))
theorem ord_one : (1 : CNam).ord = 1 := ord_ofTape stemK_in stem_rank

theorem add_ok (a b : CNam) : RunOk (fun f => addR epsStep f a.1 b.1) (a.ord+b.ord) :=
  ⟨settle_some (addR_settles epsilon_jump a.ord_spec b.ord_spec).choose_spec.1,fun _ _ h => addR_sound epsilon_jump a.ord_spec b.ord_spec h⟩

/-- **The sum of two names**, by `addR`. -/
instance : Add CNam := ⟨fun a b => runNm (fun f => addR epsStep f a.1 b.1) ⟨_,add_ok a b⟩⟩
theorem ord_add (a b : CNam) : (a+b).ord = a.ord+b.ord := ord_runNm _ (add_ok a b)

/-- **Sum with zero is an associative operation on names**; `n • a` is the sum of `n` copies. -/
instance : AddMonoid CNam where
  add_assoc a b c := ord_inj (by simp only [ord_add,add_assoc])
  zero_add a := ord_inj (by rw [ord_add,ord_zero,zero_add])
  add_zero a := ord_inj (by rw [ord_add,ord_zero,add_zero])
  nsmul := nsmulRec

/-- **`n • a` names x·n.** -/
theorem ord_nsmul (n : ℕ) (a : CNam) : (n • a).ord = a.ord*n := by
  induction n with
  | zero => rw [zero_nsmul,ord_zero,Nat.cast_zero,mul_zero]
  | succ n ih => rw [succ_nsmul,ord_add,ih,Nat.cast_succ,mul_add_one]

/-! ## Multiplication by ω on the right -/

theorem mulW_ok (a : CNam) : RunOk (fun f => timesOmegaR epsStep f a.1) (a.ord*ω) :=
  ⟨settle_some (timesOmegaR_settles epsilon_jump a.ord_spec).choose_spec.1,fun _ _ h => timesOmegaR_sound epsilon_jump a.ord_spec h⟩

/-- **x·ω on names**, by `timesOmegaR`. -/
def mulW (a : CNam) : CNam := runNm (fun f => timesOmegaR epsStep f a.1) ⟨_,mulW_ok a⟩
theorem ord_mulW (a : CNam) : a.mulW.ord = a.ord*ω := ord_runNm _ (mulW_ok a)

/-! ## Left subtraction -/

theorem sub_cut (h : b ≤ a) : a.ord-b.ord < height εF ∧ Cut epsStep (a.ord-b.ord) (onN fun c => decide (a < b+c)) :=
  ⟨(Ordinal.sub_le_self _ _).trans_lt a.ord_lt,onN_cut fun c => by rw [decide_eq_true_iff,lt_ord,ord_add,Ordinal.sub_lt_of_le h]⟩

/-- **Left subtraction**: the name found from the test `a < b + c`; zero if `a < b`. -/
instance : Sub CNam := ⟨fun a b => if h : b ≤ a then ofCut (onN fun c => decide (a < b+c)) ⟨_,sub_cut h⟩ else 0⟩

theorem ord_sub (a b : CNam) : (a-b).ord = a.ord-b.ord := by
  change (if h : b ≤ a then ofCut (onN fun c => decide (a < b+c)) ⟨_,sub_cut h⟩ else (0:CNam)).ord = _
  split
  · next h => exact ord_ofCut _ (sub_cut h).1 (sub_cut h).2
  · next h => rw [ord_zero,Ordinal.sub_eq_zero_iff_le.mpr (le_of_not_ge h)]

/-! ## Zero, successor, limit -/

inductive Kind3 | zero | succ | limit deriving DecidableEq, Repr

/-- The kind of an ordinal. -/
def Kind3.Is : Kind3 → O → Prop
  | .zero, x => x = 0
  | .succ, x => ∃ z, x = z+1
  | .limit, x => IsSuccLimit x

theorem Kind3.Is.unique {k l : Kind3} (h : k.Is x) (g : l.Is x) : k = l := by
  have a : ¬ IsSuccLimit (0:O) := fun h => h.ne_bot rfl
  have b : ∀ z : O, ¬ IsSuccLimit (z+1) := fun z h => h.isSuccPrelimit.succ_ne z rfl
  have c : ∀ z : O, z+1 ≠ 0 := fun z => (lt_of_le_of_lt zero_le (lt_add_one z)).ne'
  cases k <;> cases l <;> simp only [Kind3.Is] at h g <;> first | rfl | skip
  · obtain ⟨z,g⟩ := g; exact absurd (g.symm.trans h) (c z)
  · subst h; exact absurd g a
  · obtain ⟨z,h⟩ := h; exact absurd (h.symm.trans g) (c z)
  · obtain ⟨z,rfl⟩ := h; exact absurd g (b z)
  · subst g; exact absurd h a
  · obtain ⟨z,rfl⟩ := g; exact absurd h (b z)

/-- The kind of a digit list: its last block decides. -/
def kindD : Digits → Kind3
  | [] => .zero
  | [(X,_)] => if X = [] then .succ else .limit
  | _::d::ds => kindD (d::ds)

theorem block_limit {X : Pat} (h : Block X x) (n : X ≠ []) : IsSuccLimit x := by
  obtain ⟨e,rfl⟩ := (RankLinked.ofBlock h).power
  exact isSuccLimit_opow_left isSuccLimit_omega0 (positive_exponent h (List.length_pos_iff.mpr n)).ne'

theorem kindD_spec {B : Pat} {ds : Digits} (h : Fits B ds x) (p : NonemptyDigits ds) : (kindD ds).Is x := by
  induction h with
  | nil => rfl
  | @cons B X x y k t b _ r ih =>
    have kp : 0 < k := p (X,k) List.mem_cons_self
    cases t with
    | nil =>
      cases r
      rw [add_zero,kindD]
      split
      · next e =>
        subst e
        obtain rfl : x = 1 := hasRankRaw_unique b.rank (by simpa using stem_rank)
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
        exact ⟨m,by rw [one_mul,Nat.cast_succ]⟩
      · next e => exact isSuccLimit_mul_left (block_limit b e) (by exact_mod_cast kp)
    | cons d t =>
      have s := ih (pos_tail p)
      rw [kindD]
      revert s
      generalize e : kindD (d::t) = q
      intro s
      cases q with
      | zero =>
        exfalso
        have hy : y = 0 := s
        cases r with
        | @cons _ Y u v m _ b' _ r' =>
          have mp : 0 < m := p (Y,m) (List.mem_cons_of_mem _ List.mem_cons_self)
          have := (Ordinal.add_eq_zero_iff.mp hy).1
          exact (mul_pos b'.positive (show (0:O) < m by exact_mod_cast mp)).ne' this
      | succ => obtain ⟨z,rfl⟩ := s; exact ⟨x*k+z,by rw [add_assoc]⟩
      | limit => exact isSuccLimit_add _ s

theorem digits_ex (a : CNam) : ∃ f, (digitsOf epsStep (a.1.1+1) f a.1).isSome = true := by
  obtain ⟨N,r,h⟩ := digitsOf_halts epsilon_jump a.ord_spec (below_root epsilon_jump a.ord_spec (Nat.lt_succ_self _))
  exact ⟨N,by rw [h N le_rfl]; rfl⟩

/-- **Zero, successor or limit**, from the last digit. -/
def kindC (a : CNam) : Kind3 := kindD ((digitsOf epsStep (a.1.1+1) (Nat.find a.digits_ex) a.1).get (Nat.find_spec a.digits_ex)).1

theorem kindC_is (a : CNam) : a.kindC.Is a.ord := by
  have f := digitsOf_sound epsilon_jump a.ord_spec (below_root epsilon_jump a.ord_spec (Nat.lt_succ_self _))
    (Option.some_get (Nat.find_spec a.digits_ex)).symm
  exact kindD_spec f.fits f.pos

/-- **The test is exact.** -/
theorem kindC_spec (a : CNam) (k : Kind3) : a.kindC = k ↔ k.Is a.ord := ⟨fun h => h ▸ a.kindC_is,fun h => a.kindC_is.unique h⟩

theorem pred_cut (h : a.kindC = .succ) : ∃ z, a.ord = z+1 ∧ z < height εF ∧ Cut epsStep z (onN fun c => decide (a < c+1)) := by
  obtain ⟨z,e⟩ := (a.kindC_spec _).mp h
  refine ⟨z,e,(lt_add_one z).trans (e ▸ a.ord_lt),onN_cut fun c => ?_⟩
  rw [decide_eq_true_iff,lt_ord,ord_add,ord_one,e,← Order.succ_eq_add_one,← Order.succ_eq_add_one,Order.succ_lt_succ_iff]

/-- **The predecessor**; a name of zero or of a limit is unchanged. -/
def predC (a : CNam) : CNam := if h : a.kindC = .succ then ofCut (onN fun c => decide (a < c+1)) ((pred_cut h).imp fun _ h => h.2) else a

theorem ord_predC (h : a.ord = x+1) : a.predC.ord = x := by
  have k : a.kindC = .succ := (a.kindC_spec _).mpr ⟨x,h⟩
  obtain ⟨z,e,l,c⟩ := pred_cut k
  rw [predC,dif_pos k,ord_ofCut _ l c]
  exact Order.succ_injective (e.symm.trans h)

theorem predC_of (h : a.kindC ≠ .succ) : a.predC = a := dif_neg h

end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.ord_predC
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.ord_sub
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.ordIso
