import LogicUnity.CrossRepo.GeminiCrossRootFourRanked
import LogicUnity.CrossRepo.GeminiCrossRootNamesBridge
import LogicUnity.CrossRepo.RoadCrossRootMain
/-! Statements of the bridge in own words, derived from the module; tests for emptiness. -/
namespace CheckBridge
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open GeminiCrossRootNamesBridge
abbrev O := Ordinal.{0}
/-- H, the height of the chain. -/
noncomputable abbrev H : O := PointerCover.Stack.height (fun a : O => ε_ a)

/-- One program gets two tapes. If both are valid with ranks below H, it halts and says which rank is larger. -/
def TwoTapes : Prop := ∃ g : Pat × Pat →. Ordering, Partrec g ∧ ∀ P Q (x y : O), Valid P → Valid Q → HasRankRaw P x → HasRankRaw Q y → x < H → y < H →
  (x < y → .lt ∈ g (P,Q)) ∧ (x = y → .eq ∈ g (P,Q)) ∧ (y < x → .gt ∈ g (P,Q))
theorem main_twoTapes : Open.MainQuestion ↔ TwoTapes := by
  rw [mainQuestion_iff_comparesOn]
  constructor
  · rintro ⟨g,c,h⟩
    refine ⟨g,c,fun P Q x y p q r s l k => ?_⟩
    obtain ⟨o,m,e⟩ := h P Q x y trivial trivial p q r s l k
    cases o <;> simp only [Ordering.Compares] at e
    · exact ⟨fun _ => m,fun h => absurd h e.ne,fun h => absurd h e.not_gt⟩
    · subst e; exact ⟨fun h => absurd h (lt_irrefl _),fun _ => m,fun h => absurd h (lt_irrefl _)⟩
    · exact ⟨fun h => absurd h e.not_gt,fun h => absurd h.symm e.ne,fun _ => m⟩
  · rintro ⟨g,c,h⟩
    refine ⟨g,c,fun P Q x y _ _ p q r s l k => ?_⟩
    obtain ⟨a,b,d⟩ := h P Q x y p q r s l k
    rcases lt_trichotomy x y with e | e | e
    exacts [⟨_,a e,e⟩,⟨_,b e,e⟩,⟨_,d e,e⟩]

/-- Not empty: on `OrdK` both sides are known, also from our own comparison of names. -/
theorem ordK_case : ComparesOn OrdK := (names_iff_comparesOn fun _ ⟨_,r⟩ => Joint.JointInput.path r).mp Comp.names_ordK

/-- Without "partial recursive" the right side is trivial, as the left side is (`Open.names_trivial`). -/
theorem cmp_trivial : ∃ g : Pat × Pat →. Ordering, ComparesOnBy (fun _ => True) g := by
  classical
  refine ⟨fun p => if h : ∃ o x y, HasRankRaw p.1 x ∧ HasRankRaw p.2 y ∧ Ordering.Compares o x y then Part.some h.choose else Part.none,
    fun P Q x y _ _ _ _ r s _ _ => ?_⟩
  have h : ∃ o x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ Ordering.Compares o x y := ⟨cmp x y,x,y,r,s,(cmp_compares x y)⟩
  refine ⟨h.choose,by simp only [dif_pos h]; exact Part.mem_some _,?_⟩
  obtain ⟨a,b,r',s',c⟩ := h.choose_spec
  exact hasRankRaw_unique r' r ▸ hasRankRaw_unique s' s ▸ c

theorem uq {i} {x y : O} : denotesE epsStep i x → denotesE epsStep i y → x = y := fun ⟨_,e,r⟩ ⟨_,f,s⟩ =>
  hasRankRaw_unique r (Option.some.inj (e.symm.trans f) ▸ s)

/-- The two laws in `HasNameMulPow` are met by some functions; only "computable" is open. -/
theorem laws_met : ∃ mulN powN : CutAddr × CutAddr → CutAddr,
    (∀ i j (x y : O), denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (mulN (i,j)) (x*y)) ∧
    (∀ i j (x y : O), denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (powN (i,j)) (x^y)) := by
  classical
  have low : ∀ {i} {x : O}, denotesE epsStep i x → x < H := fun d => (Compose.named_iff epsilon_jump).mp ⟨_,d⟩
  have nam : ∀ {x : O}, x < H → ∃ i, denotesE epsStep i x := fun l => (Compose.named_iff epsilon_jump).mpr l
  have key : ∀ op : O → O → O, (∀ x y, x < H → y < H → op x y < H) → ∃ f : CutAddr × CutAddr → CutAddr,
      ∀ i j (x y : O), denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (f (i,j)) (op x y) := fun op c => by
    refine ⟨fun p => if h : ∃ k x y, denotesE epsStep p.1 x ∧ denotesE epsStep p.2 y ∧ denotesE epsStep k (op x y) then h.choose else (0,[]),fun i j x y d e => ?_⟩
    have h : ∃ k x y, denotesE epsStep i x ∧ denotesE epsStep j y ∧ denotesE epsStep k (op x y) :=
      let ⟨k,a⟩ := nam (c x y (low d) (low e)); ⟨k,x,y,d,e,a⟩
    simp only [dif_pos h]
    obtain ⟨a,b,d',e',r⟩ := h.choose_spec
    exact uq d' d ▸ uq e' e ▸ r
  obtain ⟨f,a⟩ := key (·*·) fun _ _ => height_mul
  obtain ⟨g,b⟩ := key (·^·) fun _ _ => height_opow
  exact ⟨f,g,a,b⟩

/-- The step with product and power goes through; one direction only. -/
theorem namesC_if : HasNameMulPow → Open.NamesC := namesC_of_mul_pow

/-- The three implications from `CompareC`, `CompareA` say nothing if these are false. -/
theorem from_compare : (Open.CompareC → Open.NamesC) ∧ (Open.CompareA → Open.NamesA) := ⟨compareC_implies_namesC,compareA_implies_namesA⟩
#print axioms main_twoTapes
#print axioms ordK_case
#print axioms cmp_trivial
#print axioms laws_met
#print axioms namesC_if
#print axioms namesA_iff_comparesOn
#print axioms namesC_iff_comparesOn
#print axioms GeminiCrossRootFourRanked.short_prefix_rank_le_one
#print axioms GeminiCrossRootFourRanked.fourRanked
#print axioms GeminiCrossRootFourRanked.out4_rank_zero
end CheckBridge
