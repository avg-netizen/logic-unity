import PlainArith
import LogicUnity.CrossRepo.RoadCrossRootPlainMoreProof
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootOpsNormLt

/-! # Names: decision, comparison, canonical names, arithmetic

`total_search`: a search that always ends on a decidable set is a computable function. `namesDecided`, `namesCompared`, `namesCanonical`, `arithKnown`, `heightClosed`. -/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 200000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith

open PlainMain PlainMore
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open PointerCover.Stack
open BOPath.Above.Product (epsStep epsilon_jump)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {x y z : O} {i j k : CutAddr} {u v : CNam}

/-- A search that ends on every input in a decidable set, as a computable function. -/
theorem total_search {α σ : Type} [Primcodable α] [Primcodable σ] {p : α → ℕ → Option σ} (h : Computable fun q : α × ℕ => p q.1 q.2) {b : α → Bool} (hb : Computable b)
    {d : α → σ} (hd : Computable d) (yes : ∀ a, b a = true → ∃ n, (p a n).isSome = true) : ∃ f : α → σ, Computable f ∧ ∀ a, b a = true → ∃ n, p a n = some (f a) := by
  have ex : ∀ a, ∃ o : Option σ, (b a = true → ∃ n, p a n = o ∧ o.isSome = true ∧ ∀ m < n, (p a m).isSome = false) ∧ (b a = false → o = none) := fun a => by
    cases e : b a with
    | false => exact ⟨none,fun h => (Bool.false_ne_true h).elim,fun _ => rfl⟩
    | true => exact ⟨p a (Nat.find (yes a e)),fun _ => ⟨_,rfl,Nat.find_spec (yes a e),fun m l => Bool.eq_false_iff.mpr (Nat.find_min (yes a e) l)⟩,fun h => (Bool.false_ne_true h.symm).elim⟩
  choose g hg using ex
  have cg : Computable g := search_comp h hb (fun a e => (hg a).1 e) fun a e => (hg a).2 e
  refine ⟨fun a => (g a).getD (d a),Computable.option_getD cg hd,fun a e => ?_⟩
  obtain ⟨n,q,s,_⟩ := (hg a).1 e
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp s
  refine ⟨n,?_⟩
  change p a n = some ((g a).getD (d a))
  rw [q,ht]; rfl

theorem isN (d : denotesE epsStep i x) : isName i = true := isName_iff.mpr ⟨x,d⟩
theorem name_low (i : Name) (h : IsName i x) : x < H := (namesAll x).mp ⟨i,h⟩
theorem name_ord (l : x < H) : ∃ u : CNam, u.ord = x := name_of l
theorem ord_low (u : CNam) : u.ord < H := by rw [H_eq]; exact u.ord_lt

/-! ## Decision, comparison, canonical names -/

theorem namesDecided : NamesDecided := by
  refine ⟨fun i => isName (toAddr i),?_,fun i => ?_⟩
  · have h : Computable fun i : CutAddr => isName i := by comp
    exact h.comp toAddr_computable
  · rw [isName_iff]; exact exists_congr fun x => (PlainMain.isName_iff i).symm

theorem namesCompared : NamesCompared := by
  let c : Ordering → ℕ := fun o => match o with | .lt => 0 | .eq => 1 | .gt => 2
  have h : Computable fun q : CutAddr × CutAddr => if ltE epsStep q.1 q.2 = true then 0 else if ltE epsStep q.2 q.1 = true then 2 else 1 := by comp
  refine ⟨fun q => if ltE epsStep (toAddr q.1) (toAddr q.2) = true then 0 else if ltE epsStep (toAddr q.2) (toAddr q.1) = true then 2 else 1,
    h.comp ((toAddr_computable.comp .fst).pair (toAddr_computable.comp .snd)),fun i j x y hi hj => ?_⟩
  have a := comparisonE epsilon_jump ((PlainMain.isName_iff i).mp hi) ((PlainMain.isName_iff j).mp hj)
  have b := comparisonE epsilon_jump ((PlainMain.isName_iff j).mp hj) ((PlainMain.isName_iff i).mp hi)
  simp only [a,b]
  rcases lt_trichotomy x y with l|l|l
  · exact .inl ⟨if_pos l,l⟩
  · subst l; exact .inr (.inl ⟨by simp,rfl⟩)
  · exact .inr (.inr ⟨by rw [if_neg l.not_gt,if_pos l],l⟩)

theorem namesCanonical : NamesCanonical := by
  have h : Computable fun i : CutAddr => (canO i).getD i := by comp
  refine ⟨fun i => ofAddr ((canO (toAddr i)).getD (toAddr i)),ofAddr_computable.comp (h.comp toAddr_computable),fun i x d => ?_,fun i j x d e => ?_⟩
  · have d := (PlainMain.isName_iff i).mp d
    rw [isName_of,canO,dif_pos (isN d)]; exact canN_spec _ d
  · have d := (PlainMain.isName_iff i).mp d
    have e := (PlainMain.isName_iff j).mp e
    simp only [canO,dif_pos (isN d),dif_pos (isN e),Option.getD_some,canN_eq (isN d) (isN e) d e]

/-! ## Arithmetic -/

/-- Programs on the names of the library. -/
theorem of_addr {op : O → O → O} (h : ∃ f : CutAddr × CutAddr → CutAddr, Computable f ∧ ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (f (i,j)) (op x y)) :
    Computes op := by
  obtain ⟨f,c,h⟩ := h
  exact ⟨fun q => ofAddr (f (toAddr q.1,toAddr q.2)),ofAddr_computable.comp (c.comp ((toAddr_computable.comp .fst).pair (toAddr_computable.comp .snd))),
    fun i j x y a b => (isName_of _).mpr (h _ _ _ _ ((PlainMain.isName_iff i).mp a) ((PlainMain.isName_iff j).mp b))⟩
theorem of_addr1 {α : Type} [Primcodable α] {R : α → O → O → Prop} (h : ∃ f : CutAddr × α → CutAddr, Computable f ∧ ∀ i a x, denotesE epsStep i x → ∃ y, R a x y ∧ denotesE epsStep (f (i,a)) y) :
    ∃ f : Name × α → Name, Computable f ∧ ∀ i a x, IsName i x → ∃ y, R a x y ∧ IsName (f (i,a)) y := by
  obtain ⟨f,c,h⟩ := h
  refine ⟨fun q => ofAddr (f (toAddr q.1,q.2)),ofAddr_computable.comp (c.comp ((toAddr_computable.comp .fst).pair .snd)),fun i a x d => ?_⟩
  obtain ⟨y,r,e⟩ := h _ a x ((PlainMain.isName_iff i).mp d)
  exact ⟨y,r,(isName_of _).mpr e⟩
theorem of_one {op : O → O} {D : O → Prop} (h : ∃ f : CutAddr → CutAddr, Computable f ∧ ∀ i x, denotesE epsStep i x → D x → denotesE epsStep (f i) (op x)) :
    ∃ f : Name → Name, Computable f ∧ ∀ i x, IsName i x → D x → IsName (f i) (op x) := by
  obtain ⟨f,c,h⟩ := h
  exact ⟨fun i => ofAddr (f (toAddr i)),ofAddr_computable.comp (c.comp toAddr_computable),fun i x a d => (isName_of _).mpr (h _ _ ((PlainMain.isName_iff i).mp a) d)⟩

/-- The sum, as a computable function on the names of the library. -/
theorem sum_program : ∃ f : CutAddr × CutAddr → CutAddr, Computable f ∧ ∀ i j x y, denotesE epsStep i x → denotesE epsStep j y → denotesE epsStep (f (i,j)) (x+y) := by
  have h : Computable fun q : (CutAddr × CutAddr) × ℕ => addR epsStep q.2 q.1.1 q.1.2 := by comp
  have b : Computable fun q : CutAddr × CutAddr => isName q.1 && isName q.2 := by comp
  have t : ∀ {q : CutAddr × CutAddr}, (isName q.1 && isName q.2) = true → ∃ x y, denotesE epsStep q.1 x ∧ denotesE epsStep q.2 y := fun e => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨x,d⟩ := isName_iff.mp a
    obtain ⟨y,e⟩ := isName_iff.mp b
    exact ⟨x,y,d,e⟩
  obtain ⟨f,c,s⟩ := total_search (p:=fun (q : CutAddr × CutAddr) n => addR epsStep n q.1 q.2) h b Computable.fst fun q e => by
    obtain ⟨x,y,d,e⟩ := t e
    exact settle_some (addR_settles epsilon_jump d e).choose_spec.1
  refine ⟨f,c,fun i j x y d e => ?_⟩
  obtain ⟨n,h⟩ := s (i,j) (by simp [isN d,isN e])
  exact addR_sound epsilon_jump d e h

theorem omega_program : ∃ f : CutAddr → CutAddr, Computable f ∧ ∀ i x, denotesE epsStep i x → True → denotesE epsStep (f i) (x*ω) := by
  have h : Computable fun q : CutAddr × ℕ => timesOmegaR epsStep q.2 q.1 := by comp
  have b : Computable fun q : CutAddr => isName q := by comp
  obtain ⟨f,c,s⟩ := total_search (p:=fun (q : CutAddr) n => timesOmegaR epsStep n q) h b Computable.id fun q e => by
    obtain ⟨x,d⟩ := isName_iff.mp e
    exact settle_some (timesOmegaR_settles epsilon_jump d).choose_spec.1
  refine ⟨f,c,fun i x d _ => ?_⟩
  obtain ⟨n,h⟩ := s i (isN d)
  exact timesOmegaR_sound epsilon_jump d h

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith
