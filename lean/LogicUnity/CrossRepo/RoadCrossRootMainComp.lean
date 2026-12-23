import LogicUnity.CrossRepo.RoadCrossRootMainCompSearch
/-!
# The programs of the lane are computable

Here the known cases of the main question (`RoadCrossRootMainOpen`) become cases of `Names`: the translator `nameCl tabS` is `Computable` in the sense of mathlib, so one partial recursive function names the ranks on the class `NamedC tabS`, and in particular on `OrdK`. Nothing new is named: the class and the program are those of `RoadCrossRootOpsNames`. `MainQuestion`, `NamesC` and `NamesA` stay open.

The statements for tapes, numbers and names (`Pat`, `ℕ`, `CutAddr`) use the standard encodings. The internal types of the programs (normal terms, trees and words, tables) have encodings that are made in the `MainComp*` files; for them `Computable` means that the constructors, the case distinctions and the program itself are computable for the same encoding. The final theorems do not mention these types, except `rank_term`, whose answers are terms `Ot`.

Order of the files: `Core` (computability relative to an oracle, recursion theorems), `Tac` (the tactics), `Lib`, `Raw` (rows, copies), `Type`, `Rec`, `Tree` (encodings), `More`, `Hand` (rules and equal forms), then the generated files `Tab`, `Syn`, `Read`, `Name`, `Search`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open RawMacroLeaves (Ranked)
open BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Walk Calc.Gen Open
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {P Q U V : Pat} {x y : O} {t d k n : ℕ}

/-! ## 1. The rules of the notation -/

theorem syntax_computable : Computable OmegaLinedSeeds.patternSyntax := c_patternSyntax
theorem pred_of {α : Type} [Primcodable α] {p : α → Prop} {f : α → Bool} (h : Computable f) (e : ∀ a, f a = true ↔ p a) : ComputablePred p :=
  ⟨fun a => decidable_of_iff _ (e a),h.of_eq fun a => by rw [Bool.eq_iff_iff,@decide_eq_true_eq _ (_)]; exact e a⟩
/-- **Validity is decidable by a computable test.** -/
theorem valid_computable : ComputablePred Valid := pred_of c_patternSyntax fun _ => valid_iff_syntax.symm
theorem case_computable : Computable Raw.case := by comp
/-- Copying, completion of one row, and rule 5 (copy, then complete all rows of odd length above 3). -/
theorem copied_computable : Computable Raw.copied := by comp
theorem completion_computable : Computable₂ Raw.fullcomp := by comp
theorem M_computable : Computable Raw.M := by comp
theorem step_computable : Computable₂ rawStep := c_rawStep
theorem copies_computable : Computable fun p : ℕ × Pat × ℕ => RawTransientClosure.copies p.1 p.2.1 p.2.2 := c_copies

/-! ## 2. The runs -/

theorem iterate_comp {α : Type} [Primcodable α] {f : α → α} (h : Computable f) : Computable fun p : α × ℕ => f^[p.2] p.1 :=
  (Computable.nat_rec (f:=fun p : α × ℕ => p.2) (g:=fun p => p.1) (h:=fun _ q => f q.2) .snd .fst (h.comp (Computable.snd.comp .snd)).to₂).of_eq fun p => by
    induction p.2 with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',← ih]
/-- The run from a tape and a counter, as a partial function: the counter at the end. -/
def runP (t d : ℕ) : Pat × ℕ →. ℕ := fun s =>
  (Nat.rfind fun j => Part.some (decide (Raw.case ((rstep t d)^[j] s).1 = .zero))).map fun j => ((rstep t d)^[j] s).2
/-- **The runs are partial recursive.** -/
theorem runP_partrec (t d : ℕ) : Partrec (runP t d) := by
  have k : Computable fun s : Pat × ℕ => rstep t d s := by comp
  have h := iterate_comp k
  have a : Computable fun p : (Pat × ℕ) × ℕ => decide (Raw.case ((rstep t d)^[p.2] p.1).1 = .zero) := by
    have k : Computable fun s : Pat × ℕ => decide (Raw.case s.1 = .zero) := by comp
    exact k.comp h
  have b : Computable fun p : (Pat × ℕ) × ℕ => ((rstep t d)^[p.2] p.1).2 := Computable.snd.comp h
  exact (Partrec.rfind (p:=fun s j => Part.some (decide (Raw.case ((rstep t d)^[j] s).1 = .zero))) a.partrec).map b.to₂
/-- On a tape with a rank it halts with the value `runK`. -/
theorem runP_eq (r : Ranked P) : runK t d P r k ∈ runP t d (P,k) := by
  refine Part.mem_map _ (Nat.mem_rfind.mpr ⟨?_,fun {m} h => ?_⟩)
  · exact Part.mem_some_iff.mpr (decide_eq_true (Nat.find_spec (halts_ranked r t d k))).symm
  · exact Part.mem_some_iff.mpr (decide_eq_false (Nat.find_min (halts_ranked r t d k) h)).symm

/-! ## 3. The recursive class -/

theorem tab_computable : Computable tabS := c_Calc_Gen_tabS
/-- **The recursive class has a computable test.** -/
theorem treeBase_computable : ComputablePred TreeBase :=
  pred_of (f:=fun U => (descT U).isSome) (by comp) descT_class
/-- The comparison of two tapes of the class; `cmpT_spec` says that it gives the order of the ranks. -/
theorem compare_computable : Computable₂ cmpT := c_Calc_Gen_cmpT

/-! ## 4. The searches -/

theorem ask_computable {lf : Pat → Bool} (h : Computable lf) : Computable₂ (askB lf) := by
  have h : Computable fun p : ℕ × Pat => askB (fun P => lf P) p.1 p.2 := by
    have k : Computable fun p : (ℕ × Pat) × Pat => lf p.2 := h.comp .snd
    exact RC.plain (r_Calc_Gen_askB (RC.of_computable k) (RC.of_computable .fst) (RC.of_computable .snd))
  exact h
/-- One partial recursive test answers on every valid tape with a rank, and its answer is right. -/
theorem class_test {K : Pat → Prop} {lf : Pat → Bool} (h : Computable lf) (e : ∀ P, Cls lf P ↔ K P) :
    ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ K P := by
  refine ⟨run (askB lf),run_partrec (ask_computable h),fun P v r => Nat.rfindOpt_dom.mpr ?_,fun P b m => ?_⟩
  · obtain ⟨k,h⟩ := askB_halts (lf:=lf) v r
    obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨k,b,h⟩
  · obtain ⟨k,h⟩ := Nat.rfindOpt_spec m
    rw [← e]
    cases b with
    | true => exact ⟨fun _ => askB_in k h,fun _ => rfl⟩
    | false => exact ⟨fun h => (by cases h),fun c => absurd h (askB_cls c k)⟩
theorem ordK_test : ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ OrdK P :=
  class_test c_Calc_Gen_leafK fun _ => cls_iff
theorem ordC_test : ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ OrdC P :=
  class_test c_Calc_Gen_leafC fun _ => clsC_iff
/-- The search for a term of the rank is a computable function of budget and tape. -/
theorem rank_term : Computable₂ askF := c_Calc_Gen_askF

/-- **If the search ends on all valid tapes, a computable function of the number of rows bounds its depth.** The function searches; it is not in closed form. -/
theorem depth_ends (h : ∀ P, Valid P → ∃ k, (askF k P).isSome = true) : DepthByRows := by
  have ends : ∀ n, ∃ k, ((Count.tapes (n-2)).all fun P => (askF k P).isSome) = true := fun n => by
    have go : ∀ l : List Pat, (∀ P ∈ l, Valid P) → ∃ N, ∀ k, N ≤ k → ∀ P ∈ l, (askF k P).isSome = true := fun l => by
      induction l with
      | nil => exact fun _ => ⟨0,fun _ _ _ m => absurd m List.not_mem_nil⟩
      | cons P l ih =>
        intro v
        obtain ⟨a,ha⟩ := Ends.up (h P (v P List.mem_cons_self))
        obtain ⟨b,hb⟩ := ih fun Q m => v Q (List.mem_cons_of_mem _ m)
        refine ⟨max a b,fun k l Q m => ?_⟩
        rcases List.mem_cons.mp m with rfl|m
        · exact ha k (by omega)
        · exact hb k (by omega) Q m
    obtain ⟨N,hN⟩ := go _ fun P m => ((Count.tapes_iff _ P).mp m).1
    exact ⟨N,List.all_eq_true.mpr (hN N le_rfl)⟩
  have c : Computable fun x : ℕ × ℕ => if ((Count.tapes (x.1-2)).all fun P => (askF x.2 P).isSome) = true then some x.2 else none := by comp
  have g : Computable fun n => some (Nat.find (ends n)) := by
    refine search_comp (p:=fun n k => if ((Count.tapes (n-2)).all fun P => (askF k P).isSome) = true then some k else none) c (Computable.const true) (fun n _ => ⟨Nat.find (ends n),?_,rfl,fun m l => ?_⟩) fun _ e => Bool.noConfusion e
    · exact if_pos (Nat.find_spec (ends n))
    · rw [if_neg (Nat.find_min (ends n) l)]; rfl
  refine ⟨fun n => Nat.find (ends n),Computable.option_some_iff.mp g,fun P v _ k l => ?_⟩
  have len : 2 ≤ P.length := v.starts.length_le
  have a := List.all_eq_true.mp (Nat.find_spec (ends P.length)) P ((Count.tapes_iff _ P).mpr ⟨v,by omega⟩)
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp a
  rw [askF_mono l P r e]; rfl
/-- **If every valid tape has a rank, both open points on the depth have the answer yes.** -/
theorem depth_ranked (h : AllRanked) : DepthByRows ∧ DepthByTape :=
  have d := depth_ends fun P v => askF_halts v (h P trivial v)
  ⟨d,d.tape⟩

/-! ## 5. The names -/

/-- **The translator is computable.** -/
theorem nameCl_computable : Computable₂ (nameCl tabS) := by
  have h : Computable fun p : ℕ × Pat => nameCl (fun n => tabS n) p.1 p.2 := by comp
  exact h
/-- **The known case of the main question**: one partial recursive function takes a tape alone, halts on every valid tape of `NamedC tabS` with a rank, and returns a name of the rank. -/
theorem names_named : Names (NamedC tabS) := ⟨_,run_partrec nameCl_computable,named_known⟩
theorem names_ordK : Names OrdK := names_named.mono fun _ h => h.named
/-- The same function never returns a wrong name, on any tape. -/
theorem names_right : ∃ f : Pat →. CutAddr, Partrec f ∧ NamesBy (NamedC tabS) f ∧ ∀ P, ∀ i ∈ f P, Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  ⟨_,run_partrec nameCl_computable,named_known,fun _ _ m => let ⟨_,h⟩ := Nat.rfindOpt_spec m; nameCl_sound tabS_ok h⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Comp
