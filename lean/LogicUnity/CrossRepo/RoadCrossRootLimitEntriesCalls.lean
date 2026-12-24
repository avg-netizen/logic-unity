import LogicUnity.CrossRepo.RoadCrossRootLimitEntries
import LogicUnity.CrossRepo.RoadCrossRootOutsideFour
/-!
# CROSS-ROOT: which calls stay in the class `OrdE`

`OrdJ` is the class with one ε-jump (`RoadCrossRootLimitEntries`), `OrdE` the class with closing rows after words (`RoadCrossRootOutsideFour`).

* **`OrdJ.toE`**, **`jump_smaller`**: `OrdJ` is contained in `OrdE`.
* **`last_calls`**: a block of `OrdE` that ends with a self-power, with a closing row, or with a second closing row: all calls of the tape over it are in `OrdE`.
  `back_call`: the same for a block that goes back over rule 5; this is by definition.
* **`insT_spec`**: a tape over a single wide block, 24 rows, that is in `OrdW`, and its call 0. The call is valid and has a rank below the height.

Not here: calls of tapes that end with a product or a power, and calls of the leaves. Whether the call of `insT` is in `OrdE` is not decided here.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Joint (JointInput)
local notation "εF" => (fun a : O => ε_ a)
namespace Entry
open OutsideFour (In Obj Law cap lap cap_at jump_in)
open OutsideFour.Obj
variable {U V W P Q : Pat} {T : ℕ → Pat} {x : O} {m n : ℕ}

/-! ## The smaller class -/

theorem empty_in : OutsideFour.BlkE [] := .leaf (.leaf (.inl (leafCB_iff.mp (by decide +kernel))))
theorem mul_in (u : OutsideFour.BlkE U) (v : OutsideFour.BlkE V) : OutsideFour.BlkE (product U V) := by
  rcases Nat.eq_zero_or_pos U.length with a|a
  · obtain rfl := List.length_eq_zero_iff.mp a
    have e : product [] V = V := by
      simp only [product,liftAt,List.nil_append,List.length_nil]
      exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
    rw [e]; exact v
  · rcases Nat.eq_zero_or_pos V.length with b|b
    · obtain rfl := List.length_eq_zero_iff.mp b
      rw [show product U [] = U by simp [product,liftAt]]; exact u
    · have q := In.app u (.mul v b) a
      rwa [show U ++ relabel 0 (slot U-4) V = product U V by rw [← layer_mul,layer,slot_eq]; congr 2; omega] at q
theorem pow_in (u : OutsideFour.BlkE U) (v : OutsideFour.BlkE V) (l : U ≠ []) : OutsideFour.BlkE (layer 1 U V) := by
  have a := List.length_pos_iff.mpr l
  rcases Nat.eq_zero_or_pos V.length with b|b
  · obtain rfl := List.length_eq_zero_iff.mp b
    rw [show layer 1 U [] = U by simp [layer,relabel]]; exact u
  · have q := In.app u (.pow v b) a
    rwa [show U ++ relabel 1 (slot U-4) V = layer 1 U V by rw [layer,slot_eq]; congr 2; omega] at q

theorem BlkJ.toE (h : BlkJ U) : OutsideFour.BlkE U := by
  induction h with
  | leaf h => exact .leaf (.leaf h)
  | mul _ _ u v => exact mul_in u v
  | pow _ _ l u v => exact pow_in u v l
  | self _ l u => exact .app u .self (List.length_pos_iff.mpr l)
  | jump _ l u => exact jump_in u (List.length_pos_iff.mpr l)
  | five p s _ w => exact .back ⟨p.linked,p.valid,p.stable,s.1,s.2⟩ w
/-- **The class with one ε-jump lies in the class with closing rows after words.** -/
theorem OrdJ.toE (h : OrdJ P) : OutsideFour.OrdE P := h.mono fun _ h => h.imp id fun ⟨U,e,h⟩ => ⟨U,e,h.toE⟩

/-! ## Calls -/

theorem word_law (t : In Wide.BlkA (wo T)) : ∃ F m k, Law T F m k := by
  obtain ⟨F,m,k,s,_⟩ := t.good fun _ h => Wide.BlkA.block h
  exact ⟨F,m,k,s⟩
theorem repeat_in (u : OutsideFour.BlkE U) (t : In Wide.BlkA (wo T)) (l : 0 < U.length) : ∀ n, OutsideFour.BlkE (Product.sequence U (T (slot U)) n)
  | 0 => by rw [sequence_zero]; exact u
  | n+1 => by
    obtain ⟨F,m,k,s⟩ := word_law t
    rw [s.repeat_step l]
    refine .app (repeat_in u t l n) t ?_
    simp [Product.sequence]; omega
theorem caps_in (t : In Wide.BlkA (wo T)) : ∀ n, In Wide.BlkA (wo (cap^[n] T))
  | 0 => t
  | n+1 => by rw [Function.iterate_succ_apply']; exact .cap (caps_in t n)

theorem self_call (u : OutsideFour.BlkE U) (l : 0 < U.length) :
    Raw.case (stem++(U++[BOGainMultiplication.stub (slot U)])) = .M ∧ M (stem++(U++[BOGainMultiplication.stub (slot U)])) = some (stem++layer 1 U U) := by
  obtain ⟨x,h,_⟩ := u.low
  have g : 4 < slot U := by rw [slot_eq]; omega
  have k := h.opow h l
  have cp := diagonal_copy h.root.valid l
  have tag : Raw.case (stem++U++[BOGainMultiplication.stub (slot U)]) = .M := by
    have len : (stem++U++[BOGainMultiplication.stub (slot U)]).length ≠ 2 := by simp; omega
    rw [Raw.case,if_neg len,cp,if_neg (by simp)]
    exact kind_concat (q:=stem++U) (s:=[3,4,slot U,slot U+1]) (l:=1) (by simp; omega)
  rw [← List.append_assoc]
  exact ⟨tag,M_of_triv cp (fun r m z => by simpa using k.root.stable [] r m z)⟩

/-- **Calls stay inside** if the block ends with a self-power, a closing row after a word, or a second closing row.
`rawStep P m` is call m; there is only call 0 under rule 5. -/
theorem last_calls (u : OutsideFour.BlkE U) (t : In Wide.BlkA (wo T)) (l : 0 < U.length) :
    (∀ m Q, rawStep (stem++(U++[BOGainMultiplication.stub (slot U)])) m = some Q → OutsideFour.OrdE Q) ∧
    (∀ m Q, rawStep (stem++(U++cap T (slot U))) m = some Q → OutsideFour.OrdE Q) ∧
    ∀ m Q, rawStep (stem++(U++lap T (slot U))) m = some Q → OutsideFour.OrdE Q := by
  obtain ⟨F,m',k,s⟩ := word_law t
  obtain ⟨x,b,_⟩ := u.low
  have ne : T (slot U) ≠ [] := List.length_pos_iff.mp (s.pos _ (by rw [slot_eq]; omega))
  refine ⟨fun m Q e => ?_,fun m Q e => ?_,fun m Q e => ?_⟩
  · obtain ⟨c,d⟩ := self_call u l
    simp only [rawStep,c,d] at e
    split at e
    · obtain rfl := Option.some.inj e
      exact OutsideFour.BlkE.ordE (pow_in u u (List.length_pos_iff.mp l))
    · cases e
  · rw [cap_at,(closed_calls (s.act b l).root.valid ne m).2] at e
    obtain rfl := Option.some.inj e
    exact OutsideFour.BlkE.ordE (repeat_in u t l _)
  · have q : U++lap T (slot U) = closeAt (U++T (slot U)) [nodeRow (slot U) (slot U+(T (slot U)).length)] := by
      simp only [lap,closeAt,List.append_assoc,slot_eq,List.length_append,List.length_singleton]
      congr 5 <;> omega
    have v : Valid (stem++((U++T (slot U))++[nodeRow (slot U) (slot U+(T (slot U)).length)])) := by
      have := (s.cap.act b l).root.valid
      rwa [OutsideFour.cap,← List.append_assoc U] at this
    rw [q,(closed_calls v (by simp) m).2,OutsideFour.lap_seq l (List.length_pos_iff.mpr ne)] at e
    obtain rfl := Option.some.inj e
    exact OutsideFour.BlkE.ordE (.app u (caps_in t _) l)

/-- Under rule 5 the class goes back by definition; so the call is inside. -/
theorem back_call (s : OutsideFour.Back U W) (w : OutsideFour.BlkE W) (e : rawStep (stem++U) m = some Q) : OutsideFour.OrdE Q := by
  have c := s.isM
  have d := s.step
  simp only [rawStep,c,d] at e
  split at e
  · obtain rfl := Option.some.inj e; exact w.ordE
  · cases e

/-! ## A call of a wide block with a longer step -/

/-- The block of rank C with one step `ins 0` over two such blocks and its closing row (`.row seedB (.st (.ins 0 seedB seedB))` of the writer). -/
def insU : Pat := [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),([0,1,2,13,15,16],3),([13,15,16,17],1),([13,15,16,17,18],2),([16,17,18,19],1),([0,1,2,17,19,20],3),([0,1,2,11,20,21],3),([11,20,21,22],1),([11,20,21,22,23],2),([21,22,23,24],1),([0,1,2,22,24,25],3)]
/-- Its call 0, without the stem: only the last row is replaced. -/
def insV : Pat := [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3),([3,4,9,11,12],2),([0,1,2,9,12,13],3),([3,4,9,11,13,14],3),([0,1,2,9,14,15],3),([0,1,2,13,15,16],3),([13,15,16,17],1),([13,15,16,17,18],2),([16,17,18,19],1),([0,1,2,17,19,20],3),([0,1,2,11,20,21],3),([11,20,21,22],1),([11,20,21,22,23],2),([21,22,23,24],1),([11,20,21,24,25],2),([21,24,25,26],1)]
theorem insU_wide : Wide.WideT insU := Count.wide_run (by decide +kernel)
theorem insT_spec : (stem++insU).length = 24 ∧ Wide.OrdW (stem++insU) ∧ Raw.case (stem++insU) = .limit ∧ rawStep (stem++insU) 0 = some (stem++insV) ∧
    Valid (stem++insV) ∧ ∃ x, HasRankRaw (stem++insV) x ∧ x < height εF := by
  obtain ⟨x,b,l⟩ := Wide.BlkA.block (.leaf (.inr insU_wide))
  have c : rawStep (stem++insU) 0 = some (stem++insV) := by decide +kernel
  have r : Reaches (stem++insU) (stem++insV) := .call ⟨0,c⟩
  have q := b.root.reached r
  obtain ⟨y,le,hy⟩ := rank_below_reaches b.rank r
  refine ⟨rfl,Count.inW_yes (k:=2) (by decide +kernel),by decide +kernel,c,q.valid,y,hy,le.trans_lt l⟩
end Entry
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.OrdJ.toE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.last_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Entry.insT_spec
