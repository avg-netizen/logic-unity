import LogicUnity.CrossRepo.UnitForestPrimitiveRawEmitter
import LogicUnity.CrossRepo.RnEncoderRawBLP
import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnPhiTwoZero
namespace LogicUnity.CrossRepo.RnNodeUnitExactRankEmitter
open Ordinal Order OriginalProblems.Patterns
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open Proofs.N61
open EffectiveSelfIndexedEpsilon (Code eval segmentTop eval_below_top represent_below_top)
open UnitForestReifier (decodeCompact decodeCompact_val appendCompactValue appendCompactIndex startEps t_appendCompactIndex t_startEps)
open UnitForestLiteralRawLift (item forest PlacedU compact_placed)
open DeepItems (Term Roots Items Forest Cursor)
open LogicUnity.Lanes.AstraA3 (Zone emptyRegs)
open RawBLPWellFormed

theorem hier_shift_J (a b : Ordinal.{0}) : Hier (J a) b = J (a+b) := by
  induction b using Ordinal.limitRecOn with
  | zero => rw [Hier_zero,add_zero]
  | add_one b ih =>
    funext x
    rw [Hier_add_one,ih,←add_assoc,J_add_one]
  | limit b lim ih =>
    funext x
    rw [Hier_limit _ lim,J_limit (isSuccLimit_add a lim)]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro k
      rw [ih k.1 k.2]
      have h : a+k.1<a+b := (isNormal_add_right a).strictMono k.2
      exact Ordinal.le_iSup (fun m : Set.Iio (a+b) => J m.1 x) ⟨a+k.1,h⟩
    · apply Ordinal.iSup_le
      intro k
      obtain ⟨m,hm,hm'⟩ := ((isNormal_add_right a).lt_iff_exists_lt lim).1 k.2
      have h := Ordinal.le_iSup (fun m : Set.Iio b=>Hier (J a) m.1 x) ⟨m,hm⟩
      rw [ih m hm] at h
      exact (J_mono x hm'.le).trans h

mutual
theorem item_value (u : U) (h : PlacedU true u) : (item u).eval.val=u.t := by
  cases h with
  | nil => rfl
  | @child _ i k hi hk =>
    change (item i).eval.val+ω^(item k).eval.val = _
    rw [item_value i hi,item_value k hk]
    rfl
  | @unit i l hi hl =>
    change (forest l).eval.op (item i).eval.val = _
    rw [(forest_value l hl).2,item_value i hi]
    rfl

theorem forest_value (u : U) (h : PlacedU false u) :
    (forest u).eval.val=u.t ∧ (forest u).eval.op=J u.t := by
  cases h with
  | nil =>
    refine ⟨rfl,?_⟩
    change LogicUnity.Lanes.AstraA.action 0 = J 0
    rw [J_eq_Hier,Hier_zero]
    rfl
  | @child _ i k hi hk =>
    have ⟨v,op⟩ := forest_value i hi
    have w := item_value k hk
    constructor
    · change (forest i).eval.val+ω^(item k).eval.val=_
      rw [v,w]; rfl
    · change Hier (forest i).eval.op (ω^(item k).eval.val) = _
      rw [op,w,hier_shift_J]
      rfl
end

theorem code_item_value (a : Code) : (item (decodeCompact a)).eval.val=eval a :=
  (item_value _ (compact_placed a)).trans (decodeCompact_val a)

def kidsAppend : Code → Term .kids → Term .kids
  | .zero, b => b
  | .eps i, b => .node b (item (appendCompactIndex i startEps))
  | .node e n r, b =>
      kidsAppend r (Term.rep (fun (j : Term .kids)=> .node j (item (decodeCompact e))) n b)

def kidsOf (a : Code) : Term .kids := kidsAppend a .nil

def rootsAppend : Code → Roots → Roots
  | .zero, b => b
  | .eps i, b => .node b (kidsOf (.eps i))
  | .node e n r, b => rootsAppend r (Term.rep (fun (j : Roots)=>.node j (kidsOf e)) n b)

def rootsOf (a : Code) : Roots := rootsAppend a .nil
def rowsOf (a : Code) : Pat := (rootsOf a).rows

theorem node_repeat_value {z : Zone} (i : Term z) (k : Term z.under) (n : ℕ) :
    (Term.rep (fun (j : Term z)=>.node j k) n i).eval.val = i.eval.val+ω^k.eval.val*(n : Ordinal) := by
  induction n with
  | zero => simp [Term.rep_zero]
  | succ n ih =>
    rw [Term.rep_succ]
    change (Term.rep (fun (j : Term z)=>.node j k) n i).eval.val+ω^k.eval.val = _
    rw [ih,Nat.cast_succ,mul_add,mul_one,add_assoc]

theorem kidsAppend_value : ∀ (a : Code) (b : Term .kids),
    (kidsAppend a b).eval.val=b.eval.val+eval a
  | .zero,b => by simp [kidsAppend,EffectiveSelfIndexedEpsilon.eval]
  | .eps i,b => by
    change b.eval.val+ω^(item (appendCompactIndex i startEps)).eval.val = _
    rw [item_value _ (UnitForestLiteralRawLift.compact_index_placed i startEps UnitForestLiteralRawLift.start_placed),
      t_appendCompactIndex i startEps 0 t_startEps]
    simp [EffectiveSelfIndexedEpsilon.eval,omega0_opow_epsilon]
  | .node e n r,b => by
    rw [kidsAppend,kidsAppend_value r,node_repeat_value]
    change b.eval.val+ω^(@Term.eval .items (item (decodeCompact e))).val*(n:Ordinal)+eval r = _
    rw [code_item_value]
    simp [EffectiveSelfIndexedEpsilon.eval,add_assoc]

theorem kidsOf_value (a : Code) : (kidsOf a).eval.val=eval a := by
  rw [kidsOf,kidsAppend_value]
  exact zero_add _

theorem rootsAppend_value : ∀ (a : Code) (b : Roots),
    (rootsAppend a b).eval.val=b.eval.val+eval a
  | .zero,b => by simp [rootsAppend,EffectiveSelfIndexedEpsilon.eval]
  | .eps i,b => by
    change b.eval.val+ω^(kidsOf (.eps i)).eval.val = _
    rw [kidsOf_value]
    simp [EffectiveSelfIndexedEpsilon.eval,omega0_opow_epsilon]
  | .node e n r,b => by
    rw [rootsAppend,rootsAppend_value r,node_repeat_value]
    change b.eval.val+ω^(@Term.eval .kids (kidsOf e)).val*(n:Ordinal)+eval r = _
    rw [kidsOf_value]
    simp [EffectiveSelfIndexedEpsilon.eval,add_assoc]

theorem rootsOf_value (a : Code) : (rootsOf a).eval.val=eval a := by
  rw [rootsOf,rootsAppend_value]
  exact zero_add _

theorem rank_exact (a : Code) : HasRankRaw (rowsOf a) (eval a) := by
  rw [←rootsOf_value]
  exact (rootsOf a).rank

theorem rank_appended {R : Pat} {β : Ordinal.{0}}
    (hs : Stable (base++R)) (hr : HasRankRaw (base++R) β) (a : Code) :
    HasRankRaw ((Cursor.mk R emptyRegs).read (rootsOf a)) (β+eval a) := by
  rw [←rootsOf_value]
  exact DeepItems.rank_append hs hr (rootsOf a)

open UnitForestUnconditionalZeroTrim (Core core_valid rep_node_core item_core root_read_rows)

theorem kidsAppend_core (a : Code) (b : Term .kids) (h : Core b=true) :
    Core (kidsAppend a b)=true := by
  induction a generalizing b with
  | zero => exact h
  | eps i =>
    exact Bool.and_eq_true_iff.mpr ⟨h,item_core _ (UnitForestLiteralRawLift.compact_index_placed i startEps UnitForestLiteralRawLift.start_placed)⟩
  | node e n r ihE ihR =>
    exact ihR _ (rep_node_core b _ h (item_core _ (compact_placed e)) n)

theorem rootsAppend_core (a : Code) (b : Roots) (h : Core b=true) :
    Core (rootsAppend a b)=true := by
  induction a generalizing b with
  | zero => exact h
  | eps i =>
    exact Bool.and_eq_true_iff.mpr ⟨h,kidsAppend_core (.eps i) .nil rfl⟩
  | node e n r ihE ihR =>
    exact ihR _ (rep_node_core b _ h (kidsAppend_core e .nil rfl) n)

theorem rows_valid (a : Code) : Valid (rowsOf a) := by
  rw [rowsOf,←root_read_rows]
  exact core_valid _ (rootsAppend_core a .nil rfl)

theorem exact_range (α : Ordinal.{0}) (hα : α<segmentTop) :
    ∃ a : Code, a.Good ∧ Core (rootsOf a)=true ∧ Valid (rowsOf a) ∧ HasRankRaw (rowsOf a) α := by
  obtain ⟨a,ga,e⟩ := represent_below_top α hα
  exact ⟨a,ga,rootsAppend_core a .nil rfl,rows_valid a,e ▸ rank_exact a⟩

open RnKappaRecursion (lhVal lhVal_mem valueIndex_lhVal kappaVal kappaVal_spec lhVal_strictMono lhVal_add kappaVal_add)
open RnKappaIndex (IsKappaIndex IsLh)
open RnCanonicalValueLimit (valueIndex)
open RnEncoderRawBLP (HasValueRaw hasValueRaw_iff)
open RnPhiTwoZero (veblen_two_zero_lt_canonicalAnswer)

theorem code_below_answer {a : Code} (h : a.Good) : eval a<canonicalAnswer 2 :=
  (eval_below_top h).trans veblen_two_zero_lt_canonicalAnswer

noncomputable def endOf (a : Code) (h : a.Good) : canonicalRange 2 :=
  ⟨lhVal (eval a),lhVal_mem (code_below_answer h)⟩

theorem encode_value_exact (a : Code) (h : a.Good) :
    HasValueRaw 2 (rowsOf a) (endOf a h) ∧ valueIndex (endOf a h)=eval a := by
  have i := valueIndex_lhVal (code_below_answer h)
  exact ⟨(hasValueRaw_iff ..).2 (i.symm ▸ rank_exact a),i⟩

/-- Carlson’s actual root enumeration and Wilken’s right endpoint of
its row-one component, not just an unspecified order-isomorphic image. -/
theorem encode_component {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (a : Code) (h : a.Good) :
    IsKappaIndex (rows 1) (kappaVal rows (eval a)) (eval a) ∧
      IsLh (rows 1) (kappaVal rows (eval a)) (endOf a h).1 ∧
      HasValueRaw 2 (rowsOf a) (endOf a h) := by
  have s := kappaVal_spec hR (code_below_answer h)
  exact ⟨s.2.2,s.2.1,(encode_value_exact a h).1⟩

theorem encode_lt_iff {a b : Code} (ha : a.Good) (hb : b.Good) :
    (endOf a ha).1 < (endOf b hb).1 ↔ EffectiveSelfIndexedEpsilon.less a b=true := by
  rw [(EffectiveSelfIndexedEpsilon.semantic_lt_and_eq a b ha hb).1]
  constructor
  · intro h
    by_contra! no
    rcases no.lt_or_eq with lt|eq
    · exact (lhVal_strictMono lt (code_below_answer ha)).not_gt h
    · exact h.ne (congrArg lhVal eq.symm)
  · intro h
    exact lhVal_strictMono h (code_below_answer hb)

theorem encode_range {v : canonicalRange 2} (hv : valueIndex v<segmentTop) :
    ∃ (a : Code) (h : a.Good), endOf a h=v ∧ HasRankRaw (rowsOf a) (valueIndex v) := by
  obtain ⟨a,ha,eq⟩ := represent_below_top (valueIndex v) hv
  refine ⟨a,ha,Subtype.ext ?_,eq ▸ rank_exact a⟩
  change lhVal (eval a)=v.1
  rw [eq,RnKappaRecursion.lhVal_valueIndex]

/-- Appending a compiled code to an arbitrary stable ranked prefix
implements the Carlson hard-wall addition law on actual Qi tapes. -/
theorem appended_endpoint {R : Pat} {β : Ordinal.{0}} (hs : Stable (base++R))
    (hr : HasRankRaw (base++R) β) (hb : β<canonicalAnswer 2)
    (a : Code) (ha : a.Good) :
    ∃ v : canonicalRange 2,
      v.1 = lhVal β + (endOf a ha).1 ∧ valueIndex v=β+eval a ∧
      HasValueRaw 2 ((Cursor.mk R emptyRegs).read (rootsOf a)) v := by
  have h := code_below_answer ha
  have bh : β+eval a<canonicalAnswer 2 := by
    rw [← RnCanonicalOrderTypeLaws.canonicalAnswer_two_add_indecomp hb]
    exact (add_lt_add_iff_left β).2 h
  let v : canonicalRange 2 := ⟨lhVal (β+eval a),lhVal_mem bh⟩
  have idx := valueIndex_lhVal bh
  exact ⟨v,lhVal_add hb h,idx,(hasValueRaw_iff ..).2 (idx.symm ▸ rank_appended hs hr a)⟩

open UnitForestUnconditionalZeroTrim (erase)
open UnitForestPrimitiveRawEmitter (emitCore emitCore_primitive emitCore_exact render_item_exact erase_rep)
open UnitForestCompressedPrimitive (enc enc_eps enc_node reifC reifC_exact reifC_primitive
  coeffC coeffC_enc coeffC_primitive Context applyCtx applyCtx_primitive)
open UnitForestNumericCalls (encode node tag init last tag_node init_node last_node node_ne_zero
  init_lt last_lt tag_primitive init_primitive last_primitive repeatChild)

theorem kidsErase (a : Code) (b : Term .kids) :
    erase (kidsAppend a b)=appendCompactValue a (erase b) := by
  induction a generalizing b with
  | zero => rfl
  | eps i =>
    change U.child (erase b) (erase (item (appendCompactIndex i startEps))) =
      U.child (erase b) (appendCompactIndex i startEps)
    rw [render_item_exact _ (UnitForestLiteralRawLift.compact_index_placed i startEps UnitForestLiteralRawLift.start_placed)]
  | node e n r ihE ihR =>
    rw [kidsAppend,ihR,erase_rep,UnitForestReifier.appendCompactValue]
    change appendCompactValue r (U.rep n (erase b) (@erase .items (item (decodeCompact e)))) = _
    rw [render_item_exact _ (compact_placed e)]
    rfl

theorem kidsOfErase (a : Code) : erase (kidsOf a)=decodeCompact a := kidsErase a .nil

/-- Arithmetic instructions for the outer list of roots. An epsilon
atom needs a kid-level wrapper, not an illegal top-level unit. -/
def rootCtx (x : ℕ) : Context :=
  if _h : x=0 then []
  else if tag x=3 then rootCtx (last x)
  else if tag x=1 then [(1,1,reifC x)]
  else (1,coeffC x,reifC (init x))::rootCtx (last x)
termination_by x
decreasing_by all_goals exact last_lt _h

theorem rootCtx_primitive : Primrec rootCtx := by
  let tab (L : List Context) : Option Context :=
    let x := L.length
    some (if x=0 then [] else if tag x=3 then L.getD (last x) []
      else if tag x=1 then [(1,1,reifC x)]
      else (1,coeffC x,reifC (init x))::L.getD (last x) [])
  have X : Primrec (fun L : List Context=>L.length) := Primrec.list_length
  have t := tag_primitive.comp X
  have r := (Primrec.list_getD []).comp Primrec.id (last_primitive.comp X)
  have h : Primrec tab := Primrec.option_some_iff.2
    (Primrec.ite (Primrec.eq.comp X (Primrec.const 0)) (Primrec.const [])
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 3)) r
        (Primrec.ite (Primrec.eq.comp t (Primrec.const 1))
          (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1)
            (Primrec.pair (Primrec.const 1) (reifC_primitive.comp X))) (Primrec.const []))
          (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1)
            (Primrec.pair (coeffC_primitive.comp X) (reifC_primitive.comp (init_primitive.comp X)))) r))))
  have pr : Primrec₂ (fun (_ : Unit) x=>rootCtx x) := by
    apply Primrec.nat_strong_rec _ (h.comp₂ Primrec₂.right)
    intro _ x
    by_cases xz : x=0
    · subst x
      rw [rootCtx]
      simp [tab]
    unfold tab
    rw [List.length_map,List.length_range]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (last_lt xz),
      Option.map_some,Option.getD_some]
    conv_rhs => rw [rootCtx,dif_neg xz]
    simp only [if_neg xz]
  exact pr.comp (Primrec.const ()) Primrec.id

theorem rootCtx_payload (n r : ℕ) : rootCtx (node 3 n r)=rootCtx r := by rw [rootCtx]; simp

theorem rootCtx_eps (i : Code) :
    rootCtx (enc (.eps i)) = [(1,1,encode (decodeCompact (.eps i)))] := by
  have e := reifC_exact (Code.eps i)
  rw [enc_eps] at e
  rw [enc_eps,rootCtx]
  simp only [node_ne_zero,dite_false,tag_node,show (1:ℕ)≠3 by decide,if_false,if_true,e]

theorem rootCtx_node (e : Code) (n : ℕ) (r : Code) :
    rootCtx (enc (.node e n r)) =
      (1,n,encode (decodeCompact e))::rootCtx (enc r) := by
  have h : coeffC (node 2 (enc e) (node 3 n (enc r))) = n := coeffC_enc (.node e n r)
  rw [enc_node,rootCtx]
  simp only [node_ne_zero,dite_false,tag_node,show (2:ℕ)≠3 by decide,show (2:ℕ)≠1 by decide,
    if_false,init_node,last_node,h,rootCtx_payload,reifC_exact]

theorem rootCtx_exact (a : Code) (b : Roots) :
    applyCtx (rootCtx (enc a)) (encode (erase b)) = encode (erase (rootsAppend a b)) := by
  induction a generalizing b with
  | zero =>
    rw [UnitForestCompressedPrimitive.enc_zero,rootCtx]
    simp [applyCtx,rootsAppend]
  | eps i =>
    rw [rootCtx_eps]
    change node 1 (encode (erase b)) (encode (decodeCompact (.eps i))) =
      node 1 (encode (erase b)) (encode (@erase .kids (kidsOf (.eps i))))
    rw [kidsOfErase]
  | node e n r ihE ihR =>
    rw [rootCtx_node,UnitForestCompressedPrimitive.ctx_cons,rootsAppend]
    have kn : encode (decodeCompact e)=encode (@erase .kids (kidsOf e)) := congrArg encode (kidsOfErase e).symm
    rw [kn,repeatChild]
    have er : erase (Term.rep (fun (j : Roots)=>.node j (kidsOf e)) n b) =
        U.rep n (erase b) (@erase .kids (kidsOf e)) := erase_rep b (kidsOf e) n
    rw [←er]
    exact ihR _

def emitRankCode (x : ℕ) : Pat := emitCore (applyCtx (rootCtx x) 0)

theorem emitRankCode_primitive : Primrec emitRankCode :=
  emitCore_primitive.comp (applyCtx_primitive.comp rootCtx_primitive (Primrec.const 0))

theorem emitRankCode_exact (a : Code) : emitRankCode (enc a)=rowsOf a := by
  have e := rootCtx_exact a (.nil : Roots)
  change applyCtx (rootCtx (enc a)) 0=encode (erase (rootsOf a)) at e
  rw [emitRankCode,e]
  have h : Core (rootsOf a)=true := rootsAppend_core a .nil rfl
  exact (emitCore_exact (rootsOf a) h).trans (UnitForestUnconditionalZeroTrim.root_read_rows _)

theorem exact_good_range (α : Ordinal.{0}) :
    (∃ a : Code, a.Good ∧ HasRankRaw (emitRankCode (enc a)) α) ↔ α < segmentTop := by
  constructor
  · rintro ⟨a,ha,rank⟩
    rw [emitRankCode_exact] at rank
    rw [hasRankRaw_unique rank (rank_exact a)]
    exact eval_below_top ha
  · intro h
    obtain ⟨a,ga,_,_,hr⟩ := exact_range α h
    exact ⟨a,ga,emitRankCode_exact a ▸ hr⟩

theorem appended_kappa_root {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {β : Ordinal.{0}} (hb : β<canonicalAnswer 2) (a : Code) (ha : a.Good) (p : 0<eval a) :
    kappaVal rows (β+eval a) = lhVal β+kappaVal rows (eval a) :=
  kappaVal_add hR hb (code_below_answer ha) p

end LogicUnity.CrossRepo.RnNodeUnitExactRankEmitter
#print axioms LogicUnity.CrossRepo.RnNodeUnitExactRankEmitter.hier_shift_J
#print axioms LogicUnity.CrossRepo.RnNodeUnitExactRankEmitter.rank_exact
#print axioms LogicUnity.CrossRepo.RnNodeUnitExactRankEmitter.exact_good_range
#print axioms LogicUnity.CrossRepo.RnNodeUnitExactRankEmitter.encode_component
#print axioms LogicUnity.CrossRepo.RnNodeUnitExactRankEmitter.encode_range
#print axioms LogicUnity.CrossRepo.RnNodeUnitExactRankEmitter.appended_endpoint
#print axioms LogicUnity.CrossRepo.RnNodeUnitExactRankEmitter.appended_kappa_root
#print axioms LogicUnity.CrossRepo.RnNodeUnitExactRankEmitter.emitRankCode_primitive
#print axioms LogicUnity.CrossRepo.RnNodeUnitExactRankEmitter.emitRankCode_exact
