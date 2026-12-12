import LogicUnity.CrossRepo.VariablePointer
import LogicUnity.Lanes.AstraA6.ProtectedExpand

/-! A protected literal suffix has one fixed rank increment in every
stable earlier context. Its fully repeated terminal pointer cannot
land at the first long-partner value. -/

namespace LogicUnity.CrossRepo.ProtectedPointer

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open GapCopy GapSeam GapCompletion ProtectedExpand BlockAmplification
open LogicUnity.CrossRepo.SmallPointer
open scoped Ordinal
private abbrev O := Ordinal.{0}

structure InternalWindow (U B : Pat) (t : Row) (l : ℕ) : Prop where
  len : l+2 ≤ t.length
  inside : U.length+1 ≤ fromEnd t (l+2)
  ord : fromEnd t (l+2) ≤ fromEnd t (l+1)
  hi : fromEnd t (l+1) ≤ fromEnd t 2
  endIn : fromEnd t (l+1) ≤ (U++B).length+1

theorem kind_frame (U D B : Pat) (t : Row) (l : ℕ) (hU : 2 ≤ U.length) :
    let f := sh (U.length+1) D.length
    Raw.kind (frame U D B ++ [(t.map f,l)]) = Raw.kind ((U++B)++[(t,l)]) := by
  let f := sh (U.length+1) D.length
  have ne : (U++B).length ≠ 1 := by simp; omega
  have ne' : (frame U D B).length ≠ 1 := by rw [frame_length]; simp; omega
  have heads : (t.map f).take 3 = [0,1,2] ↔ t.take 3 = [0,1,2] :=
    first_three_sh (U.length+1) D.length (by omega) t
  change Raw.kind (frame U D B ++ [(t.map f,l)]) = Raw.kind ((U++B)++[(t,l)])
  rw [kind_concat ne, kind_concat ne']
  simp only [List.length_map, heads]

theorem case_frame_window (U D B : Pat) (t : Row) (l : ℕ) (hU : 2 ≤ U.length)
    (ok : InternalWindow U B t l) :
    let f := sh (U.length+1) D.length
    Raw.case (frame U D B ++ [(t.map f,l)]) = Raw.case ((U++B)++[(t,l)]) := by
  let f := sh (U.length+1) D.length
  have ne : ((U++B)++[(t,l)]).length ≠ 2 := by simp; omega
  have ne' : (frame U D B ++ [(t.map f,l)]).length ≠ 2 := by
    simp only [List.length_append,List.length_singleton,frame_length]
    simp at ne hU ⊢
    omega
  have e := copied_internal (D:=D) hU ok.len ok.inside ok.ord ok.hi ok.endIn
  change Raw.case (frame U D B ++ [(t.map f,l)]) = _
  dsimp only at e
  rw [Raw.case, Raw.case, if_neg ne, if_neg ne',e]
  cases cp : copied ((U++B)++[(t,l)]) with
  | none => rfl
  | some _ =>
    simp only [Option.map_some,reduceCtorEq,if_false]
    exact kind_frame U D B t l hU

/-- A rank derivation relative to an older prefix, with operations
whose original witnesses are protected from all earlier insertions.
The ordinal records only the suffix contribution. -/
inductive Relative (U : Pat) : Pat → O → Prop
  | empty : Relative U [] 0
  | succ {B j δ} : U.length+1 ≤ j → Relative U B δ →
      Relative U (B++[nodeRow 0 j]) (δ+1)
  | del {B t l δ} : InternalWindow U B t l →
      copied ((U++B)++[(t,l)]) = none → Relative U B δ →
      Relative U (B++[(t,l)]) δ
  | move {B C Q t l δ} : InternalWindow U B t l →
      copied ((U++B)++[(t,l)]) = some (U++C) →
      GoodSteps U (U++C) (newPositions C) →
      Raw.kind ((U++B)++[(t,l)]) = .M →
      M ((U++B)++[(t,l)]) = some (U++Q) → Relative U Q δ →
      Relative U (B++[(t,l)]) δ
  | lim {B a j} (δ : ℕ → O) (C : ℕ → Pat) :
      U.length+1 ≤ j → U.length+1 ≤ a → a ≤ (U++B).length+1 →
      (∀ m, E ((U++B)++[nodeRow a j]) (m+1) = some (U++C m)) →
      (∀ m, Relative U (C m) (δ m)) →
      Relative U (B++[nodeRow a j]) (⨆ m, δ m)

theorem Relative.rank_frame {U B : Pat} {δ : O} (r : Relative U B δ)
    (hbase : base <+: U) (stable : Stable U) (D : Pat) (hs : Stable (U++D))
    {β : O} (rank : HasRankRaw (U++D) β) :
    HasRankRaw (frame U D B) (β+δ) := by
  let f := sh (U.length+1) D.length
  have hU : 2 ≤ U.length := hbase.length_le
  have f0 : f 0 = 0 := by simp [f,sh]
  induction r with
  | empty => simpa [frame] using rank
  | @succ B j δ hj sub ih =>
    have eq := case_frame_node U D B hbase 0 j hj
    dsimp only at eq
    rw [frame_append,List.map_singleton,eq.1]
    rw [← add_assoc]
    apply HasRankRaw.succ
    · rw [eq.2]
      obtain ⟨T,rfl⟩ := hbase
      rw [List.append_assoc base T B,case_node]
      rfl
    · rw [List.dropLast_concat]
      exact ih
  | @del B t l δ ok bad sub ih =>
    rw [frame_append,List.map_singleton]
    apply HasRankRaw.del
    · rw [show mapRow f (t,l)=(t.map f,l) from rfl,
        case_frame_window U D B t l hU ok,Raw.case,
        if_neg (by simp; omega),bad]
      rfl
    · rw [List.dropLast_concat]
      exact ih
  | @move B C Q t l δ ok cp good kind step sub ih =>
    rw [frame_append,List.map_singleton]
    change HasRankRaw (frame U D B ++ [(t.map f,l)]) _
    apply HasRankRaw.trans
    · rw [case_frame_window U D B t l hU ok,Raw.case,
        if_neg (by simp; omega),cp,if_neg (by simp),kind]
    · have e := M_internal (D:=D) hU ok.len ok.inside ok.ord ok.hi ok.endIn cp stable hs good
      dsimp only at e
      rw [step] at e
      simpa only [Option.map_some,List.drop_left] using e
    · exact ih
  | @lim B a j ds C hj ha inP steps sub ih =>
    have eq := case_frame_node U D B hbase a j hj
    dsimp only at eq
    rw [frame_append,List.map_singleton,eq.1,Ordinal.add_iSup]
    refine .lim (fun m => β+ds m) (fun m => frame U D (C m)) ?_ ?_ ih
    · rw [eq.2]
      obtain ⟨T,rfl⟩ := hbase
      rw [List.append_assoc base T B,case_node,if_neg (by omega)]
    · intro m
      have e := E_frame_node U D B a j (m+1) hU ha inP
      dsimp only at e
      rw [steps m] at e
      simpa only [Option.map_some,List.drop_left] using e


private theorem forest_last_bounded (x : F) (nonempty : x ≠ .nil)
    (h p i : ℕ) (hp : h ≤ p) (pi : p < i) :
    ∃ (B : Pat) (a j : ℕ), h ≤ a ∧ a < j ∧ j=i+Raw.size x-1 ∧
      enc x p i = B++[nodeRow a j] := by
  induction x generalizing p i with
  | nil => exact (nonempty rfl).elim
  | snoc init kids _ ih =>
    cases kids with
    | nil =>
      refine ⟨enc init p i,p,i+Raw.size init,hp,by omega,?_,?_⟩
      · simp [Raw.size]
      · simp [enc]
    | snoc i0 c0 =>
      obtain ⟨X,a,j,ha,aj,jval,eq⟩ := ih (by simp) (i+Raw.size init) (i+Raw.size init+1)
        (by omega) (by omega)
      refine ⟨enc init p i++nodeRow p (i+Raw.size init)::X,a,j,ha,aj,?_,?_⟩
      · simp only [Raw.size] at jval ⊢
        omega
      · rw [enc,eq]
        simp

/-- The protected grammar contains all ordinary literal forests,
not just a bounded computation or a single tested limit fan. -/
theorem Relative.of_forest (U : Pat) (Ulen : 2 ≤ U.length)
    {x : F} {α : O} (hx : TrackA.HasRank x α) :
    Relative U (enc x 0 (U.length+1)) α := by
  let h := U.length+1
  have h3 : 3 ≤ h := by dsimp [h]; omega
  change Relative U (enc x 0 h) α
  induction hx with
  | nil => exact .empty
  | @succ i γ _ ih =>
    simpa only [enc,List.append_nil] using
      (Relative.succ (j:=h+Raw.size i) (by dsimp [h]; omega) ih)
  | @lim i c hc δ _ ih =>
    obtain ⟨X,a,j,ha,aj,hj,eq⟩ := forest_last_bounded c hc
      h (h+Raw.size i) (h+Raw.size i+1) (by omega) (by omega)
    let B := enc i 0 h++nodeRow 0 (h+Raw.size i)::X
    have all : enc (.snoc i c) 0 h = B++[nodeRow a j] := by
      rw [enc,eq]
      simp [B]
    have hx : B.length+1 = Raw.size (.snoc i c) := by
      have e := congrArg List.length all
      simpa only [length_enc,List.length_append,List.length_singleton] using e.symm
    have fit : a ≤ (U++B).length+1 := by
      simp only [List.length_append,Raw.size] at hx ⊢
      dsimp [h] at hj
      omega
    have e (m : ℕ) : E ((U++B)++[nodeRow a j]) (m+1) =
        some (U++enc (F.E (m+1) (.snoc i c)) 0 h) := by
      rw [List.append_assoc,←all]
      exact E_enc (m+1) c hc i 0 h U rfl h3 (by omega)
    rw [all]
    exact .lim δ (fun m => enc (F.E (m+1) (.snoc i c)) 0 h)
      (by dsimp [h] at ha; omega) ha fit e ih

theorem repeated_value_ne_long (β δ : O) (below : β < longMinimum 1) :
    β+δ*ω ≠ longMinimum 1 := by
  by_cases hδ : δ < longMinimum 1
  · exact (repeated_rank_below_long below hδ).ne
  · have h : longMinimum 1 ≤ δ := le_of_not_gt hδ
    have pos : 0 < δ := (show 0 ≤ β from zero_le).trans_lt (below.trans_le h)
    have two : δ < δ*2 := by
      rw [(one_add_one_eq_two : (1 : O) + 1 = 2).symm,mul_add,mul_one]
      exact lt_add_of_pos_right _ pos
    have bound : δ*2 ≤ δ*ω := by
      exact mul_le_mul_right (by simpa using (natCast_lt_omega0 2).le) δ
    exact ne_of_gt (h.trans_lt (two.trans_le (bound.trans le_add_self)))

/-- A fully protected literal copied-suffix grammar cannot hit L(1)
over an older prefix whose rank is below L(1). -/
theorem protected_pointer_not_long {U B : Pat} {h : ℕ} {β δ : O}
    (rel : Relative U B δ)
    (basePref : base <+: U) (address : U.length+1 = h)
    (nonempty : 0 < B.length) (entries : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ h+B.length)
    (localPrefix : LocallyStable U) (localSuffix : LocallyStable (U++B))
    (rank : HasRankRaw U β) (below : β < longMinimum 1) :
    ¬ HasRankRaw ((U++B)++[nodeRow h ((U++B).length+1)]) (longMinimum 1) := by
  subst h
  have exactRank := rank_repeated_suffix (δ:=δ) basePref rfl nonempty entries localPrefix localSuffix rank
    (fun D {_} hs hr => rel.rank_frame basePref (stable_of_local localPrefix) D hs hr)
  intro r
  exact repeated_value_ne_long β δ below (hasRankRaw_unique exactRank r)

end LogicUnity.CrossRepo.ProtectedPointer
