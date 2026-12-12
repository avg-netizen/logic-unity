import LogicUnity.Lanes.AstraA6.GapCopy
import LogicUnity.Lanes.AstraA6.RawCompletionSpans

/-!
# Exact seam tests for copying and completion

Away from a moving seam the raw affine entry rule commutes with relocation.
The stopping chain of a completion also commutes under its exact descent
law, even if the relocation increases the implementation's fuel.
-/

namespace LogicUnity.Lanes.AstraA6.GapSeam

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open GapCopy

private theorem sh_strict (h d : ℕ) : StrictMono (sh h d) := by
  intro x y hxy
  unfold sh
  split_ifs <;> omega

private theorem sh_getD {h d : ℕ} (hp : 0 < h) (t : Row) (k : ℕ) :
    (t.map (sh h d)).getD k 0 = sh h d (t.getD k 0) := by
  have z : sh h d 0 = 0 := by simp [sh,hp]
  conv_lhs => rw [← z]
  rw [List.getD_map]

private theorem sh_idxOf (h d x : ℕ) (t : Row) :
    (t.map (sh h d)).idxOf (sh h d x) = t.idxOf x := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    by_cases e : a = x
    · subst a
      simp
    · simp only [List.map_cons,List.idxOf_cons_ne _ e,
        List.idxOf_cons_ne _ ((sh_strict h d).injective.ne e),ih]

/-- Exact equality test for the affine entry arithmetic. -/
theorem affine_transport_iff {h d t x a : ℕ} (ha : a ≤ x) (hx : x ≤ t) :
    sh h d t + sh h d x - sh h d a = sh h d (t+x-a) ↔
      d = 0 ∨ h ≤ a ∨ (x < h ∧ (h ≤ t ∨ t+x-a < h)) := by
  unfold sh
  split_ifs <;> omega

/-- The entire partial copy at an individual entry commutes exactly when
every applicable affine entry satisfies its seam condition. The other
branches are purely order- and membership-based and always commute. -/
theorem apEntry_transport_iff {h d : ℕ} (hp : 0 < h) {t : Row} {l : ℕ}
    (mon : fromEnd t (l+1) ≤ fromEnd t 2) (x : ℕ) :
    apEntry (t.map (sh h d)) l (sh h d x) =
      (apEntry t l x).map (sh h d) ↔
    (x ≤ fromEnd t (l+1) → t.headD 0 ≤ x → fromEnd t (l+2) ≤ x →
      d = 0 ∨ h ≤ fromEnd t (l+2) ∨
        (x < h ∧ (h ≤ fromEnd t 2 ∨ fromEnd t 2 + x - fromEnd t (l+2) < h))) := by
  let f := sh h d
  have mono := sh_strict h d
  have head : (t.map f).headD 0 = f (t.headD 0) := by
    cases t <;> simp [f,sh,hp]
  have mem : f x ∈ t.map f ↔ x ∈ t := List.mem_map_of_injective mono.injective
  have cmp (a b : ℕ) : f a < f b ↔ a < b := mono.lt_iff_lt
  unfold apEntry
  change ((if fromEnd (t.map f) (l+1) < f x then none else
    if f x < (t.map f).headD 0 then some (f x) else
    if f x < fromEnd (t.map f) (l+2) then
      (if f x ∈ t.map f then some ((t.map f).getD ((t.map f).idxOf (f x)+l) 0)
       else none)
    else some (fromEnd (t.map f) 2 + f x - fromEnd (t.map f) (l+2))) = _) ↔ _
  have fromEnd_f (k : ℕ) : fromEnd (t.map f) k = f (fromEnd t k) := fromEnd_sh hp t k
  simp only [fromEnd_f,head,cmp,mem]
  split_ifs with h₁ h₂ h₃ h₄
  · simp [Nat.not_le_of_lt h₁]
  · exact ⟨fun _ _ h _ => (Nat.not_le_of_lt h₂ h).elim, fun _ => rfl⟩
  · rw [sh_idxOf,sh_getD hp]
    simp [Nat.not_le_of_lt h₃]
  · simp [Nat.not_le_of_lt h₃]
  · simp only [Option.map_some,Option.some.injEq, Nat.le_of_not_gt h₁,
      Nat.le_of_not_gt h₂,Nat.le_of_not_gt h₃,true_implies]
    exact affine_transport_iff (Nat.le_of_not_gt h₃) ((Nat.le_of_not_gt h₁).trans mon)

/-- Any internally-starting wide window commutes entrywise. No singleton
interval or restriction on the number of old rows is required. -/
theorem ap_inside {h d : ℕ} (hp : 0 < h) {t : Row} {l : ℕ}
    (len : l+2 ≤ t.length) (hi : fromEnd t (l+1) ≤ fromEnd t 2)
    (inside : h ≤ fromEnd t (l+2)) (s : Row) :
    ap (s.map (sh h d)) (t.map (sh h d)) l =
      (ap s t l).map (List.map (sh h d)) := by
  have low : 0 < fromEnd t (l+2) := hp.trans_le inside
  have low' : 0 < sh h d (fromEnd t (l+2)) :=
    (show sh h d 0 = 0 by simp [sh,hp]) ▸ (sh_strict h d low)
  simp only [ap,List.length_map,fromEnd_sh hp,
    if_neg (by omega : ¬ (t.length < l+2 ∨ fromEnd t (l+2) = 0)),
    if_neg (by omega : ¬ (t.length < l+2 ∨ sh h d (fromEnd t (l+2)) = 0))]
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hx := (apEntry_transport_iff (d:=d) hp hi x).2 (fun _ _ _ => Or.inr (Or.inl inside))
    simp only [List.map_cons,optMap,hx,ih]
    cases apEntry t l x <;> cases optMap (apEntry t l) s <;> rfl


/-- The actual list copy of an arbitrary-width internal window commutes
with insertion, including when the partial copy fails. -/
theorem copied_internal {U D B : Pat} {t : Row} {l : ℕ}
    (old : 2 ≤ U.length)
    (len : l+2 ≤ t.length)
    (inside : U.length+1 ≤ fromEnd t (l+2))
    (ord : fromEnd t (l+2) ≤ fromEnd t (l+1))
    (hi : fromEnd t (l+1) ≤ fromEnd t 2)
    (endIn : fromEnd t (l+1) ≤ (U++B).length+1) :
    let f := sh (U.length+1) D.length
    copied (frame U D B ++ [(t.map f,l)]) =
      (copied ((U++B)++[(t,l)])).map
        (fun q => frame U D (q.drop U.length)) := by
  let h := U.length+1
  let f := sh h D.length
  let a := fromEnd t (l+2)
  let b := fromEnd t (l+1)
  let block := (B.drop (a-h)).take (b-a)
  let g (r : Row × ℕ) := (ap r.1 t l).map (fun s => (s,r.2))
  let g' (r : Row × ℕ) := (ap r.1 (t.map f) l).map (fun s => (s,r.2))
  have hp : 0<h := by dsimp [h]; omega
  have ah : h ≤ a := inside
  have bh : h ≤ b := ah.trans ord
  have fa : f a = a+D.length := by simp [f,sh,not_lt.mpr ah]
  have fb : f b = b+D.length := by simp [f,sh,not_lt.mpr bh]
  have liftend (k : ℕ) : fromEnd (t.map f) k = f (fromEnd t k) :=
    fromEnd_sh hp t k
  have oldNe : (U++B).length ≠ 1 := by simp; omega
  have newNe : (frame U D B).length ≠ 1 := by rw [frame_length]; simp; omega
  change copied (frame U D B ++ [(t.map f,l)]) =
    (copied ((U++B)++[(t,l)])).map (fun q => frame U D (q.drop U.length))
  rw [copied_concat oldNe, copied_concat newNe, copiedWith, copiedWith]
  simp only [List.length_map,liftend,List.dropLast_concat]
  have slice (A : Pat) (r : Row × ℕ) (k m : ℕ) (fit : k+m ≤ A.length) :
      (((A++[r]).drop k).take m) = ((A.drop k).take m) := by
    rw [List.drop_append,List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have oldFit : (a-1)+(b-a) ≤ (U++B).length := by
    change b ≤ (U++B).length+1 at endIn
    have ab : a ≤ b := ord
    omega
  have newFit : (f a-1)+(f b-f a) ≤ (frame U D B).length := by
    rw [fa,fb,frame_length]
    change b ≤ (U++B).length+1 at endIn
    have ab : a ≤ b := ord
    omega
  rw [slice _ _ _ _ oldFit,slice _ _ _ _ newFit]
  change ((if t.length < l+2 ∨ f a < 1 then none else
    (optMap g' (((frame U D B).drop (f a-1)).take (f b-f a))).map
      (frame U D B ++ ·))) = _
  have af : ¬ (t.length < l+2 ∨ f a < 1) := by rw [fa]; omega
  have aa : ¬ (t.length < l+2 ∨ a < 1) := by omega
  simp only [if_neg af,if_neg (show ¬ (t.length < l+2 ∨ fromEnd t (l+2) < 1) from aa)]
  have window : (((frame U D B).drop (f a-1)).take (f b-f a)) =
      block.map (mapRow f) := by
    rw [fa,fb]
    have dd : (a+D.length-1)-(U++D).length=a-h := by simp [h]; omega
    have drop_old : (U++D).length ≤ a+D.length-1 := by simp [h] at *; omega
    simp only [frame, f]
    rw [List.drop_append, List.drop_eq_nil_of_le drop_old, List.nil_append, dd]
    have ba : b+D.length-(a+D.length)=b-a := by omega
    rw [ba, ← List.map_drop, ← List.map_take]
  have winOld : (((U++B).drop (a-1)).take (b-a)) = block := by
    have aq : U.length ≤ a-1 := by dsimp [h] at ah; omega
    rw [List.drop_append, List.drop_eq_nil_of_le aq, List.nil_append]
    have eq : a-1-U.length=a-h := by dsimp [h]; omega
    rw [eq]
  have opt (xs : Pat) : optMap g' (xs.map (mapRow f)) =
      (optMap g xs).map (List.map (mapRow f)) := by
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      have one : g' (mapRow f r) = (g r).map (mapRow f) := by
        unfold g' g mapRow
        rw [ap_inside (d:=D.length) hp len hi inside]
        cases ap r.1 t l <;> rfl
      simp only [List.map_cons,optMap,one,ih]
      cases g r <;> cases optMap g xs <;> rfl
  rw [window,opt]
  change ((optMap g block).map (List.map (mapRow f))).map (frame U D B ++ ·) =
    ((optMap g (((U++B).drop (a-1)).take (b-a))).map ((U++B) ++ ·)).map
      (fun q => frame U D (q.drop U.length))
  rw [winOld]
  cases optMap g block with
  | none => rfl
  | some C =>
    simp only [Option.map_some,Option.some.injEq]
    have eq : ((U++B)++C).drop U.length = B++C := by
      simp [List.append_assoc]
    rw [eq,frame_append]

/-- A descending predecessor chain consumes at most x-lo moves. -/
def Downward (P : Pat) : Prop :=
  ∀ x, 0 < x → fromEnd (P.getD (x-1) ([],0)).1 3 < x

theorem chain_saturated (P : Pat) (down : Downward P) (lo fuel extra x : ℕ)
    (enough : x-lo ≤ fuel) :
    chainXs P lo (fuel+extra) x = chainXs P lo fuel x := by
  induction fuel generalizing x with
  | zero =>
    rw [Nat.zero_add,chainXs_stop P (by omega),chainXs]
  | succ fuel ih =>
    rw [Nat.succ_add,chainXs,chainXs]
    split_ifs with h
    · have hdown := down x (by omega)
      rw [ih _ (by omega)]
    · rfl

private theorem pred_transport {U D B : Pat} (down : Downward (U++B)) {x : ℕ}
    (hx : 0<x) :
    fromEnd ((frame U D B).getD (sh (U.length+1) D.length x-1) ([],0)).1 3 =
      sh (U.length+1) D.length (fromEnd ((U++B).getD (x-1) ([],0)).1 3) := by
  by_cases h : x < U.length+1
  · have hidx : x-1 < U.length := by omega
    have hr := down x hx
    simp only [frame,sh,if_pos h,if_pos (hr.trans h)]
    rw [List.getD_append _ _ _ _ (by simp; omega),List.getD_append U D _ _ hidx,
      List.getD_append U B _ _ hidx]
  · rw [frame_get hx (fun e => False.elim (h e))]
    exact fromEnd_sh (by omega) _ _

theorem chain_frame_same_fuel (U D B : Pat) (down : Downward (U++B))
    (lo fuel x : ℕ) :
    let f := sh (U.length+1) D.length
    chainXs (frame U D B) (f lo) fuel (f x) =
      (chainXs (U++B) lo fuel x).map f := by
  let f := sh (U.length+1) D.length
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    change (if f lo < f x then f x :: chainXs (frame U D B) (f lo) fuel
      (fromEnd ((frame U D B).getD (f x-1) ([],0)).1 3) else [f x]) =
      (if lo < x then x :: chainXs (U++B) lo fuel
        (fromEnd ((U++B).getD (x-1) ([],0)).1 3) else [x]).map f
    by_cases h : lo < x
    · have hh : f lo < f x := sh_strict _ _ h
      rw [if_pos hh,if_pos h,pred_transport down (by omega),ih]
      rfl
    · have hh : ¬ f lo < f x := fun e => h ((sh_strict _ _).lt_iff_lt.mp e)
      simp only [if_neg h,if_neg hh,List.map_cons,List.map_nil]

/-- The completion payload itself is invariant under insertion, even
when the literal raw definition automatically increases its fuel. -/
theorem completion_payload_frame (U D B : Pat) (down : Downward (U++B))
    (lo x : ℕ) :
    let f := sh (U.length+1) D.length
    ((chainXs (frame U D B) (f lo) (f x) (f x)).drop 1).dropLast =
      ((((chainXs (U++B) lo x x).drop 1).dropLast).map f) := by
  let f := sh (U.length+1) D.length
  change ((chainXs (frame U D B) (f lo) (f x) (f x)).drop 1).dropLast = _
  rw [chain_frame_same_fuel U D B down lo (f x) x]
  have hle : x ≤ f x := by dsimp [f,sh]; split <;> omega
  have e : f x = x + (f x-x) := by omega
  nth_rw 1 [e]
  rw [chain_saturated (U++B) down lo x (f x-x) x (by omega)]
  simp only [← List.map_drop, ← List.map_dropLast]

/-- Failure occurs when the input crosses the seam, and also when only
the old affine output crosses it. Both are exact raw-entry checks. -/
theorem crossing_controls :
    let t : Row := [3,4,5,6,7]
    apEntry t 1 6 = some 7 ∧
      apEntry (t.map (sh 6 2)) 1 (sh 6 2 6) = some 11 ∧
      (apEntry t 1 6).map (sh 6 2) = some 9 ∧
      apEntry (t.map (sh 7 2)) 1 (sh 7 2 6) = some 7 ∧
      (apEntry t 1 6).map (sh 7 2) = some 9 := by decide

end LogicUnity.Lanes.AstraA6.GapSeam
