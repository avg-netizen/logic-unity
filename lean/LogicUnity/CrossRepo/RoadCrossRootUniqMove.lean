import LogicUnity.CrossRepo.RoadCrossRootUniqBack

/-!
# CROSS-ROOT: rows that copy a segment to another place

* **`move_joint`**: the row `(s,a,b,u,n+1,n+2)/3` copies the rows `a..b-1` and puts them over the row `u` instead of `s`. If the tape with the copy written out
  lies in `OrdZ`, so does the short one, with the same rank: one row in place of `b-a`.
* **`pair_joint`**: the rows `firstTwo` after the stem, with which the tapes `tapeS (.low f)` begin (`tape_first`), but not every tape of the class,
  moved to `u`, write in two calls a limit row over `u` and a limit row over that one.
* **`rows_stay`**: on a path of unary calls all rows but the last stay in place, unless the path goes through the tape without the last row.
* **`call_half`**: one copying call at most doubles the number of rows.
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
open RawBLPWellFormed RawAffineTransient RawOrderedCopy
open LogicUnity.Lanes.AstraA8.Five (stable_M short_case)

open RawReplicaSweep (valid_suffix_bounds)
open private M_extends copied_extends from LogicUnity.Lanes.AstraA2.Prefix

/-- The limit row at position `n` over the row `s`. -/
def limRow (s n : ℕ) : Row × ℕ := ([0,1,2,s,n,n+1],3)

/-- The row that copies the rows `a..b-1` and puts them over `u` instead of `s`. `n` rows stand before it. -/
def moveRow (s a b u n : ℕ) : Row × ℕ := ([s,a,b,u,n+1,n+2],3)

/-- The row that copies the rows from `a` on and puts them over `a` instead of `s`. -/
def nodeCopy (s a n : ℕ) : Row × ℕ := ([s,a,n+1,n+2],1)

/-- Entries of a moved segment. -/
def moveAt (s a u d x : ℕ) : ℕ := if x < s then x else if x < a then u else x+d

/-- A row that copies the segment `B` of `H ++ B ++ K`, entry by entry. -/
theorem copy_at {H B K : Pat} {t : Row × ℕ} {φ : ℕ → ℕ} (hH : 2 ≤ H.length) (pos : 0 < B.length)
    (len : t.2+2 ≤ t.1.length) (lo : cutLo t = H.length+1) (hi : cutHi t = (H++B).length+1)
    (e : ∀ r ∈ B, ∀ x ∈ r.1, apEntry t.1 t.2 x = some (φ x)) :
    copied (H++B++K++[t]) = some (H++B++K++B.map (mapRow φ)) := by
  have n : (H++B).length = H.length+B.length := List.length_append
  have sp : spanRows (H++B++K) t = B := by
    rw [spanRows,lo,hi,Nat.add_sub_cancel,List.append_assoc,List.drop_left,
      show (H++B).length+1-(H.length+1) = B.length by omega,List.take_left]
  obtain ⟨t,l⟩ := t
  have lo' : fromEnd t (l+2) = H.length+1 := lo
  rw [copied_concat (by simp; omega)]
  change (if t.length < l+2 ∨ fromEnd t (l+2) < 1 then none else
    (optMap (remap (t,l)) (spanRows (H++B++K++[(t,l)]) (t,l))).map ((H++B++K++[(t,l)]).dropLast++·)) = _
  rw [if_neg (by dsimp only at len; omega),span_snoc (by rw [lo]; omega) (by rw [lo,hi]; omega) (by rw [hi]; simp),
    List.dropLast_concat,sp,optMap_total _ (mapRow φ) B]
  · rfl
  intro r m
  change (if t.length < l+2 ∨ fromEnd t (l+2) = 0 then none else optMap (apEntry t l) r.1).map (fun t => (t,r.2)) = _
  rw [if_neg (by dsimp only at len; omega),optMap_total _ φ r.1 (e r m)]
  rfl

/-- What the segment may refer to: rows before `s`, `s` itself, rows of the segment. -/
def SegOver (s a : ℕ) (B : Pat) : Prop := ∀ r ∈ B, ∀ x ∈ r.1, x ≤ s ∨ a ≤ x

theorem seg_bound {H B K : Pat} (v : Valid (H++B++K)) (hH : 2 ≤ H.length) : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ (H++B).length+1 := by
  have w : Valid (H++B) := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by simp [base]; omega))
    (List.prefix_append ..)
  intro r m x hx
  have := valid_suffix_bounds w rfl rfl r m x hx
  simp only [List.length_append]; omega

theorem move_copy {H B K : Pat} {s u : ℕ} (v : Valid (H++B++K)) (hH : 2 ≤ H.length) (pos : 0 < B.length)
    (hs : s ≤ H.length) (o : SegOver s (H.length+1) B) :
    copied (H++B++K++[moveRow s (H.length+1) ((H++B).length+1) u (H++B++K).length]) =
      some (H++B++K++B.map (mapRow (moveAt s (H.length+1) u (B.length+K.length)))) := by
  refine copy_at hH pos (show 5 ≤ 6 by decide) rfl rfl ?_
  intro r m x hx
  have b := seg_bound v hH r m x hx
  have c := o r m x hx
  simp only [List.length_append] at b ⊢
  simp only [moveRow,apEntry,fromEnd,moveAt]
  simp only [List.length_cons,List.length_nil,List.getD_cons_succ,List.getD_cons_zero,List.headD_cons,Nat.reduceAdd,Nat.reduceSub]
  rw [if_neg (by omega)]
  by_cases h : x < s
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h]
  by_cases k : x < H.length+1
  · obtain rfl : x = s := by omega
    rw [if_pos k,if_pos k,if_pos (by simp)]
    simp
  · rw [if_neg k,if_neg k]
    exact congrArg some (by omega)

theorem node_copy {H B : Pat} {s : ℕ} (v : Valid (H++B)) (hH : 2 ≤ H.length) (pos : 0 < B.length)
    (hs : s ≤ H.length) (o : SegOver s (H.length+1) B) :
    copied (H++B++[nodeCopy s (H.length+1) (H++B).length]) =
      some (H++B++B.map (mapRow (moveAt s (H.length+1) (H.length+1) B.length))) := by
  have q := copy_at (H:=H) (B:=B) (K:=[]) (t:=nodeCopy s (H.length+1) (H++B).length)
    (φ:=moveAt s (H.length+1) (H.length+1) B.length) hH pos (show 3 ≤ 4 by decide) rfl rfl ?_
  · simpa only [List.append_nil] using q
  intro r m x hx
  have b := seg_bound (K:=[]) (by simpa using v) hH r m x hx
  have c := o r m x hx
  simp only [List.length_append] at b ⊢
  simp only [nodeCopy,apEntry,fromEnd,moveAt]
  simp only [List.length_cons,List.length_nil,List.getD_cons_succ,List.getD_cons_zero,List.headD_cons,Nat.reduceAdd,Nat.reduceSub]
  rw [if_neg (by omega)]
  by_cases h : x < s
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h]
  by_cases k : x < H.length+1
  · obtain rfl : x = s := by omega
    rw [if_pos k,if_pos k,if_pos (by simp)]
    simp
  · rw [if_neg k,if_neg k]
    exact congrArg some (by omega)

/-- A last row with first entry at least 3 that can be copied is a call of `M`. -/
theorem high_case {Z : Pat} {r : Row × ℕ} (vz : Valid Z) (h : 3 ≤ r.1.headD 0)
    (cp : copied (Z++[r]) ≠ none) : Raw.case (Z++[r]) = .M := by
  have := vz.base_len
  obtain ⟨s,l⟩ := r
  unfold Raw.case
  rw [if_neg (by simp; omega),if_neg cp,kind_concat (by omega)]
  have n : s.take 3 ≠ [0,1,2] := by
    intro e
    cases s with
    | nil => cases e
    | cons a t => simp only [List.take_succ_cons,List.cons.injEq] at e; simp only [List.headD_cons] at h; omega
  rw [if_neg (fun q => n q.1),if_neg (fun q => n q.1)]

/-- **One call back.** A copying last row in place of the rows it writes. -/
theorem call_back {Z W : Pat} {r : Row × ℕ} {a : O} (o : OrdZ (Z++W)) (s : Stable (Z++W)) (q : HasRankRaw (Z++W) a)
    (vZ : Valid Z) (at' : RowAt (Z.length+1) r) (h : 3 ≤ r.1.headD 0) (even : suitable r.1 = false)
    (cp : copied (Z++[r]) = some (Z++W)) :
    OrdZ (Z++[r]) ∧ Stable (Z++[r]) ∧ HasRankRaw (Z++[r]) a ∧ Valid (Z++[r]) := by
  have v : Valid (Z++W) := o.toL.valid
  have w : Valid (Z++[r]) := RawBLPWellFormed.valid_snoc vZ at'
  have c := high_case vZ h (by rw [cp]; exact Option.some_ne_none _)
  have m := stable_M v s cp
  exact ⟨.back o w (.inr (.inl ⟨c,m⟩)),stable_append_unsuitable (stable_prefix v s (List.prefix_append ..)) even,.trans c m q,w⟩

/-- **Moving a segment.** If the tape `H ++ B ++ K` followed by a copy of `B` over another row `u` lies in `OrdZ`, the copy can be replaced by one row. -/
theorem move_joint {H B K : Pat} {s u : ℕ} {a : O} (hH : 2 ≤ H.length) (pos : 0 < B.length) (h3 : 3 ≤ s)
    (hs : s ≤ H.length) (hu : (H++B).length+1 < u) (hn : u ≤ (H++B++K).length) (o : SegOver s (H.length+1) B)
    (z : OrdZ (H++B++K++B.map (mapRow (moveAt s (H.length+1) u (B.length+K.length)))))
    (st : Stable (H++B++K++B.map (mapRow (moveAt s (H.length+1) u (B.length+K.length)))))
    (q : HasRankRaw (H++B++K++B.map (mapRow (moveAt s (H.length+1) u (B.length+K.length)))) a) :
    let P := H++B++K++[moveRow s (H.length+1) ((H++B).length+1) u (H++B++K).length]
    OrdZ P ∧ Stable P ∧ HasRankRaw P a ∧ Valid P := by
  have v : Valid (H++B++K++B.map (mapRow (moveAt s (H.length+1) u (B.length+K.length)))) := z.toL.valid
  have w : Valid (H++B++K) := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by simp [base]; omega))
    (List.prefix_append ..)
  refine call_back z st q w ?_ h3 (by simp [suitable,moveRow]) (move_copy w hH pos hs o)
  refine ⟨?_,show 3 ≤ 6 by decide,rfl,rfl,.inr (.inr ⟨show 4 < 6 by decide,show 6 % 2 = 0 by decide,.inl (show 2*3 = 6 by decide)⟩)⟩
  simp only [List.length_append] at hu hn ⊢
  simp [moveRow,Increasing,List.pairwise_cons]; omega

/-- A valid tape without its end is valid. -/
theorem valid_head {P W : Pat} (v : Valid (P++W)) (h : 2 ≤ P.length) : Valid P :=
  v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by simpa [base] using h)) (List.prefix_append ..)

/-- The two rows after the stem of every tape of the class. -/
def firstTwo : Pat := [limRow 3 4,([3,4,5,6],1)]

theorem limRow_at {s n : ℕ} (a : 2 < s) (b : s < n) : RowAt n (limRow s n) := by
  refine ⟨?_,show 3 ≤ 6 by decide,rfl,rfl,.inr (.inr ⟨show 4 < 6 by decide,show 6 % 2 = 0 by decide,.inl (show 2*3 = 6 by decide)⟩)⟩
  simp [limRow,Increasing,List.pairwise_cons]; omega

/-- **One row for two.** Let `C` begin with the stem, a limit row and the copying row `(3,4,5,6)/1`, as shortest tapes of the class at `ε_f` do (not every tape of the class). Moved to the row `u` they write two limit
rows, the first over `u`, the second over the first, in two calls. -/
theorem pair_joint {C : Pat} {u : ℕ} {a : O} (p : stem++firstTwo <+: C) (hu : 6 < u) (hn : u ≤ C.length)
    (z : OrdZ (C++[limRow u (C.length+1),limRow (C.length+1) (C.length+2)]))
    (st : Stable (C++[limRow u (C.length+1),limRow (C.length+1) (C.length+2)]))
    (q : HasRankRaw (C++[limRow u (C.length+1),limRow (C.length+1) (C.length+2)]) a) :
    let P := C++[moveRow 3 4 6 u C.length]
    OrdZ P ∧ Stable P ∧ HasRankRaw P a ∧ Valid P := by
  obtain ⟨K,hK⟩ := p
  obtain ⟨N,hN⟩ : ∃ N, C.length = N := ⟨_,rfl⟩
  have l : N = 5+K.length := by rw [← hN,← hK]; simp [stem,base,firstTwo,Above.leaf]; omega
  have hC : 2 ≤ C.length := by omega
  rw [hN] at z st q hn ⊢
  have v := z.toL.valid
  have w := valid_head v hC
  have e : C++[limRow u (N+1),limRow (N+1) (N+2)] = (C++[limRow u (N+1)])++[limRow (N+1) (N+2)] := by simp
  rw [e] at z st q v
  have hN1 : (C++[limRow u (N+1)]).length = N+1 := by simp [hN]
  have w1 := valid_head v (by omega)
  have c1 := node_copy (H:=C) (B:=[limRow u (N+1)]) (s:=u) w1 hC (by simp) (by omega) (by
    intro r m x hx
    obtain rfl := List.mem_singleton.mp m
    simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx; omega)
  have i1 : ([limRow u (N+1)] : Pat).map (mapRow (moveAt u (N+1) (N+1) 1)) = [limRow (N+1) (N+2)] := by
    simp only [limRow,mapRow,moveAt,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
  rw [hN1,hN,show ([limRow u (N+1)] : Pat).length = 1 from rfl,i1] at c1
  obtain ⟨z1,s1,q1,_⟩ := call_back z st q w1 (r:=nodeCopy u (N+1) (N+1))
    (by
      rw [hN1]
      refine ⟨?_,show 3 ≤ 4 by decide,rfl,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
      simp [nodeCopy,Increasing,List.pairwise_cons]; omega)
    (show 3 ≤ u by omega) (by simp [suitable,nodeCopy]) c1
  have c2 := move_copy (H:=stem) (B:=firstTwo) (K:=K) (s:=3) (u:=u) (by rw [hK]; exact w) (by decide) (by decide) (by decide) (by
    intro r m x hx
    simp only [firstTwo,limRow,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hx <;> (change x ≤ 3 ∨ 4 ≤ x; omega))
  have i2 : firstTwo.map (mapRow (moveAt 3 (stem.length+1) u (firstTwo.length+K.length))) = [limRow u (N+1),nodeCopy u (N+1) (N+1)] := by
    rw [show firstTwo.length = 2 from rfl,show stem.length = 3 from rfl]
    simp only [firstTwo,limRow,nodeCopy,mapRow,moveAt,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
  rw [i2,hK,hN] at c2
  have e2 : C++[limRow u (N+1)]++[nodeCopy u (N+1) (N+1)] = C++[limRow u (N+1),nodeCopy u (N+1) (N+1)] := by simp
  rw [e2] at z1 s1 q1
  refine call_back z1 s1 q1 w (r:=moveRow 3 4 6 u N) ?_ (show 3 ≤ 3 by decide) (by simp [suitable,moveRow]) c2
  rw [hN]
  refine ⟨?_,show 3 ≤ 6 by decide,rfl,rfl,.inr (.inr ⟨show 4 < 6 by decide,show 6 % 2 = 0 by decide,.inl (show 2*3 = 6 by decide)⟩)⟩
  simp [moveRow,Increasing,List.pairwise_cons]; omega

/-! ## Only the last row can be new -/

/-- **All rows but the last stay.** On a path of unary calls from `C ++ [r]`, `C` stable, the rows of `C` stay in place unless the path goes through `C`. -/
theorem rows_stay {C Q : Pat} {r : Row × ℕ} (s : Stable C) (h : Relation.ReflTransGen Unary (C++[r]) Q) :
    C <+: Q ∨ (Relation.ReflTransGen Unary (C++[r]) C ∧ Relation.ReflTransGen Unary C Q) := by
  induction h with
  | refl => exact .inl (List.prefix_append ..)
  | @tail Q Q' h u ih =>
    rcases ih with p|⟨x,y⟩
    · by_cases e : C = Q
      · subst e; exact .inr ⟨h,.single u⟩
      have d : C <+: Q.dropLast := by
        obtain ⟨t,rfl⟩ := p
        have ht : t ≠ [] := fun q => e (by simp [q])
        rw [← List.dropLast_append_getLast ht,← List.append_assoc,List.dropLast_concat]
        exact List.prefix_append ..
      rcases u with ⟨_,rfl⟩|⟨_,m⟩|⟨_,rfl⟩
      · exact .inl d
      · exact .inl (M_extends d s m)
      · exact .inl d
    · exact .inr ⟨x,y.tail u⟩

theorem optMap_len {α β : Type} (f : α → Option β) : ∀ {l : List α} {m : List β}, optMap f l = some m → m.length = l.length
  | [], _, h => by rw [optMap] at h; cases h; rfl
  | x::l, m, h => by
    rw [optMap] at h
    split at h
    · next y ys _ e => cases h; simp [optMap_len f e]
    · cases h

/-- **One call at most doubles.** -/
theorem call_half {C Q : Pat} {r : Row × ℕ} (v : Valid (C++[r])) (h : copied (C++[r]) = some Q) : Q.length ≤ 2*C.length := by
  have w : RowAt (C.length+1) r := by
    have := v.rows C.length (by simp)
    simpa using this
  have c := cuts w
  obtain ⟨t,l⟩ := r
  have := v.base_len
  unfold copied at h
  split at h
  · cases h
  rw [List.getLast?_concat] at h
  change (if t.length < l+2 ∨ fromEnd t (l+2) < 1 then none else _) = _ at h
  split at h
  · cases h
  obtain ⟨W,hW,rfl⟩ := Option.map_eq_some_iff.mp h
  have q := optMap_len _ hW
  rw [List.dropLast_concat,List.length_append,q,List.length_take]
  have a : cutHi (t,l) ≤ C.length+1 := c.2
  change min (cutHi (t,l)-cutLo (t,l)) _ |> (C.length + · ≤ _)
  have b : 1 ≤ cutLo (t,l) := by
    change 1 ≤ fromEnd t (l+2); omega
  omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
