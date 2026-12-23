import LogicUnity.CrossRepo.RoadCrossRootOpsCountStay
/-!
# CROSS-ROOT: beginnings that are not stable

* `completed H`: `H` with all its suitable rows completed, as a transient call does it. `completed_valid`, **`completed_stable`**.
* **`fold_split`**, `M_begin`: a transient call of a longer tape completes the first rows `H` by themselves: the target begins with `completed H`.
* **`kept_or`**: so after one unary call a longer tape over `H` begins with `H` or with `completed H`. **`forms`**: the same along every chain of unary calls, as long as the
  tapes that make a call are longer than both. There are only these two forms.
* **`holds_out`**: if `H` passes the test `holds`, no tape that begins with `H` is in `OrdA`. `holds` asks the conditions of `stays` for `H` without stability, and
  `stays` for `completed H` in its place.

Membership only; nothing on ranks. The test is sufficient; it is not claimed that it is necessary.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open Joint (JointInput)
open RawBLPWellFormed RawCompletionPrefix
namespace Count
open Wide (OrdA)
variable {P Q H U D X Y : Pat} {n k i : ℕ}

/-! ## Completion of the first rows -/

/-- All suitable rows of `H` completed, from the last to the first. -/
def completed (H : Pat) : Pat :=
  ((List.range H.length).reverse.filter fun j => suitable (H.getD j ([],0)).1).foldl (fun X j => fullcomp X (j+1)) H

theorem completed_valid (v : Valid H) : Valid (completed H) := by
  refine complete_list (Q:=H) v _ (List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse) ?_
  intro j hj
  have mem := List.mem_filter.mp hj
  have bound := List.mem_range.mp (List.mem_reverse.mp mem.1)
  exact ⟨bound,bound,rfl,by simpa only [List.getD_eq_getElem _ _ bound] using mem.2⟩

/-- **The completed form is stable.** -/
theorem completed_stable (v : Valid H) : Stable (completed H) :=
  RawStableSweep.to_stable (completed_valid v) (RawStableSweep.sweep_ready H H.length v le_rfl rfl fun _ ge lt => (Nat.not_lt_of_ge ge lt).elim)

theorem comp_append (Y D : Pat) (l : i < Y.length) (T : List ℕ) : ∃ D', comp (Y++D) (i+1) T = comp Y (i+1) T ++ D' := by
  unfold comp
  dsimp only
  split
  · exact ⟨D,rfl⟩
  · rw [Nat.add_sub_cancel,List.getElem?_append_left l,List.getElem?_eq_getElem l]
    dsimp only
    rw [List.take_append_of_le_length l.le,List.drop_append_of_le_length (by omega : i+1 ≤ Y.length),List.map_append]
    exact ⟨_,(List.append_assoc ..).symm⟩

/-- **Completing a row of `Y` does not look at the rows behind `Y`.** -/
theorem fullcomp_append (v : Valid Y) (D : Pat) (l : i < Y.length) (s : suitable Y[i].1 = true) :
    ∃ D', fullcomp (Y++D) (i+1) = fullcomp Y (i+1) ++ D' := by
  have b : RawBLPWellFormed.gapHi Y[i] ≤ Y.length := by have := (gap_bounds (v.rows i l) s).2.1; omega
  have e := inserted_prefix v (List.prefix_append Y D) (l:=RawBLPWellFormed.gapLo Y[i]) b
  have f : ∀ Z : Pat, Z[i]? = some Y[i] → fullcomp Z (i+1) = comp Z (i+1) (inserted Z (RawBLPWellFormed.gapLo Y[i]) (RawBLPWellFormed.gapHi Y[i])) := fun Z z => by
    unfold fullcomp
    rw [Nat.add_sub_cancel,z]
    rfl
  rw [f _ (by rw [List.getElem?_append_left l,List.getElem?_eq_getElem l]),f _ (List.getElem?_eq_getElem l),← e]
  exact comp_append Y D l _

/-- The rows of `H`, one after the other. -/
theorem fold_append : ∀ (is : List ℕ) {Y : Pat}, Valid Y → List.Pairwise (·>·) is → (∀ j ∈ is, ∃ l : j < Y.length, ∃ g : j < H.length, Y[j] = H[j] ∧ suitable H[j].1 = true) →
    ∀ D, ∃ D', is.foldl (fun X j => fullcomp X (j+1)) (Y++D) = is.foldl (fun X j => fullcomp X (j+1)) Y ++ D'
  | [], _, _, _, _, D => ⟨D,rfl⟩
  | j::is, Y, v, o, h, D => by
    obtain ⟨l,g,e,s⟩ := h j (List.mem_cons_self ..)
    have s : suitable Y[j].1 = true := by rw [e]; exact s
    obtain ⟨D1,e1⟩ := fullcomp_append v D l s
    obtain ⟨v',pre,len⟩ := fullcomp_post v l s
    rw [List.foldl_cons,List.foldl_cons,e1]
    refine fold_append is v' (List.pairwise_cons.mp o).2 (fun m hm => ?_) D1
    obtain ⟨l',g',e',s'⟩ := h m (List.mem_cons_of_mem _ hm)
    have less := (List.pairwise_cons.mp o).1 m hm
    have lt : m < (Y.take j).length := by rw [List.length_take]; omega
    have q := pre.getElem lt
    rw [List.getElem_take] at q
    exact ⟨l'.trans_le len,g',q.symm.trans e',s'⟩

theorem fold_late : ∀ (is : List ℕ) {X : Pat}, (∀ j ∈ is, H.length ≤ j) → H <+: X → H <+: is.foldl (fun X j => fullcomp X (j+1)) X
  | [], _, _, p => p
  | j::is, X, h, p => by
    refine fold_late is (fun m hm => h m (List.mem_cons_of_mem _ hm)) ?_
    have l := h j (List.mem_cons_self ..)
    refine (List.prefix_take_iff.mpr ⟨p,l⟩).trans (RawStablePrefixAccess.fullcomp_keeps_before X j)

/-- **Completing all rows of `H ++ D` completes `H` by itself.** -/
theorem fold_split (v : Valid H) (D : Pat) : completed H <+: completed (H++D) := by
  have r : List.range (H++D).length = List.range H.length ++ (List.range D.length).map (H.length + ·) := by
    rw [List.length_append,List.range_add]
  unfold completed
  rw [r,List.reverse_append,List.filter_append,List.foldl_append]
  have late := fold_late (H:=H) (((List.range D.length).map (H.length + ·)).reverse.filter fun j => suitable ((H++D).getD j ([],0)).1) (X:=H++D)
    (fun j hj => by
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_filter.mp hj).1)
      omega) (List.prefix_append ..)
  obtain ⟨E,e⟩ := late
  rw [← e]
  have same : ((List.range H.length).reverse.filter fun j => suitable ((H++D).getD j ([],0)).1) = (List.range H.length).reverse.filter fun j => suitable (H.getD j ([],0)).1 := by
    refine List.filter_congr fun j hj => ?_
    have l := List.mem_range.mp (List.mem_reverse.mp hj)
    rw [List.getD_append _ _ _ _ l]
  rw [same]
  obtain ⟨D',q⟩ := fold_append (H:=H) ((List.range H.length).reverse.filter fun j => suitable (H.getD j ([],0)).1) v
    (List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse) (fun j hj => by
      have mem := List.mem_filter.mp hj
      have l := List.mem_range.mp (List.mem_reverse.mp mem.1)
      exact ⟨l,l,rfl,by simpa only [List.getD_eq_getElem _ _ l] using mem.2⟩) E
  rw [q]
  exact List.prefix_append ..

/-! ## Calls -/

/-- **A transient call of a longer tape leads to a tape that begins with `completed H`.** -/
theorem M_begin (v : Valid H) (pre : H <+: P) (l : H.length < P.length) (m : M P = some Q) : completed H <+: Q := by
  have d : H <+: P.dropLast := List.prefix_of_prefix_length_le pre (List.dropLast_prefix P) (by rw [List.length_dropLast]; omega)
  unfold M at m
  obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp m
  obtain ⟨D,rfl⟩ := d.trans (RawPersistentPrefix.copied_preserves cp)
  exact fold_split v D

/-- **One unary call of a longer tape**: the first rows are still `H`, or they are now `completed H`. -/
theorem kept_or (v : Valid H) (pre : H <+: P) (l : H.length < P.length) (w : Unary P Q) : H <+: Q ∨ completed H <+: Q := by
  have d : H <+: P.dropLast := List.prefix_of_prefix_length_le pre (List.dropLast_prefix P) (by rw [List.length_dropLast]; omega)
  rcases w with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
  · exact .inl (e ▸ d)
  · exact .inr (M_begin v pre l e)
  · exact .inl (e ▸ d)

/-- **Only two forms.** Along a chain of unary calls whose callers are longer than `H` and `completed H`, every tape begins with one of the two. -/
theorem forms (v : Valid H) (pre : H <+: P)
    (w : Relation.ReflTransGen (fun A B => Unary A B ∧ H.length < A.length ∧ (completed H).length < A.length) P Q) : H <+: Q ∨ completed H <+: Q := by
  induction w with
  | refl => exact .inl pre
  | tail _ s ih =>
    rcases ih with ih|ih
    · exact kept_or v ih s.2.1 s.1
    · exact .inr (kept (completed_stable v) ih s.2.2 s.1)

/-! ## The test -/

/-- **The wider test**: the conditions of `stays`, but `H` need not be stable if `completed H` passes `stays`. -/
def holds (k : ℕ) : ℕ → Pat → Bool
  | 0, _ => false
  | n+1, H => (OmegaLinedSeeds.patternSyntax H && (stableOK H || stays k n (completed H)) && decide (3 ≤ H.length)) &&
      !(decide (H.take 3 = stem) && (H.drop 3).all formOK) && decide (askB leafAS k H = some false) &&
      (List.range H.length).all fun c => !cutAtB H c || (decide (askB leafAS k (H.take c) = some false) || holds k n (base ++ unLift (c-2) (H.drop c)))

/-- **A beginning that passes the wider test keeps every longer tape outside `OrdA`.** -/
theorem holds_out : ∀ (n : ℕ) {H : Pat}, holds k n H = true → ∀ {P : Pat}, H <+: P → ¬ OrdA P
  | 0, _, h, _, _ => by cases h
  | n+1, H, h, P, pre => by
    have ih := @holds_out n
    rw [holds,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨v,s⟩,l3⟩,ns⟩,no⟩,cuts⟩ := h
    have v := valid_iff_syntax.mpr v
    have s : ∀ {Q : Pat}, completed H <+: Q → Stable H ∨ ¬ OrdA Q := fun {Q} pr => by
      rcases Bool.or_eq_true_iff.mp s with s|s
      · exact .inl ((stableOK_iff v).mp s)
      · exact .inr (stays_out n s pr)
    have l3 := of_decide_eq_true l3
    have no : ¬ OrdA H := inA_no (of_decide_eq_true no)
    have ns : ¬ (stem <+: H ∧ Linked (H.drop 3)) := by
      rintro ⟨a,b⟩
      have e : H.take 3 = stem := (List.prefix_iff_eq_take.mp a).symm
      have f : (H.drop 3).all formOK = true := List.all_eq_true.mpr fun r m => formOK_iff.mpr (b r m)
      rw [e,f] at ns
      simp at ns
    have cuts := List.all_eq_true.mp cuts
    have leaf : ∀ {P : Pat}, Valid P → Kind P → H <+: P → False := fun v' q pre => by
      rcases OrdA.begin v' q pre v with a|a|a
      · exact no a
      · omega
      · exact ns a
    intro o
    induction o with
    | mixed r => exact leaf (JointInput.mixed (K:=Wide.WideA) r).valid (leaf_kind.1 r) pre
    | path r => exact leaf (JointInput.path (K:=Wide.WideA) r).valid (.inr (.inl ⟨_,r⟩)) pre
    | pure v' q => exact leaf v' (leaf_kind.2.1 v' q) pre
    | block p => exact leaf (JointInput.block (K:=Wide.WideA) p).valid (leaf_kind (P:=[]).2.2.1 p) pre
    | extra v' q => exact leaf v' (leaf_kind.2.2.2 q) pre
    | @add U D u w sU iD iu iw =>
      by_cases l : H.length ≤ U.length
      · exact iu (List.prefix_of_prefix_length_le pre (List.prefix_append ..) l)
      have l := not_le.mp l
      have two := u.valid.base_len
      have eU : H.take U.length = U := by
        have q : U <+: H := List.prefix_of_prefix_length_le (List.prefix_append ..) pre l.le
        exact (List.prefix_iff_eq_take.mp q).symm
      have eD : H.drop U.length = Lift (U.length-2) (D.take (H.length-U.length)) := by
        refine (congrArg (List.drop U.length) (List.prefix_iff_eq_take.mp pre)).trans ?_
        rw [List.drop_take]
        unfold inflate Lift
        rw [List.drop_left,List.map_take]
      by_cases c : U.length = 2
      · have b : U = base := (u.valid.starts.eq_of_length (by rw [c]; rfl)).symm
        refine iw ?_
        subst b
        have z : Lift 0 D = D := by
          have := unLift_lift 0 D
          have e : ∀ X : Pat, unLift 0 X = X := fun X => by
            unfold unLift
            refine (List.map_congr_left fun r _ => ?_).trans (List.map_id X)
            simp [mapRow]
          rwa [e] at this
        have g : inflate base D = base ++ D := congrArg (base ++ ·) z
        exact g ▸ pre
      · have t := cuts U.length (List.mem_range.mpr l)
        have pD : D.take (H.length-U.length) <+: D := List.take_prefix ..
        have at' : cutAtB H U.length = true := by
          unfold cutAtB
          rw [eU,eD,unLift_lift,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
          refine ⟨⟨by omega,?_⟩,(stableOK_iff u.valid).mpr sU,isolatedOK_iff.mpr fun r m => iD r (pD.subset m)⟩
          conv_lhs => rw [← List.take_append_drop U.length H,eU,eD]
          rfl
        rw [at',eU,eD,unLift_lift,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at t
        rcases t with t|t
        · exact inA_no t u
        · exact ih t ((List.prefix_append_right_inj base).mpr pD) w
    | @times D u sD iD l iu =>
      rcases pre.length_le.lt_or_eq with lt|eq
      · refine iu (List.prefix_of_prefix_length_le pre (List.prefix_append ..) ?_)
        have : (omegaPointer D).length = (base++D).length+1 := by simp [omegaPointer]; omega
        omega
      · exact no (pre.eq_of_length eq ▸ .times u sD iD l)
    | @back P Q q v' w iq =>
      rcases pre.length_le.lt_or_eq with lt|eq
      · rcases kept_or v pre lt w with e|e
        · exact iq e
        · rcases s e with s|s
          · exact iq (kept s pre lt w)
          · exact s q
      · exact no (pre.eq_of_length eq ▸ .back q v' w)

theorem holds_take (m : ℕ) (h : holds k n (P.take m) = true) : ¬ OrdA P := holds_out n h (List.take_prefix m P)

end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
