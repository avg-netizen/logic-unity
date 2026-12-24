import LogicUnity.CrossRepo.RoadClosureIHead

/-!
# Cuts cofinal below S: a changed row is one row with a single high point, the same for all late copies

This does not decide `S = K`, and it does not make this case smaller. `eq_iff_heads_kept` is the form of
`RoadClosureIHead.eq_iff_core_heads_kept` for every positive core S, with or without a last cut: only heads
that are positive cores, or have S as second next positive stage, are to be tested, besides the rows with
all points from S on (they are part of `Late`).

Suppose that cuts are cofinal below S. Call a row `ys ++ [S]` *broken* if it is false but `ys ++ [y]` is
true for y arbitrarily late below S. For g late enough, the rows over F that change under `low g` are
exactly the rows `ys ++ [y]` with S ≤ y and `ys ++ [S]` broken (`changed_iff_broken`). So all late copies
change the same rows (`late_same`), always from false to true (`changed_gains`). `S < K` holds iff there is a broken row
(`gap_iff_broken`), and this is the known obstruction, the matrix of replies (`interior_iff_broken`).
The head of a broken row escapes at S, and is a positive core below `stageJump`, or no positive core and
then S is its second next positive stage and it lies above all cuts below S that are positive cores
(`Broken.head`, from Gemini's `escapeAt_head_dichotomy`).

Used: `changed_head`, `changes` (ours, `RoadClosureIHead`); `CutLimit.signed_stage`, `CutLimit.matrix_iff`
(ours); `escapeAt_head_dichotomy` (Gemini).
-/

namespace LogicUnity.CrossRepo.RoadClosureICofinal

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreReachMaxAndMinimalScreen
open GeminiClosureIPosCoreLastCut RoadClosureIHead

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg

/-- **Every positive core S.** S = K iff for every finite F there are, arbitrarily late, signed copies of
its points from S on that keep all rows over F whose head is a positive core below S or has S as second
next positive stage. -/
theorem eq_iff_heads_kept (c : PosCoreI S) :
    S = K ↔ ∀ F : Finset Ω, ∀ t < S, ∃ g, Late reg F t g ∧
      ∀ xs l p, (∀ x ∈ xs, x ∈ F) → xs.head? = some p → p < S →
        (PosCoreI p ∨ posNext (posNext p) = S) →
        (Fact xs l ↔ Fact (xs.map (low reg g)) l) := by
  classical
  constructor
  · intro e F t ht
    obtain ⟨f,k,b⟩ := (stageOneI_eq_leastCoreI_iff reg).mp e (insert t F)
    have im (x) (i : x ∈ F) : x ∈ insert t F := Finset.mem_insert_of_mem i
    have tm := Finset.mem_insert_self t F
    refine ⟨f,⟨copy_mono_subset (copy_param k (botI_le reg _))
      ((Finset.filter_subset _ _).trans (Finset.subset_insert _ _)),fun y i l =>
        ⟨(k.2.1 t tm ht).symm.trans_lt (k.1 t tm y (im y i) (ht.trans_le l)),b y (im y i)⟩⟩,?_⟩
    intro xs l p mem _ _ _
    have : xs.map (low reg f) = xs.map f := List.map_congr_left fun x i => by
      unfold low
      split_ifs with u
      · exact (k.2.1 x (im x (mem x i)) u).symm
      · rfl
    rw [this]
    exact k.2.2 xs l fun x i => im x (mem x i)
  · intro h
    refine (stageOneI_eq_leastCoreI_iff reg).mpr fun F => ?_
    by_contra! no
    obtain ⟨t,u,v⟩ := changed_head reg c F
    obtain ⟨g,q,r⟩ := h F t u
    obtain ⟨m,k⟩ := v g q
    obtain ⟨xs,l,mem,ch⟩ := changes reg no q m
    obtain ⟨p,z,w⟩ := k xs l mem ch
    exact ch (r xs l p mem z.head z.below w)

/-- `ys ++ [S]` is false, but `ys ++ [y]` is true for y arbitrarily late below S. -/
def Broken (ys : List Ω) (l : ℕ) : Prop := Recurs S ys l ∧ ¬Fact (ys ++ [S]) l

/-- Below a cut limit a recurrent row is true at every height from a cut above its points on. -/
theorem recurs_all {ys : List Ω} {l : ℕ} {q y : Ω} (C : Cut q) (lo : ∀ x ∈ ys, x < q)
    (r : Recurs S ys l) (qy : q ≤ y) (yS : y < S) : Fact (ys ++ [y]) l := by
  obtain ⟨z,_,h,t⟩ := r.above yS
  exact Cut.descend reg C qy h.le lo t

/-- **Which rows change.** For g late enough, a row over F changes its sign under `low g` iff it is
`ys ++ [y]` with S ≤ y and `ys ++ [S]` broken. The right side does not mention g. -/
theorem changed_iff_broken (v : CutLimit S) (F : Finset Ω) : ∃ t < S, ∀ g, Late reg F t g →
    ∀ xs l, (∀ x ∈ xs, x ∈ F) → (¬(Fact xs l ↔ Fact (xs.map (low reg g)) l) ↔
      ∃ ys y, xs = ys ++ [y] ∧ S ≤ y ∧ Broken reg ys l) := by
  classical
  have c : PosCoreI S := v.positive reg (signed_stage_cofinal reg)
  obtain ⟨t0,t0S,H⟩ := changed_head reg c F
  obtain ⟨q,qS,qF,C⟩ := v (F.filter (· < S)) fun x i => (Finset.mem_filter.mp i).2
  have ex (r : List Ω × ℕ) : ∃ t < S, ¬Recurs S r.1 r.2 → ∀ y, t < y → y < S → ¬Fact (r.1 ++ [y]) r.2 := by
    by_cases h : Recurs S r.1 r.2
    · exact ⟨q,qS,fun n => (n h).elim⟩
    · obtain ⟨b,i,j⟩ := absent qS h
      exact ⟨b,i,fun _ => j⟩
  choose b bS hb using ex
  let T := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  let M := insert t0 (insert q (T.image b))
  have ne : M.Nonempty := Finset.insert_nonempty _ _
  have top : M.max' ne < S := by
    refine (Finset.max'_lt_iff M ne).mpr fun x i => ?_
    rcases Finset.mem_insert.mp i with rfl | i
    · exact t0S
    rcases Finset.mem_insert.mp i with rfl | i
    · exact qS
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp i
    exact bS r
  have t0M : t0 ≤ M.max' ne := M.le_max' _ (Finset.mem_insert_self _ _)
  have qM : q ≤ M.max' ne := M.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  refine ⟨M.max' ne,top,fun g h xs l mem => ?_⟩
  have h0 : Late reg F t0 g := ⟨h.1,fun y i j => ⟨t0M.trans_lt (h.2 y i j).1,(h.2 y i j).2⟩⟩
  have fix (x) (j : x < S) : low reg g x = x := if_pos j
  have hi (x) (j : S ≤ x) : low reg g x = g x := if_neg j.not_gt
  have im (ys : List Ω) (y : Ω) (lo : ∀ x ∈ ys, x < S) (j : S ≤ y) :
      (ys ++ [y]).map (low reg g) = ys ++ [g y] := by
    rw [List.map_append,List.map_singleton,hi y j,
      (List.map_congr_left (g := id) fun x i => fix x (lo x i)).trans (List.map_id _)]
  have atS (ys : List Ω) (y : Ω) (lo : ∀ x ∈ ys, x < S) (j : S ≤ y) :
      Fact (ys ++ [y]) l ↔ Fact (ys ++ [S]) l :=
    cut_interval v.cut ⟨j,Local.of_covers c⟩ le_rfl j lo
  constructor
  · intro ch
    obtain ⟨_,k⟩ := H g h0
    obtain ⟨p,z,_⟩ := k xs l mem ch
    have pm : p ∈ xs := List.mem_of_head? z.head
    have low1 : ∀ x ∈ xs.dropLast, x < S := by
      by_contra! e
      obtain ⟨x,i,j⟩ := e
      refine ch (iff_of_false (fun t => ?_) fun t => ?_)
      · exact (v.cut t z.len ⟨p,pm,z.below⟩ x i).not_ge j
      · have pq : p < q := qF p (Finset.mem_filter.mpr ⟨mem p pm,z.below⟩)
        have w := C t (by simpa using z.len)
          ⟨p,by simpa only [fix p z.below] using List.mem_map_of_mem (f := low reg g) pm,pq⟩ (g x)
          (by rw [← List.map_dropLast,← hi x j]; exact List.mem_map_of_mem i)
        exact w.not_gt (qM.trans_lt (h.2 x (mem x (List.dropLast_subset _ i)) j).1)
    have nn : xs ≠ [] := by rintro rfl; simp at pm
    have eq := List.dropLast_append_getLast nn
    have ym := List.getLast_mem nn
    have len := z.len
    have strict := z.strict
    have hl : xs.dropLast.length = xs.length - 1 := List.length_dropLast
    have yS : S ≤ xs.getLast nn := by
      by_contra! e
      obtain ⟨x,i,j⟩ := z.high
      rw [← eq] at i
      rcases List.mem_append.mp i with i | i
      · exact (low1 x i).not_ge j
      · rw [List.mem_singleton.mp i] at j
        exact e.not_ge j
    generalize xs.getLast nn = y at eq ym yS
    refine ⟨xs.dropLast,y,eq.symm,yS,?_⟩
    rw [← eq,im _ y low1 yS,atS _ y low1 yS] at ch
    by_cases r : Recurs S xs.dropLast l
    · exact ⟨r,fun a => ch (iff_of_true a (recurs_all reg C
        (fun x i => qF x (Finset.mem_filter.mpr ⟨mem x (List.dropLast_subset _ i),low1 x i⟩)) r
        (qM.trans (h.2 y (mem y ym) yS).1.le) (h.2 y (mem y ym) yS).2))⟩
    · refine (ch (iff_of_false (fun a => r (recurs c a)) ?_)).elim
      have card : xs.length ≤ F.card := by
        rw [← List.toFinset_card_of_nodup (strict.imp fun a => a.ne)]
        exact Finset.card_le_card fun x i => mem x (List.mem_toFinset.mp i)
      have m : (xs.dropLast,l) ∈ T := by
        exact Finset.mem_product.mpr ⟨sorted_test (strict.sublist (List.dropLast_sublist xs))
          fun x i => mem x (List.dropLast_subset _ i),Finset.mem_range.mpr
            (show l < F.card + 1 by omega)⟩
      have bM : b (xs.dropLast,l) ≤ M.max' ne := M.le_max' _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b m)))
      exact hb (xs.dropLast,l) r (g y) (bM.trans_lt (h.2 y (mem y ym) yS).1) (h.2 y (mem y ym) yS).2
  · rintro ⟨ys,y,rfl,yS,r,n⟩ e
    have lo := r.below
    have yF := mem y (by simp)
    rw [im ys y lo yS,atS ys y lo yS] at e
    exact n (e.mpr (recurs_all reg C (fun x i => qF x (Finset.mem_filter.mpr
      ⟨mem x (List.mem_append_left _ i),lo x i⟩)) r (qM.trans (h.2 y yF yS).1.le) (h.2 y yF yS).2))

/-- A changed row goes from false to true. -/
theorem changed_gains (v : CutLimit S) (F : Finset Ω) : ∃ t < S, ∀ g, Late reg F t g →
    ∀ xs l, (∀ x ∈ xs, x ∈ F) → ¬(Fact xs l ↔ Fact (xs.map (low reg g)) l) →
      ¬Fact xs l ∧ Fact (xs.map (low reg g)) l := by
  obtain ⟨t,u,h⟩ := changed_iff_broken reg v F
  refine ⟨t,u,fun g i xs l m n => ?_⟩
  obtain ⟨ys,y,rfl,yS,b⟩ := (h g i xs l m).mp n
  have f : ¬Fact (ys ++ [y]) l := fun a => b.2 ((cut_interval v.cut ⟨yS,Local.of_covers
    (v.positive reg (signed_stage_cofinal reg))⟩ le_rfl yS b.1.below).mp a)
  exact ⟨f,of_not_not fun a => n (iff_of_false f a)⟩

/-- **All late copies change the same rows.** For a last cut this is not proved; there, if S < K, one fixed
row changes under copies arbitrarily late below S (`GeminiClosureILastCutHeads.posCore_lastCut_changed_row`). -/
theorem late_same (v : CutLimit S) (F : Finset Ω) : ∃ t < S, ∀ g g', Late reg F t g → Late reg F t g' →
    ∀ xs l, (∀ x ∈ xs, x ∈ F) → ((Fact xs l ↔ Fact (xs.map (low reg g)) l) ↔
      (Fact xs l ↔ Fact (xs.map (low reg g')) l)) := by
  obtain ⟨t,u,h⟩ := changed_iff_broken reg v F
  exact ⟨t,u,fun g g' i j xs l m => not_iff_not.mp ((h g i xs l m).trans (h g' j xs l m).symm)⟩

/-- **The head of a broken row** (the alternatives are Gemini's). -/
theorem Broken.head {ys : List Ω} {l : ℕ} (b : Broken reg ys l) (v : CutLimit S) :
    ∃ p, ys.head? = some p ∧ p < S ∧ EscapeAt S p ∧
      ((PosCoreI p ∧ p < stageJump reg) ∨
        (¬PosCoreI p ∧ posNext (posNext p) = S ∧ stageJump reg ≤ posNext p ∧
          (∀ c < S, PosCoreI c → c < posNext p) ∧ ∀ c < S, Cut c → PosCoreI c → c < p)) := by
  cases ys with
  | nil => exact (b.2 ((fact_iff_shape_of_len_lt (by simp)).mpr b.1.shape)).elim
  | cons p ys =>
    have pS := b.1.below p List.mem_cons_self
    have e : EscapeAt S p := (escape_iff (v.positive reg (signed_stage_cofinal reg)) pS).mpr
      fun h => b.2 (h _ l rfl b.1)
    exact ⟨p,rfl,pS,e,escapeAt_head_dichotomy reg v pS e⟩

/-- **S < K iff there is a broken row**, if cuts are cofinal below S. -/
theorem gap_iff_broken (v : CutLimit S) : S < K ↔ ∃ ys l, Broken reg ys l := by
  constructor
  · intro n
    by_contra! e
    refine n.ne ((v.signed_stage reg).mpr fun p pS i => ?_)
    exact (escape_iff (v.positive reg (signed_stage_cofinal reg)) pS).mp i
      fun xs l _ r => of_not_not fun a => e xs l ⟨r,a⟩
  · rintro ⟨ys,l,b⟩
    refine (stageOneI_le_leastCoreI reg).lt_of_ne fun e => ?_
    obtain ⟨p,_,pS,i,_⟩ := b.head reg v
    exact (v.signed_stage reg).mp e p pS i

/-- **The matrix of replies is the same obstruction.** -/
theorem interior_iff_broken : InteriorObstruction reg ↔ CutLimit S ∧ ∃ ys l, Broken reg ys l := by
  constructor
  · rintro ⟨p,xs,l,x,q,b,Y,B,m⟩
    have v : CutLimit S := m.test.cofinal.limit reg m.test.room
    exact ⟨v,(gap_iff_broken reg v).mp (m.gap reg)⟩
  · rintro ⟨v,b⟩
    obtain ⟨p,xs,l,x,w⟩ := (v.matrix_iff reg).mp ((gap_iff_broken reg v).mpr b)
    obtain ⟨q,_,b,Y,B,m⟩ := w _ (botI_lt_stageOneI reg)
    exact ⟨p,xs,l,x,q,b,Y,B,m⟩

/-- **Every late copy, not only some.** If cuts are cofinal below S, then S = K iff for every finite F every
late enough signed copy of its points from S on keeps all rows over F, the points below S held fixed. -/
theorem eq_iff_every_late_copy (v : CutLimit S) :
    S = K ↔ ∀ F : Finset Ω, ∃ t < S, ∀ g, Late reg F t g → ∀ xs l, (∀ x ∈ xs, x ∈ F) →
      (Fact xs l ↔ Fact (xs.map (low reg g)) l) := by
  constructor
  · intro e F
    obtain ⟨t,u,h⟩ := changed_iff_broken reg v F
    refine ⟨t,u,fun g i xs l m => of_not_not fun n => ?_⟩
    obtain ⟨ys,_,_,_,b⟩ := (h g i xs l m).mp n
    exact ((gap_iff_broken reg v).mpr ⟨ys,l,b⟩).ne e
  · intro h
    refine (eq_iff_heads_kept reg (v.positive reg (signed_stage_cofinal reg))).mpr fun F t tS => ?_
    obtain ⟨t',u,k⟩ := h F
    obtain ⟨g,i⟩ := late_exists reg F (max_lt tS u)
    have j (r) (a : r ≤ max t t') : Late reg F r g :=
      ⟨i.1,fun y m n => ⟨a.trans_lt (i.2 y m n).1,(i.2 y m n).2⟩⟩
    exact ⟨g,j t (le_max_left _ _),fun xs l _ m _ _ _ => k g (j t' (le_max_right _ _)) xs l m⟩

#print axioms eq_iff_heads_kept
#print axioms changed_iff_broken
#print axioms changed_gains
#print axioms late_same
#print axioms Broken.head
#print axioms gap_iff_broken
#print axioms interior_iff_broken
#print axioms eq_iff_every_late_copy

end LogicUnity.CrossRepo.RoadClosureICofinal
