import LogicUnity.CrossRepo.RoadClosureICore

/-!
# Class I: a failure of `S = K` always shows at a head that is a positive core in [a, S)

This does not decide `S = K`. Let S be a positive core, F finite, and g a signed copy of the points of F
from S on, late below S. Let `low g` be the identity below S and g from S on. A row over F whose sign
changes under `low g` has its head below S, and the head is a positive core, or a point from which S is
two positive stages away (`changed_head`). In class I (`stageJump` = S) only the first is possible.
Hence with a last cut a, `S = K` holds iff for every finite F from a on and every t < S some signed copy g
of the points of F from S on, to places between t and S, keeps under `low g` the sign of all rows over F
whose head is a positive core below S (`eq_iff_core_heads_kept`); and if S < K, one row over the
failing F, with head a positive core in [a, S), changes for copies g arbitrarily late (`core_head_row`).

Used directly: `core_of_reach_core`, `bound_strictly_before_core`, `global_reach_iff`, `fact_head_reach`
(Dot); `stageJump` with `stageJump_eq_stageOneI_iff`, `posCoreI_stageOneI_iff_forall_posNext_le`,
`classI_leastFailParam_purely_negative` (Gemini; the last one only in `core_head_row`); and `last_cut_row`
of `RoadClosureICore`. The proof of `terminal_stable` is that of a private lemma in
`GeminiClosureIPosCoreLastCut`.
-/

namespace LogicUnity.CrossRepo.RoadClosureIHead

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreReachMaxAndMinimalScreen
open GeminiClosureIPosCoreLastCut DotIClosureRelativeReach

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg

/-- The identity below S, g from S on. -/
noncomputable def low (g : Ω → Ω) (x : Ω) : Ω := if x < S then x else g x

/-- g is a signed copy of the points of F from S on, into the points between t and S. -/
def Late (F : Finset Ω) (t : Ω) (g : Ω → Ω) : Prop :=
  Copy O (F.filter (S ≤ ·)) g ∧ ∀ y ∈ F, S ≤ y → t < g y ∧ g y < S

theorem late_exists (F : Finset Ω) {t : Ω} (h : t < S) : ∃ g, Late reg F t g := by
  obtain ⟨g,c,b⟩ := signed_stage_cofinal reg (F.filter (S ≤ ·))
    (fun _ i => (Finset.mem_filter.mp i).2) t h
  exact ⟨g,c,fun y i j => b y (Finset.mem_filter.mpr ⟨i,j⟩)⟩

theorem countable_below {p : Ω} (h : p < S) : (Set.Iio p).Countable :=
  ((next_spec reg (Iio_botI_countable reg)).2.2.1).mono fun _ i => lt_trans i h

include reg in
theorem terminal_stable {p q r : Ω} {W : List Ω} {l : ℕ}
    (cp : (Set.Iio p).Countable) (hnp : ¬PosCoreI p) (hd : W.head? = some p) (hlen : l + 1 ≤ W.length)
    (hq : posNext (posNext p) ≤ q) (hr : posNext (posNext p) ≤ r) :
    Fact (W ++ [q]) l ↔ Fact (W ++ [r]) l := by
  have hp_lt : p < posNext p :=
    (posNext_spec reg cp).1.lt_of_ne fun e => hnp ((posNext_eq_iff reg cp).mp e.symm)
  have base := (posNext_spec reg (posNext_spec reg cp).2.2.2).2.1
  have safe : Safe p (posNext p) := safe_next reg cp le_rfl hp_lt
  have bound {u : Ω} (hu : Fact (W ++ [u]) l) : ∀ x ∈ W, x < posNext p := by
    obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp hd
    have b := below_all reg cp hu (by simp at hlen ⊢; omega) le_rfl hp_lt
    simpa only [List.dropLast_concat] using b
  exact ⟨fun hu => ImageCoreBlocks.change (posCovers_mono_right hr base)
      (posCovers_mono_right hq base) safe hd (bound hu) hu,
    fun hu => ImageCoreBlocks.change (posCovers_mono_right hq base)
      (posCovers_mono_right hr base) safe hd (bound hu) hu⟩

/-- Rows with a fixed head p that is no positive core, S more than two positive stages away, keep their
sign when their points from S on move to late points below S. -/
theorem noncore_keeps (c : PosCoreI S) {p : Ω} (N : ¬PosCoreI p) (pS : p < S)
    (h2 : posNext (posNext p) < S) : ∃ t < S, ∀ (xs : List Ω) (l : ℕ) (f : Ω → Ω),
      xs.head? = some p → l + 2 ≤ xs.length → (∀ x ∈ xs, x < S → f x = x) →
      (∀ x ∈ xs, S ≤ x → t < f x) → (Fact xs l ↔ Fact (xs.map f) l) := by
  refine ⟨max (reachBound reg p) (posNext (posNext p)),
    max_lt (bound_strictly_before_core reg N pS c) h2,fun xs l f hd len fix late => ?_⟩
  have pm : p ∈ xs := List.mem_of_head? hd
  by_cases two : ∃ x ∈ xs.dropLast, S ≤ x
  · obtain ⟨x,i,j⟩ := two
    refine iff_of_false (fun t => ?_) (fun t => ?_)
    · have r := DotIClosureSignedSplice.fact_head_reach t len hd i
      exact N (core_of_reach_core (r.trim pS.le j) c)
    · have hd' : (xs.map f).head? = some p := by rw [List.head?_map,hd]; simp [fix p pm pS]
      have r := DotIClosureSignedSplice.fact_head_reach t (by simpa using len) hd'
        (z := f x) (by rw [← List.map_dropLast]; exact List.mem_map_of_mem i)
      exact ((global_reach_iff reg N).mp r).2.not_gt
        ((le_max_left _ _).trans_lt (late x (List.dropLast_subset _ i) j))
  push Not at two
  have ne : xs ≠ [] := by rintro rfl; simp at len
  have eq := List.dropLast_append_getLast ne
  have qm := List.getLast_mem ne
  generalize xs.getLast ne = q at eq qm
  have m : xs.dropLast.map f = xs.dropLast := (List.map_congr_left (g := id) fun x i =>
    fix x (List.dropLast_subset _ i) (two x i)).trans (List.map_id _)
  have im : xs.map f = xs.dropLast ++ [f q] := by
    conv_lhs => rw [← eq]
    rw [List.map_append,m,List.map_singleton]
  rcases lt_or_ge q S with k | k
  · rw [im,fix q qm k,eq]
  have hl : xs.dropLast.length = xs.length - 1 := List.length_dropLast
  have yhd : xs.dropLast.head? = some p := by
    have n : xs.dropLast ≠ [] := by intro z; rw [z,List.length_nil] at hl; omega
    rwa [← eq,List.head?_append_of_ne_nil _ n] at hd
  rw [im]
  conv_lhs => rw [← eq]
  exact terminal_stable reg (countable_below reg pS) N yhd (by omega) (h2.le.trans k)
    ((le_max_right _ _).trans (late q qm k).le)

/-- A row over F whose sign changes under `low g`, with its head located. -/
structure ChangedRow (F : Finset Ω) (g : Ω → Ω) (xs : List Ω) (l : ℕ) (p : Ω) : Prop where
  mem : ∀ x ∈ xs, x ∈ F
  strict : xs.Pairwise (· < ·)
  len : l + 2 ≤ xs.length
  high : ∃ x ∈ xs, S ≤ x
  head : xs.head? = some p
  below : p < S
  changed : ¬(Fact xs l ↔ Fact (xs.map (low reg g)) l)

theorem low_mono {F : Finset Ω} {t : Ω} {g : Ω → Ω} (b : ∀ x ∈ F, x < S → x ≤ t) (h : Late reg F t g) :
    ∀ x ∈ F, ∀ y ∈ F, x < y → low reg g x < low reg g y := by
  intro x i y j k
  unfold low
  split_ifs with u v v
  · exact k
  · exact (b x i u).trans_lt (h.2 y j (le_of_not_gt v)).1
  · exact (u (k.trans v)).elim
  · exact h.1.1 x (Finset.mem_filter.mpr ⟨i,le_of_not_gt u⟩) y
      (Finset.mem_filter.mpr ⟨j,le_of_not_gt v⟩) k

/-- **The head of a changed row.** For every g late enough, a row over F that changes its sign under
`low g` has a head below S that is a positive core or has S as second next positive stage. -/
theorem changed_head (c : PosCoreI S) (F : Finset Ω) : ∃ t < S, ∀ g, Late reg F t g →
    (∀ x ∈ F, ∀ y ∈ F, x < y → low reg g x < low reg g y) ∧
    ∀ xs l, (∀ x ∈ xs, x ∈ F) → ¬(Fact xs l ↔ Fact (xs.map (low reg g)) l) →
      ∃ p, ChangedRow reg F g xs l p ∧ (PosCoreI p ∨ posNext (posNext p) = S) := by
  classical
  have ex (p : Ω) : ∃ t < S, p < S → p ≤ t ∧ (¬PosCoreI p → posNext (posNext p) < S →
      ∀ (xs : List Ω) (l : ℕ) (f : Ω → Ω), xs.head? = some p → l + 2 ≤ xs.length →
      (∀ x ∈ xs, x < S → f x = x) → (∀ x ∈ xs, S ≤ x → t < f x) →
      (Fact xs l ↔ Fact (xs.map f) l)) := by
    by_cases pS : p < S
    · by_cases h : ¬PosCoreI p ∧ posNext (posNext p) < S
      · obtain ⟨t,u,v⟩ := noncore_keeps reg c h.1 pS h.2
        exact ⟨max p t,max_lt pS u,fun _ => ⟨le_max_left _ _,fun _ _ xs l f a b d e =>
          v xs l f a b d fun x i j => (le_max_right _ _).trans_lt (e x i j)⟩⟩
      · exact ⟨p,pS,fun _ => ⟨le_rfl,fun a b => (h ⟨a,b⟩).elim⟩⟩
    · exact ⟨O,botI_lt_stageOneI reg,fun a => (pS a).elim⟩
  choose t tS ht using ex
  let T := insert O (F.image t)
  have ne : T.Nonempty := Finset.insert_nonempty _ _
  have top : T.max' ne < S := by
    refine (Finset.max'_lt_iff T ne).mpr fun x i => ?_
    rcases Finset.mem_insert.mp i with rfl | i
    · exact botI_lt_stageOneI reg
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp i
      exact tS p
  have le (p) (i : p ∈ F) : t p ≤ T.max' ne :=
    T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t i))
  refine ⟨T.max' ne,top,fun g h => ?_⟩
  have mono := low_mono reg (fun x i j => ((ht x j).1).trans (le x i)) h
  refine ⟨mono,fun xs l mem ch => ?_⟩
  have shape : ShapedFacts.Shape xs l := by
    by_contra n
    exact ch (iff_of_false (fun a => n (fact_shape a))
      (fun a => n ((shape_map_iff_of_strictMonoOn mono mem).mpr (fact_shape a))))
  have len : l + 2 ≤ xs.length := by
    by_contra! s
    exact ch (iff_of_true ((fact_iff_shape_of_len_lt s).mpr shape)
      ((fact_iff_shape_of_len_lt (by simpa using s)).mpr
        ((shape_map_iff_of_strictMonoOn mono mem).mp shape)))
  have fix (x) (j : x < S) : low reg g x = x := if_pos j
  have hi (x) (j : S ≤ x) : low reg g x = g x := if_neg j.not_gt
  have high : ∃ x ∈ xs, S ≤ x := by
    by_contra! a
    rw [(List.map_congr_left (g := id) fun x i => fix x (a x i)).trans (List.map_id _)] at ch
    exact ch Iff.rfl
  cases xs with
  | nil => simp at len
  | cons p ys =>
    have pF := mem p List.mem_cons_self
    have pS : p < S := by
      by_contra! j
      have all (x) (i : x ∈ p :: ys) : S ≤ x := by
        rcases List.mem_cons.mp i with rfl | i
        · exact j
        · exact j.trans ((List.pairwise_cons.mp shape.1).1 x i).le
      rw [List.map_congr_left fun x i => hi x (all x i)] at ch
      exact ch (h.1.2.2 _ l fun x i => Finset.mem_filter.mpr ⟨mem x i,all x i⟩)
    refine ⟨p,⟨mem,shape.1,len,high,rfl,pS,ch⟩,?_⟩
    by_contra! n
    have le1 : posNext p ≤ S :=
      (posNext_spec reg (countable_below reg pS)).2.2.1 S (posCovers_mono_left pS.le c)
    have le2 : posNext (posNext p) ≤ S :=
      (posNext_spec reg (posNext_spec reg (countable_below reg pS)).2.2.2).2.2.1 S
        (posCovers_mono_left le1 c)
    exact ch ((ht p pS).2 n.1 (le2.lt_of_ne n.2) _ l _ rfl len (fun x _ j => fix x j)
      fun x i j => (le p pF).trans_lt (by rw [hi x j]; exact (h.2 x (mem x i) j).1))

/-- If F has no signed copy below S fixing its points below S, every late g changes a row. -/
theorem changes {F : Finset Ω} (no : ∀ f, Copy S F f → ∃ x ∈ F, S ≤ f x) {t : Ω} {g : Ω → Ω}
    (h : Late reg F t g) (mono : ∀ x ∈ F, ∀ y ∈ F, x < y → low reg g x < low reg g y) :
    ∃ xs l, (∀ x ∈ xs, x ∈ F) ∧ ¬(Fact xs l ↔ Fact (xs.map (low reg g)) l) := by
  by_contra! e
  obtain ⟨x,i,j⟩ := no (low reg g) ⟨mono,fun _ _ k => if_pos k,e⟩
  unfold low at j
  split_ifs at j with k
  · exact k.not_ge j
  · exact (h.2 x i (le_of_not_gt k)).2.not_ge j

/-- **Class I: core heads are forced.** If F has no signed copy below S fixing its points below S, then
every late enough g changes a row over F whose head is a positive core below S. -/
theorem core_head_changes (j : stageJump reg = S) {F : Finset Ω}
    (no : ∀ f, Copy S F f → ∃ x ∈ F, S ≤ f x) :
    ∃ t < S, ∀ g, Late reg F t g → ∃ xs l p, ChangedRow reg F g xs l p ∧ PosCoreI p := by
  have low2 := (stageJump_eq_stageOneI_iff reg).mp j
  have c : PosCoreI S :=
    (posCoreI_stageOneI_iff_forall_posNext_le reg).mpr fun z hz => (low2 z hz).le
  obtain ⟨t,u,v⟩ := changed_head reg c F
  refine ⟨t,u,fun g h => ?_⟩
  obtain ⟨m,k⟩ := v g h
  obtain ⟨xs,l,mem,ch⟩ := changes reg no h m
  obtain ⟨p,r,q⟩ := k xs l mem ch
  exact ⟨xs,l,p,r,q.resolve_right (low2 _ (low2 p r.below)).ne⟩

/-- **Class I with a last cut a: the exact criterion.** S = K iff for every finite F from a on there are,
arbitrarily late, signed copies of its points from S on that keep all rows over F with head a positive
core below S. -/
theorem eq_iff_core_heads_kept (j : stageJump reg = S) {a : Ω} (s : LastCut a S) :
    S = K ↔ ∀ F : Finset Ω, (∀ y ∈ F, a ≤ y) → ∀ t < S, ∃ g, Late reg F t g ∧
      ∀ xs l p, (∀ x ∈ xs, x ∈ F) → xs.head? = some p → p < S → PosCoreI p →
        (Fact xs l ↔ Fact (xs.map (low reg g)) l) := by
  classical
  constructor
  · intro e F _ t ht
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
    by_contra e
    obtain ⟨b,i,k,w,n⟩ := s.least_step reg ((stageOneI_le_leastCoreI reg).lt_of_ne e)
    obtain ⟨F,_,_,_,_,m,_⟩ := s.step_arrays reg i k w n
    have up : stepUp reg b ≤ S := le_of_not_gt fun x => (cov_step reg b).2 k x
    have no : ∀ f, Copy S F f → ∃ x ∈ F, S ≤ f x := by
      intro f q
      by_contra! l
      exact m.2.2 f (copy_param q up) l
    obtain ⟨t,u,v⟩ := core_head_changes reg j no
    obtain ⟨g,q,r⟩ := h F m.2.1 t u
    obtain ⟨xs,l,p,z,pc⟩ := v g q
    exact z.changed (r xs l p z.mem z.head z.below pc)

/-- **Class I, S < K: one row with head a positive core in [a, S)** changes its sign, always in the same
direction, for signed copies of the high points that are arbitrarily late below S. -/
theorem core_head_row (j : stageJump reg = S) (n : S < K) :
    ∃ a b F xs l p, LastCut a S ∧ a ≤ b ∧ b < S ∧ Covers b S ∧ b ∈ F ∧ (∀ y ∈ F, a ≤ y) ∧
      (∀ f, Copy (stepUp reg b) F f → ∃ x ∈ F, S ≤ f x) ∧
      a ≤ p ∧ PosCoreI p ∧ ∀ t < S, ∃ g, Late reg F t g ∧ ChangedRow reg F g xs l p := by
  classical
  obtain ⟨c,⟨a,s,_⟩,_⟩ := classI_leastFailParam_purely_negative reg j n
  obtain ⟨b,F,_,_,i,k,w,m,lo,no,_⟩ := RoadClosureICore.last_cut_row reg s c n
  have up : stepUp reg b ≤ S := le_of_not_gt fun x => (cov_step reg b).2 k x
  obtain ⟨t0,u,v⟩ := core_head_changes reg j (F := F) fun f q => no f (copy_param q up)
  have key : ∃ xs l p, PosCoreI p ∧ ∀ t < S, ∃ g, Late reg F t g ∧ ChangedRow reg F g xs l p := by
    let T := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
    by_contra! e
    have ex (r : List Ω × ℕ) : ∃ t < S, ∀ p, PosCoreI p → ∀ g, Late reg F t g →
        ¬ChangedRow reg F g r.1 r.2 p := by
      by_cases q : ∃ p, r.1.head? = some p ∧ PosCoreI p
      · obtain ⟨p,h,pc⟩ := q
        obtain ⟨t,ht,z⟩ := e r.1 r.2 p pc
        refine ⟨t,ht,fun p' _ g y x => z g y ?_⟩
        rwa [Option.some.inj (h.symm.trans x.head)]
      · exact ⟨O,botI_lt_stageOneI reg,fun p pc g _ x => q ⟨p,x.head,pc⟩⟩
    choose t tS ht using ex
    let M := insert t0 (T.image t)
    have ne : M.Nonempty := Finset.insert_nonempty _ _
    have top : M.max' ne < S := by
      refine (Finset.max'_lt_iff M ne).mpr fun x i => ?_
      rcases Finset.mem_insert.mp i with rfl | i
      · exact u
      · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp i
        exact tS r
    obtain ⟨g,q⟩ := late_exists reg F top
    have weak {t'} (h : t' ≤ M.max' ne) : Late reg F t' g :=
      ⟨q.1,fun y i j => ⟨h.trans_lt (q.2 y i j).1,(q.2 y i j).2⟩⟩
    obtain ⟨xs,l,p,x,pc⟩ := v g (weak (M.le_max' _ (Finset.mem_insert_self _ _)))
    have mem : (xs,l) ∈ T := by
      have sel := sorted_test x.strict x.mem
      have z := (List.mem_sublists.mp (List.mem_toFinset.mp sel)).length_le
      rw [Finset.length_sort] at z
      exact Finset.mem_product.mpr ⟨sel,Finset.mem_range.mpr
        (show l < F.card + 1 from by have := x.len; omega)⟩
    exact ht (xs,l) p pc g (weak (M.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem t mem)))) x
  obtain ⟨xs,l,p,pc,h⟩ := key
  obtain ⟨_,_,x⟩ := h t0 u
  exact ⟨a,b,F,xs,l,p,s,i,k,w,m,lo,no,lo p (x.mem p (List.mem_of_head? x.head)),pc,h⟩

end LogicUnity.CrossRepo.RoadClosureIHead
