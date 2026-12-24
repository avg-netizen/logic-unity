import LogicUnity.CrossRepo.RoadCrossRootOpsCountMap
import LogicUnity.CrossRepo.RoadCrossRootOpsNormLaw
/-!
# CROSS-ROOT: under which operations the classes of tapes are closed

The classes are the seven of `class_map`: `TreeIn` (recursive), `OrdZ`, `OrdP`, `OrdW`, `OrdK`, `OrdC`, `OrdA`.
* **`class_closed`**: the table `ans` of classes against operations, every answer proved. Without an answer here (`none`): the calls by rule 5 for all classes, and by rule 4 for `OrdK` and `OrdC`. For rule 5 the answer is yes (`trans_in`, `class_closed5` in `RoadCrossRootOpsCountFive`); open are the two for rule 4.
* `gen_iff`: all classes but the recursive one are made in the same way (`Gen`) from leaves: clear tapes, tapes of the chain cones, tapes over blocks.
  `call_iff`, `call_iff_k`: the open cells only depend on the calls of tapes over blocks.
* `cone_parts`: both parts of a proper isolated sum in a chain cone are in chain cones. `parts_in`: the same for every class.
* **`call_out`**: a limit call leads from `OrdW` out of `OrdA`. `call_tree`: from the recursive class out of `OrdW`, into `OrdK`. `call_mid`: from `OrdP` to a tape of `OrdC` in none of
  `OrdP`, `OrdW`, `OrdK`.
* `Safe`, `safe_largest`, **`safe_iff`**: the largest part of a class closed under all calls, and how it is made; `safe_tree`: for the recursive class it is empty.

Membership only; nothing on ranks of the results.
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
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_domain)
namespace Count
open Wide (OrdA)
variable {P Q H U V W D X Y Z : Pat} {m n k i : ℕ}

/-! ## The classes as one construction -/

/-- What sums, ω-pointers and unary calls backwards make of the tapes in `L`. -/
inductive Gen (L : Pat → Prop) : Pat → Prop
  | leaf {P : Pat} (v : Valid P) (h : L P) : Gen L P
  | add {U D : Pat} (u : Gen L U) (v : Gen L (base++D)) (s : Stable U) (h : Isolated D) : Gen L (inflate U D)
  | times {D : Pat} (u : Gen L (base++D)) (s : Stable (base++D)) (h : Isolated D) (l : 0 < D.length) : Gen L (omegaPointer D)
  | back {P Q : Pat} (q : Gen L Q) (v : Valid P) (w : Unary P Q) : Gen L P
variable {L : Pat → Prop}

theorem Gen.valid (h : Gen L P) : Valid P := by
  induction h with
  | leaf v _ => exact v
  | add _ _ _ _ u v => exact inflate_valid u v
  | times _ _ _ l u => exact Calc.omega_valid u l
  | back _ v _ _ => exact v

/-- The blocks of a class. -/
def Blo : Cla → Pat → Prop
  | .tree, _ => False
  | .ordZ, U => TreeBase U ∨ ∃ x, Assembled U x
  | .ordP, U => BlkM U
  | .ordW, U => Wide.WideT U
  | .ordK, U => LeafC U
  | .ordC, U => LeafC U ∨ BlkC U
  | .ordA, U => LeafC U ∨ Wide.BlkA U
/-- Has the class the tapes of the chain cones as leaves? -/
def Cla.cone : Cla → Bool
  | .ordK | .ordC | .ordA => true
  | _ => false
/-- The leaves of a class: clear tapes, tapes of the chain cones, tapes over a block. -/
def Lf (c : Cla) (P : Pat) : Prop := Clear P ∨ (c.cone = true ∧ ∃ n, Reaches (family epsStep n) P) ∨ ∃ U, P = stem++U ∧ Blo c U

theorem blo_linked {c : Cla} (h : Blo c U) : Linked U := by
  have a : Wide.BlkA U → Linked U := blk_linked
  cases c with
  | tree => cases h
  | ordZ => rcases h with h|⟨x,h⟩; exacts [a (.leaf (.inl (.tree h))),a (.leaf (.inl (.asm h)))]
  | ordP => exact a (Wide.BlkC.toA h.toC)
  | ordW => exact a (.leaf (.inr h))
  | ordK => exact a (.leaf (.inl h))
  | ordC => rcases h with h|h; exacts [a (.leaf (.inl h)),a (Wide.BlkC.toA h)]
  | ordA => rcases h with h|h; exacts [a (.leaf (.inl h)),a h]

theorem joint_gen {K : Pat → Prop} (t : ∀ {P}, TreeIn P → L P) (p : ∀ {P n}, Reaches (family epsStep n) P → L P) (c : ∀ {P}, Clear P → L P)
    (b : ∀ {U x}, Assembled U x → L (stem++U)) (e : ∀ {P}, K P → L P) (h : JointInput K P) : Gen L P := by
  have v := h.valid
  induction h with
  | mixed r => exact .leaf v (t (mixed_tree r))
  | path r => exact .leaf v (p r)
  | pure w q => exact .leaf w (c (pure_clear w q))
  | block q => exact .leaf v (b q)
  | extra w k => exact .leaf w (e k)
  | add u w s h iu iv => exact .add (iu u.valid) (iv w.valid) s h
  | times u s h l iu => exact .times (iu u.valid) s h l
  | back q w u iq => exact .back (iq q.valid) w u

theorem gen_sub {C : Pat → Prop} (l : ∀ {P}, Valid P → L P → C P) (a : ∀ {U D}, C U → C (base++D) → Stable U → Isolated D → C (inflate U D))
    (t : ∀ {D}, C (base++D) → Stable (base++D) → Isolated D → 0 < D.length → C (omegaPointer D)) (b : ∀ {P Q}, C Q → Valid P → Unary P Q → C P)
    (h : Gen L P) : C P := by
  induction h with
  | leaf v h => exact l v h
  | add _ _ s h u v => exact a u v s h
  | times _ s h l u => exact t u s h l
  | back _ v w q => exact b q v w

theorem gap_leaf (h : GapT P) : ∃ U, P = stem++U ∧ LeafC U := ⟨_,h.1,.gap h.2⟩

/-- **All classes but the recursive one are made in the same way from their leaves.** -/
theorem gen_iff {c : Cla} (t : c ≠ .tree) : c.In P ↔ Gen (Lf c) P := by
  have wk : ∀ {c : Cla}, c.cone = true → (∀ {U}, LeafC U → Blo c U) → ∀ {P}, WideK P → Lf c P := fun {c} g b {P} h => by
    rcases h with ⟨U,e,h⟩|h|h
    · exact .inr (.inr ⟨U,e,b (.tree h)⟩)
    · exact .inl h
    · obtain ⟨U,e,h⟩ := gap_leaf h; exact .inr (.inr ⟨U,e,b h⟩)
  have jg : ∀ {c : Cla} {K : Pat → Prop}, c.cone = true → (∀ {U}, LeafC U → Blo c U) → (∀ {P}, K P → Lf c P) → JointInput K P → Gen (Lf c) P :=
    fun {c K} g b e h => joint_gen (fun ⟨U,e,h⟩ => .inr (.inr ⟨U,e,b (.tree h)⟩)) (fun r => .inr (.inl ⟨g,_,r⟩)) .inl (fun q => .inr (.inr ⟨_,rfl,b (.asm q)⟩)) e h
  have back : ∀ {K : Pat → Prop} {c : Cla}, (∀ {P}, WideK P → K P) → (∀ {U}, Blo c U → JointInput K (stem++U)) → Gen (Lf c) P → JointInput K P :=
    fun {K c} w b h => gen_sub (C := JointInput K) (fun v h => by
      rcases h with h|⟨_,n,h⟩|⟨U,rfl,h⟩
      · exact .extra v (w (.inr (.inl h)))
      · exact .path h
      · exact b h) .add .times .back h
  cases c with
  | tree => exact absurd rfl t
  | ordZ =>
    constructor
    · intro h
      have v : Valid P := OrdZ.valid h
      change OrdZ P at h
      clear jg back wk
      induction h with
      | base h => exact .leaf v (.inr (.inr ⟨_,rfl,.inl h⟩))
      | block h => exact .leaf v (.inr (.inr ⟨_,rfl,.inr ⟨_,h⟩⟩))
      | clear v c => exact .leaf v (.inl c)
      | add u w s h iu iv => exact .add (iu u.valid) (iv w.valid) s h
      | times u s h l iu => exact .times (iu u.valid) s h l
      | back q w u iq => exact .back (iq q.valid) w u
    · refine gen_sub (C := OrdZ) (fun v h => ?_) .add .times .back
      rcases h with h|⟨h,_⟩|⟨U,rfl,h|⟨x,h⟩⟩
      · exact .clear v h
      · cases h
      · exact .base h
      · exact .block h
  | ordP =>
    constructor
    · intro h
      have v : Valid P := OrdP.valid h
      change OrdP P at h
      clear jg back wk
      induction h with
      | block h => exact .leaf v (.inr (.inr ⟨_,rfl,h⟩))
      | clear v c => exact .leaf v (.inl c)
      | add u w s h iu iv => exact .add (iu u.valid) (iv w.valid) s h
      | times u s h l iu => exact .times (iu u.valid) s h l
      | back q w u iq => exact .back (iq q.valid) w u
    · refine gen_sub (C := OrdP) (fun v h => ?_) .add .times .back
      rcases h with h|⟨h,_⟩|⟨U,rfl,h⟩
      · exact .clear v h
      · cases h
      · exact .block h
  | ordW =>
    constructor
    · intro h
      have v : Valid P := (Wide.OrdW.toA h).valid
      change Wide.OrdW P at h
      clear jg back wk
      induction h with
      | block h => exact .leaf v (.inr (.inr ⟨_,rfl,h⟩))
      | clear v c => exact .leaf v (.inl c)
      | add u w s h iu iv => exact .add (iu u.toA.valid) (iv w.toA.valid) s h
      | times u s h l iu => exact .times (iu u.toA.valid) s h l
      | back q w u iq => exact .back (iq q.toA.valid) w u
    · refine gen_sub (C := Wide.OrdW) (fun v h => ?_) .add .times .back
      rcases h with h|⟨h,_⟩|⟨U,rfl,h⟩
      · exact .clear v h
      · cases h
      · exact .block h
  | ordK => exact ⟨jg rfl id (wk rfl id),back id fun h => h.ordK⟩
  | ordC =>
    refine ⟨jg (c:=.ordC) rfl (fun h => Or.inl h) fun h => ?_,back .inl fun h => ?_⟩
    · rcases h with h|⟨U,e,h⟩
      exacts [wk (c:=.ordC) rfl (fun h => Or.inl h) h,.inr (.inr ⟨U,e,.inr h⟩)]
    · rcases h with h|h
      exacts [h.ordK.toC,h.ordC]
  | ordA =>
    refine ⟨jg (c:=.ordA) rfl (fun h => Or.inl h) fun h => ?_,back .inl fun h => ?_⟩
    · rcases h with h|⟨U,e,h⟩
      exacts [wk (c:=.ordA) rfl (fun h => Or.inl h) h,.inr (.inr ⟨U,e,.inr h⟩)]
    · rcases h with h|h
      exacts [Wide.OrdC.toA h.ordK.toC,h.ordA]

/-! ## Cuts of a tape into a sum -/

theorem mapRow_inj (d : ℕ) : Function.Injective (mapRow (sh 3 d)) := by
  rintro ⟨s,k⟩ ⟨t,l⟩ e
  obtain ⟨e,rfl⟩ := Prod.mk.inj e
  exact Prod.ext (List.map_injective_iff.mpr (RawStableCopy.shift_mono 3 d).injective e) rfl
theorem lift_inj {d : ℕ} (e : Lift d D = Lift d X) : D = X := List.map_injective_iff.mpr (mapRow_inj d) e
theorem inflate_inj (e : inflate U D = inflate U X) : D = X := lift_inj (List.append_cancel_left e)
theorem lift_two (a b : ℕ) (D : Pat) : Lift a (Lift b D) = Lift (a+b) D := by
  unfold RawFrozenSuffixCopy.Lift
  rw [List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp,mapRow,List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp,sh]
  split_ifs <;> omega

/-- **Two cuts of one tape**: the shorter left part cuts the longer one. -/
theorem two_cuts (e : inflate U D = inflate V X) (two : 2 ≤ U.length) (l : U.length ≤ V.length) (h : Isolated D) :
    ∃ Y, V = inflate U Y ∧ base++D = inflate (base++Y) X ∧ Isolated Y ∧ (U.length < V.length → Y ≠ []) := by
  have p : U <+: V := List.prefix_of_prefix_length_le (show U <+: inflate V X from e ▸ List.prefix_append U _) (List.prefix_append V _) l
  obtain ⟨Z,rfl⟩ := p
  have e' : Lift (U.length-2) D = Z ++ Lift ((U++Z).length-2) X := by
    apply List.append_cancel_left (as:=U)
    rw [← List.append_assoc]; exact e
  have ln : Z.length ≤ D.length := by
    have := congrArg List.length e'
    simp only [Lift,List.length_map,List.length_append] at this; omega
  have hz : Lift (U.length-2) (D.take Z.length) = Z := by
    have := congrArg (List.take Z.length) e'
    rwa [List.take_left,Lift,← List.map_take] at this
  have hx : D.drop Z.length = Lift Z.length X := by
    have := congrArg (List.drop Z.length) e'
    rw [List.drop_left,Lift,← List.map_drop] at this
    refine lift_inj (d:=U.length-2) (this.trans ?_)
    rw [lift_two]; congr 1; rw [List.length_append]; omega
  refine ⟨D.take Z.length,by rw [inflate,hz],?_,fun r m => h r (List.mem_of_mem_take m),fun lt z => ?_⟩
  · have : (base++D.take Z.length).length-2 = Z.length := by
      rw [List.length_append,List.length_take,min_eq_left ln]; exact Nat.add_sub_cancel_left ..
    rw [inflate,this,← hx,List.append_assoc,List.take_append_drop]
  · rw [z] at hz
    rw [← hz] at lt; simp [Lift] at lt

theorem fix_of_stable (s : Stable H) (l : k < H.length) (a : suitable H[k].1 = true) : fullcomp H (k+1) = H := by
  have t := s [] H[k] (List.getElem_mem l) a
  rw [List.append_nil] at t
  unfold fullcomp
  rw [Nat.add_sub_cancel,List.getElem?_eq_getElem l]
  change comp H (k+1) (inserted H (RawBLPWellFormed.gapLo H[k]) (RawBLPWellFormed.gapHi H[k])) = H
  rw [show inserted H (RawBLPWellFormed.gapLo H[k]) (RawBLPWellFormed.gapHi H[k]) = [] from t]
  rfl
theorem stable_of_fix (v : Valid H) (h : ∀ k (l : k < H.length), suitable H[k].1 = true → fullcomp H (k+1) = H) : Stable H := by
  have all : ∀ is : List ℕ, (∀ j ∈ is, j < H.length ∧ suitable (H.getD j ([],0)).1 = true) → is.foldl (fun X j => fullcomp X (j+1)) H = H := by
    intro is
    induction is with
    | nil => exact fun _ => rfl
    | cons j is ih =>
      intro g
      obtain ⟨l,a⟩ := g j (List.mem_cons_self ..)
      rw [List.getD_eq_getElem _ _ l] at a
      rw [List.foldl_cons,h j l a]
      exact ih fun m hm => g m (List.mem_cons_of_mem _ hm)
  have e : completed H = H := all _ fun j hj => ⟨List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp hj).1),(List.mem_filter.mp hj).2⟩
  exact e ▸ completed_stable v

/-- **The right part of a stable sum is stable.** -/
theorem stable_part (u : Valid U) (v : Valid (base++D)) (h : Isolated D) (s : Stable (inflate U D)) : Stable (base++D) := by
  refine stable_of_fix v fun k l a => ?_
  by_cases low : k < 2
  · exfalso
    rw [List.getElem_append_left (by simpa [base] using low)] at a
    have : ∀ k (l : k < base.length), suitable base[k].1 = false := by decide
    rw [this] at a; cases a
  obtain ⟨k,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  have l' : k < D.length := by rw [List.length_append] at l; have : base.length = 2 := rfl; omega
  rw [List.getElem_append_right (by exact Nat.le_add_left _ _)] at a
  have a' : suitable D[k].1 = true := a
  obtain ⟨Y,e1,e2,_⟩ := completion_at_cut u v h l' a'
  have lU : U.length+k < (inflate U D).length := by simp only [inflate,Lift,List.length_append,List.length_map]; omega
  have g : (inflate U D)[U.length+k] = mapRow (sh 3 (U.length-2)) D[k] := by
    simp only [inflate,Lift]
    rw [List.getElem_append_right (Nat.le_add_right ..)]
    simp
  have e3 := fix_of_stable s lU (by rw [g]; simpa [suitable,mapRow] using a')
  rw [e2] at e3
  rw [e1,inflate_inj e3]

theorem unary_of (c : Raw.case P ≠ .limit) (e : rawStep P 0 = some Q) : Unary P Q := by
  unfold rawStep at e
  cases h : Raw.case P <;> rw [h] at e <;> simp only [if_true] at e
  · cases e
  · exact .inl ⟨h,Option.some.inj e⟩
  · exact .inr (.inr ⟨h,Option.some.inj e⟩)
  · exact absurd h c
  · exact .inr (.inl ⟨h,e⟩)
theorem unary_case (w : Unary P Q) : Raw.case P ≠ .limit := by
  rcases w with ⟨c,_⟩|⟨c,_⟩|⟨c,_⟩ <;> rw [c] <;> decide

/-- **A call of a sum is a call of its right part.** -/
theorem call_down (u : Valid U) (s : Stable U) (v : Valid (base++D)) (h : Isolated D) (ne : D ≠ []) (e : rawStep (inflate U D) m = some Q) :
    ∃ Z, Q = inflate U Z ∧ rawStep (base++D) m = some (base++Z) ∧ Isolated Z ∧ Valid (base++Z) := by
  obtain ⟨o,a,b,c⟩ := raw_step_at_cut u s v h ne m
  rw [b] at e
  obtain ⟨Z,rfl,e⟩ := Option.map_eq_some_iff.mp e
  exact ⟨Z,(Option.some.inj e).symm,a,c _ rfl,raw_call_valid v a⟩

theorem pointer_uncut (two : 2 < U.length) (ne : D ≠ []) : omegaPointer X ≠ inflate U D := by
  intro e
  obtain ⟨Y,t,rfl⟩ := (RawTransientClosure.nil_or_last D).resolve_left ne
  rw [inflate_snoc,omegaPointer] at e
  have := (List.append_inj' e rfl).2
  have := congrArg Prod.fst (List.cons.inj this).1
  have m : 3 ∈ t.1.map (sh 3 (U.length-2)) := by
    change _ = t.1.map _ at this
    rw [← this]; simp [nodeRow]
  obtain ⟨x,_,hx⟩ := List.mem_map.mp m
  unfold sh at hx
  split_ifs at hx <;> omega

/-- **A tape over a block is no proper sum.** -/
theorem linked_uncut (l : Linked W) (two : 2 < U.length) (ne : D ≠ []) (v : Valid (base++D)) : stem++W ≠ inflate U D := by
  intro e
  obtain ⟨t,Y,rfl⟩ := List.exists_cons_of_ne_nil ne
  have r : RowAt 3 t := v.rows 2 (by simp [base])
  have mem : mapRow (sh 3 (U.length-2)) t ∈ W := by
    have p : stem <+: U := List.prefix_of_prefix_length_le (show stem <+: inflate U (t::Y) from e ▸ List.prefix_append _ _) (List.prefix_append U _) (by exact two)
    obtain ⟨V,rfl⟩ := p
    have : W = V ++ Lift ((stem++V).length-2) (t::Y) := by
      apply List.append_cancel_left (as:=stem); rw [e,inflate,List.append_assoc]
    rw [this]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have f := l _ mem
  have hi : ∀ (h1 : 3 ≤ t.1.length) (j : ℕ) (hj : j < t.1.length), t.1[j]+(t.1.length-1-j) ≤ 4 := by
    intro h1
    have last : t.1[t.1.length-1] = 4 := by
      have := r.next
      rw [fromEnd,List.getD_eq_getElem _ _ (by omega)] at this; exact this
    have go : ∀ i j (hj : j < t.1.length), j+i = t.1.length-1 → t.1[j]+i ≤ 4 := by
      intro i
      induction i with
      | zero => intro j hj q; have : j = t.1.length-1 := by omega
                subst this; omega
      | succ i ih =>
        intro j hj q
        have a := ih (j+1) (by omega) (by omega)
        have b := List.pairwise_iff_getElem.mp r.increasing j (j+1) hj (by omega) (by omega)
        omega
    exact fun j hj => go _ j hj (by omega)
  have n := r.nontrivial
  have len : (mapRow (sh 3 (U.length-2)) t).1.length = t.1.length := by simp [mapRow]
  have back : ∀ j (hj : j < t.1.length) (hj' : j < (mapRow (sh 3 (U.length-2)) t).1.length), 3 ≤ (mapRow (sh 3 (U.length-2)) t).1[j] → 3 ≤ t.1[j] := by
    intro j hj hj' h
    simp only [mapRow,List.getElem_map,sh] at h
    split_ifs at h <;> omega
  generalize mapRow (sh 3 (U.length-2)) t = g at f back len
  cases f with
  | upper h =>
    have := back 0 (by omega) (by omega) (h.1 _ (List.getElem_mem _))
    have := hi n 0 (by omega)
    omega
  | link w z =>
    rename_i w'
    simp only [List.length_append,w,List.length_cons,List.length_nil] at len
    have a := back 3 (by omega) (by simp [w]) (z _ (by
      rw [List.getElem_append_right (by simp)]; exact List.getElem_mem _))
    have := hi n 3 (by omega)
    omega

/-! ## Parts of a sum, and calls: what the leaves decide -/

/-- `L` is closed under parts: both parts of a proper sum in `L` are in the class of `L`. -/
def PartsL (L : Pat → Prop) : Prop := ∀ {U D}, L (inflate U D) → D ≠ [] → 2 < U.length → Valid U → Stable U → Valid (base++D) → Isolated D → Gen L U ∧ Gen L (base++D)

/-- **If the parts of the leaves are in the class, so are the parts of all its tapes.** -/
theorem Gen.parts (lp : PartsL L) (lb : L base) (h : Gen L P) : ∀ {U D}, P = inflate U D → D ≠ [] → 2 < U.length → Valid U → Stable U → Valid (base++D) → Isolated D →
    Gen L U ∧ Gen L (base++D) := by
  have vb : Valid base := valid_iff_syntax.mpr (by decide)
  have sb : Stable base := stable_of_local (by decide)
  have nil : ∀ U : Pat, inflate U [] = U := fun U => by simp [inflate,Lift]
  induction h with
  | leaf v h => rintro U D rfl ne two vU sU vD d; exact lp h ne two vU sU vD d
  | @add V X hV hX sV dX iV iX =>
    intro U D e ne two vU sU vD d
    rcases eq_or_ne X [] with rfl|nX
    · rw [nil] at e; exact iV e ne two vU sU vD d
    have bV := hV.valid.base_len
    rcases bV.lt_or_eq with bV|bV
    swap
    · obtain rfl : V = base := (hV.valid.starts.eq_of_length (by rw [← bV]; rfl)).symm
      rw [inflate_base] at e
      exact iX e ne two vU sU vD d
    rcases lt_trichotomy U.length V.length with l|l|l
    · obtain ⟨Y,rfl,e2,dY,nY⟩ := two_cuts e.symm two.le l.le d
      have vY : Valid (base++Y) := deflate_valid vU hV.valid
      obtain ⟨a,b⟩ := iV rfl (nY l) two vU sU vY dY
      exact ⟨a,e2 ▸ .add b hX (stable_part vU vY dY sV) dX⟩
    · obtain ⟨a,b⟩ := List.append_inj e l.symm
      subst a
      exact ⟨hV,lift_inj b ▸ hX⟩
    · obtain ⟨Y,rfl,e2,dY,nY⟩ := two_cuts e bV.le l.le dX
      have vY : Valid (base++Y) := deflate_valid hV.valid vU
      obtain ⟨a,b⟩ := iX e2 ne (by rw [List.length_append]; have := List.length_pos_iff.mpr (nY l); have : base.length = 2 := rfl; omega) vY (stable_part hV.valid vY dY sU) vD d
      exact ⟨.add hV a sV dY,b⟩
  | times _ _ _ _ _ => intro U D e ne two; exact absurd e (pointer_uncut two ne)
  | @back P Q hQ v w iQ =>
    rintro U D rfl ne two vU sU vD d
    obtain ⟨Z,rfl,s,dZ,vZ⟩ := call_down vU sU vD d ne (Joint.unary_step w)
    have w' : Unary (base++D) (base++Z) := unary_of (by rw [← same_case_above vU vD d ne]; exact unary_case w) s
    rcases eq_or_ne Z [] with rfl|nZ
    · rw [nil] at hQ
      exact ⟨hQ,.back (.leaf (by simpa using vb) (by simpa using lb)) vD w'⟩
    · obtain ⟨a,b⟩ := iQ rfl nZ two vU sU vZ dZ
      exact ⟨a,.back b vD w'⟩

/-- **If the calls of the leaves by the rules in `R` stay in the class, so do those of all its tapes.** -/
theorem Gen.call {R : Case → Prop} (ll : ∀ {P Q m}, Valid P → L P → R (Raw.case P) → rawStep P m = some Q → Gen L Q) (lb : L base) (h : Gen L P) :
    ∀ {Q m}, R (Raw.case P) → rawStep P m = some Q → Gen L Q := by
  have vb : Valid base := valid_iff_syntax.mpr (by decide)
  have sb : Stable base := stable_of_local (by decide)
  induction h with
  | leaf v h => exact ll v h
  | @add V X hV hX sV dX iV iX =>
    intro Q m r e
    rcases eq_or_ne X [] with rfl|nX
    · have : inflate V [] = V := by simp [inflate,Lift]
      rw [this] at r e; exact iV r e
    obtain ⟨Z,rfl,s,dZ,_⟩ := call_down hV.valid sV hX.valid dX nX e
    exact .add hV (iX (same_case_above hV.valid hX.valid dX nX ▸ r) s) sV dZ
  | @times D hD sD dD l _ =>
    intro Q m _ e
    have c : Raw.case (omegaPointer D) = .limit := case_node D 3 _
    have e : E (omegaPointer D) (m+1) = some Q := by simpa only [rawStep,c] using e
    rw [omega_children l hD.valid] at e
    obtain rfl := Option.some.inj e
    have go : ∀ n, Gen L (base++RawTransientClosure.copies 3 D n) ∧ Stable (base++RawTransientClosure.copies 3 D n) := by
      intro n
      induction n with
      | zero => exact ⟨.leaf (by simpa [RawTransientClosure.copies] using vb) (by simpa [RawTransientClosure.copies] using lb),by simpa [RawTransientClosure.copies] using sb⟩
      | succ n ih =>
        have e : inflate (base++RawTransientClosure.copies 3 D n) D = base++RawTransientClosure.copies 3 D (n+1) := by
          have de : (base++RawTransientClosure.copies 3 D n).length-2 = D.length*n := by simp [RawTransientClosure.copies_len,base]
          simp only [inflate,Lift,de,RawTransientClosure.copies,List.append_assoc]
        rw [← e]
        exact ⟨.add ih.1 hD ih.2 dD,RawStableCopy.stable_after_copy hD.valid sD (List.prefix_append base (RawTransientClosure.copies 3 D n)) ih.2⟩
    exact (go _).1
  | @back P Q' hQ v w _ =>
    intro Q m _ e
    have c := unary_case w
    have : m = 0 := by
      by_contra n
      unfold rawStep at e
      cases h : Raw.case P <;> rw [h] at e <;> simp only [if_neg n] at e <;> first | cases e | exact c h
    subst this
    rw [Joint.unary_step w] at e
    exact Option.some.inj e ▸ hQ

/-! ## The parts of clear tapes -/

theorem clear_base : Clear base := ((noteFor_domain _).mp (by decide +kernel)).2
theorem clear_part (vU : Valid U) (sU : Stable U) (v : Valid (base++D)) (d : Isolated D) (c : Clear (inflate U D)) : Clear U ∧ Clear (base++D) := by
  refine ⟨fun Q r => c Q ((DotCrossRootJunkWord.clear_prefix_reaches (inflate_valid vU v) c (List.prefix_append U _) vU.base_len).trans r),fun Q r => ?_⟩
  obtain ⟨Z,rfl,w,vZ,dZ⟩ := Joint.lift_reach_sum vU sU r v d
  rcases eq_or_ne Z [] with rfl|nZ
  · decide
  · rw [← same_case_above vU vZ dZ nZ]; exact c _ w

/-! ## The parts of the tapes of the chain cones -/

/-- The first row of a proper right part is the row of `stem`. -/
theorem first_row {t : Row×ℕ} (v : Valid (base++t::Y)) (h : Isolated (t::Y)) : base++[t] = stem := by
  have r : RowAt 3 t := v.rows 2 (by simp [base])
  have low : cutLo t < 3 := by
    have p := r.step_pos
    have f := r.step_fits
    have o := r.own
    unfold fromEnd at o
    rw [List.getD_eq_getElem _ _ (by omega)] at o
    unfold cutLo fromEnd
    rw [List.getD_eq_getElem _ _ (by omega)]
    have := List.pairwise_iff_getElem.mp r.increasing (t.1.length-(t.2+2)) (t.1.length-2) (by omega) (by omega) (by omega)
    omega
  have act : ¬ Active t := fun a => absurd (active_cut r a) (by omega)
  obtain ⟨s,l⟩ := t
  have o := r.own
  have q := r.next
  have sh := h (s,l) (List.mem_cons_self ..)
  cases sh with
  | high h => exact absurd (.inl h) act
  | mixed step fit hi => exact absurd (.inr ⟨_,step,fit,hi,rfl⟩) act
  | @root z len hi =>
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
    obtain rfl : a = 3 := o
    obtain rfl : b = 4 := q
    rfl
  | @node z len hi =>
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp len
    obtain rfl : b = 3 := o
    exfalso
    have h3 : 3 ≤ a := hi a (by simp)
    have := List.pairwise_iff_getElem.mp r.increasing 3 4 (by simp) (by simp) (by omega)
    simp at this
    omega

/-- A walk from a sum keeps the left part or comes from it. -/
theorem reach_down (vU : Valid U) (sU : Stable U) (w : Reaches P Q) : ∀ {D}, P = inflate U D → Valid (base++D) → Isolated D →
    (∃ Z, Q = inflate U Z ∧ Reaches (base++D) (base++Z) ∧ Valid (base++Z) ∧ Isolated Z) ∨ Reaches U Q := by
  unfold Reaches at w
  induction w with
  | refl => intro D e v d; exact .inl ⟨D,e,.refl _,v,d⟩
  | tail r st ih =>
    rintro D rfl v d
    rcases eq_or_ne D [] with rfl|ne
    · refine .inr ?_
      have : inflate U [] = U := by simp [inflate,Lift]
      rw [this] at st
      exact Relation.ReflTransGen.tail r st
    obtain ⟨m,e⟩ := st
    obtain ⟨Z,rfl,s,dZ,vZ⟩ := call_down vU sU v d ne e
    rcases ih rfl vZ dZ with ⟨X,a,b,c⟩|h
    · exact .inl ⟨X,a,Relation.ReflTransGen.tail b ⟨m,s⟩,c⟩
    · exact .inr h

open CNam in
theorem filter_sum_lt {f : CNam → ℕ} {g : CNam → Bool} {p : CNam} : ∀ {l : List CNam}, p ∈ l → g p = false → ((l.filter g).map f).sum + f p ≤ (l.map f).sum
  | q::l, m, h => by
    have sub : ((l.filter g).map f).sum ≤ (l.map f).sum := List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist) fun _ _ => Nat.zero_le _
    rcases List.mem_cons.mp m with rfl|m
    · rw [List.filter_cons_of_neg (by simp [h]),List.map_cons,List.sum_cons]; omega
    · have := filter_sum_lt (f:=f) m h
      by_cases c : g q = true
      · rw [List.filter_cons_of_pos c,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]; omega
      · rw [List.filter_cons_of_neg c,List.map_cons,List.sum_cons]; omega

open CNam in
/-- **In a chain cone no right part absorbs a part of the left one.** -/
theorem cone_keeps {u v : CNam} (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D)
    (ra : HasRankRaw U u.ord) (rb : HasRankRaw (base++D) v.ord) : ∀ p ∈ u.parts, v < p.mulW := by
  intro p mp
  by_contra! ge
  have hp := (parts_is u).2 p mp
  have hc := hp.mulW
  have rW := add_isolated vU sU vD d ra rb
  rw [← ord_add] at rW
  have hl : ∀ {Z}, Z ≠ [] → U.length < (inflate U Z).length := fun {Z} n => by
    simp only [inflate,Lift,List.length_append,List.length_map]; have := List.length_pos_iff.mpr n; omega
  have eU : Early U := ⟨vU.base_len,i,_,w,List.prefix_append _ _,fun e => by have := hl ne; rw [← e] at this; exact lt_irrefl _ this⟩
  have lU := rowsC_prefix eU ra
  -- the first row of the right part
  obtain ⟨t,Y,rfl⟩ := List.exists_cons_of_ne_nil ne
  have st := first_row vD d
  have rs : HasRankRaw (inflate U [t]) (u+1).ord := by
    rw [ord_add,ord_one]
    refine add_isolated vU sU (by rw [st]; exact valid_iff_syntax.mpr (by decide)) (fun r m => d r (by rw [List.mem_singleton.mp m]; exact List.mem_cons_self ..)) ra ?_
    rw [st,← zero_add (1:O)]; exact .succ (by decide) (.zero (by decide))
  have one : (1:CNam) < p.mulW := lt_of_le_of_lt ((zero_add (1:CNam)) ▸ next_le hp.pos) hp.lt_mulW
  -- the number of rows of the sum with p·ω
  have kp : keepC u p.mulW = (u.parts.filter fun q => decide (p.mulW ≤ q)).sum := by rw [keepC,hc.2]
  have rk : rowsC (keepC u p.mulW)+rowsC p ≤ rowsC u+2 := by
    have g : (fun q => decide (p.mulW ≤ q)) p = false := by simpa using hp.lt_mulW
    have := filter_sum_lt (f := fun q => rowsC q-2) (g := fun q => decide (p.mulW ≤ q)) mp g
    rw [rowsC_parts u,kp,rowsC_sum ((parts_is u).filter' _)]
    have := rowsC_two p; omega
  have rp : rowsC p.mulW = rowsC p+1 := by rw [rowsC_mulW hp.1,hp.2]
  rcases ge.lt_or_eq with l|e
  · have q := leastT_early (u+p.mulW)
    obtain ⟨j,wq⟩ := q.cone
    obtain ⟨k,w1,w2⟩ := cone_two ⟨i,w⟩ ⟨j,wq⟩
    have len : (leastT (u+p.mulW)).length ≤ (inflate U [t]).length := by
      change rowsC _ ≤ _
      have := rowsC_add_all u p.mulW
      have : (inflate U [t]).length = U.length+1 := by simp [inflate,Lift]
      omega
    have pre : inflate U [t] <+: inflate U (t::Y) := by
      rw [inflate,inflate]; exact (List.prefix_append_right_inj _).mpr (by simp [Lift])
    have := prefix_max (rootAt epsilon_jump k).1 w1 rW pre rs w2 (leastT_rank _) (lt_ord.mp (add_lt_iff.mpr l)) len
    exact absurd (add_le_iff.mp (le_ord.mpr this)) (not_le.mpr one)
  · -- the limit tape of the same rank
    subst e
    have lc : p.mulW.kindC = .limit := by
      rw [kindC_spec,ord_mulW]; exact isSuccLimit_mul_right (pos_iff_ne_zero.mpr (ord_ne.mp hp.1)) isSuccLimit_omega0
    have lim : Order.IsSuccLimit (u+p.mulW).ord := by
      rw [ord_add]; exact Ordinal.isSuccLimit_add _ ((kindC_spec _ _).mp lc)
    obtain ⟨k,tT⟩ := limAt_tie rW lim
    generalize tie k (inflate U (t::Y)) = T at tT
    have wT := w.trans tT.path
    have big : u < u+p.mulW := by nth_rw 1 [← add_zero u]; exact add_lt_iff.mpr hc.pos
    rcases reach_down vU sU tT.path rfl vD d with ⟨Z,rfl,_,vZ,dZ⟩|h
    swap
    · obtain ⟨y,ly,ry⟩ := reach_rank h ra
      rw [hasRankRaw_unique ry tT.rank] at ly
      exact absurd (le_ord.mpr ly) (not_le.mpr big)
    have nZ : Z ≠ [] := by
      rintro rfl
      have e : inflate U [] = U := by simp [inflate,Lift]
      have r := tT.rank
      rw [e] at r
      exact absurd (ord_inj (hasRankRaw_unique ra r)) big.ne
    obtain ⟨z,_,zl,_,all⟩ := call_exact wT tT.tag
    have count : ∀ n, rowsC (keepC u p.mulW)+2^(n+1)*(rowsC p-2)+1 = z+2^(n+1)*((inflate U Z).length-z) := fun n => by
      obtain ⟨Q,e⟩ := lim_call tT.tag tT.rank n
      rw [← all n Q e,← rowsC_prefix (early_call wT tT.tag e) (fs_any ⟨i,wT⟩ tT.tag tT.rank e),fs_add_all lc,fs_mulW,hp.2]
      have a := rowsC_add_mulW (u := keepC u p.mulW) (v := 2^(n+1) • p) fun q m => by
        rw [kp,parts_of_sum ((parts_is u).filter' _)] at m
        have g : p.mulW ≤ q := by simpa using (List.mem_filter.mp m).2
        have hq := (parts_is u).2 q (List.mem_filter.mp m).1
        have f := fs_lt hc.1 n
        rw [fs_mulW,hp.2] at f
        exact (f.trans_le g).trans hq.lt_mulW
      rw [rowsC_nsmul hp] at a
      omega
    have c0 := count 0
    have c1 := count 1
    have := rowsC_two p
    have lZ : (inflate U Z).length = U.length+Z.length := by simp [inflate,Lift]
    have z1 : Z.length = 1 := by have := List.length_pos_iff.mpr nZ; omega
    obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp z1
    have f := first_row vZ dZ
    have g := first_row vD d
    have : s = t := by have := List.append_cancel_left (f.trans g.symm); exact (List.cons.inj this).1
    subst this
    have := add_left_cancel (a := u.ord) (show u.ord+1 = u.ord+p.mulW.ord by
      rw [← ord_add,← ord_one,← ord_add]; exact hasRankRaw_unique rs tT.rank)
    rw [← ord_one] at this
    exact one.ne (ord_inj this)

open CNam in
/-- **The parts of a sum in a chain cone are in chain cones.** -/
theorem cone_parts (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
    (∃ n, Reaches (family epsStep n) U) ∧ ∃ n, Reaches (family epsStep n) (base++D) := by
  have g := epsilon_jump
  have hW := (rootAt g i).1.reached w
  refine ⟨⟨i,w.trans (reach_pre hW (List.prefix_append U _) vU.base_len)⟩,?_⟩
  obtain ⟨x,rW⟩ := hW.ranked
  obtain ⟨a,b,ra,rb,rfl⟩ := Joint.sum_parts vU sU vD d rW
  have lt : a+b < PointerCover.Stack.height εF := ordK_ranks.mp ⟨_,.path w,rW⟩
  obtain ⟨u,rfl⟩ := ord_onto (lt_of_le_of_lt le_self_add lt)
  obtain ⟨v,rfl⟩ := ord_onto (lt_of_le_of_lt le_add_self lt)
  have keep := cone_keeps w ne vU sU vD d ra rb
  obtain ⟨v',hv⟩ : ∃ v', v' = v+1 := ⟨_,rfl⟩
  have keep' : ∀ p ∈ u.parts, v' < p.mulW := fun p m => by
    rw [hv]
    have hp := ((parts_is u).2 p m).mulW
    exact hp.add_lt (keep p m) (lt_of_le_of_lt ((zero_add (1:CNam)) ▸ next_le ((parts_is u).2 p m).pos) ((parts_is u).2 p m).lt_mulW)
  obtain ⟨m,hm⟩ : ∃ m, (u+v').ord < ceilingAt (stage εF m) := ⟨_,below_root g (u+v').ord_spec (Nat.lt_succ_self _)⟩
  obtain ⟨ds,f,dd⟩ := digits_positive (ceiling_block (support g m)) ((le_ord.mp (le_add_left' u v')).trans_lt hm)
  have pl : ∀ p ∈ u.parts, p.ord < ceilingAt (stage εF m) := fun p q =>
    (le_ord.mp (((le_head q).trans (headP_le u)).trans (le_add_right' _ _))).trans_lt hm
  obtain ⟨S,bS,k⟩ := front_ex (parts_is u).2 (parts_is u).1 m pl
  obtain ⟨es,f',_,q⟩ := k v' ds f dd keep'
  rw [parts_sum] at bS f'
  have r1 := Walk.Fits.tape_reach g f'
  rw [q,stack_eq] at r1
  have rv := Walk.Fits.tape_reach g f
  have nS : sumRows ds ≠ [] := fun e => by
    have r := f.body.rank
    rw [e,List.append_nil] at r
    have := hasRankRaw_unique r (.zero (by decide))
    rw [hv,ord_add,ord_one] at this
    exact absurd this (lt_of_le_of_lt zero_le (lt_add_one _)).ne'
  have long : ∀ {V Z : Pat}, Z ≠ [] → V ≠ inflate V Z := fun {V Z} n e => n (by
    have := congrArg List.length e
    simp only [inflate,Lift,List.length_append,List.length_map] at this
    exact List.length_eq_zero_iff.mp (by omega))
  have eS : Early (base++S) := ⟨bS.valid.base_len,m,_,r1,List.prefix_append _ _,long nS⟩
  have eU : Early U := ⟨vU.base_len,i,_,w,List.prefix_append _ _,long ne⟩
  obtain rfl := early_unique eU eS ra bS.rank
  obtain ⟨n,w1,w2⟩ := cone_two ⟨m,r1⟩ ⟨i,w⟩
  obtain ⟨_,rz⟩ := (rootAt g n).1.ranked
  have rX := add_isolated bS.valid bS.stable f.body.valid f.body.isolated bS.rank f.body.rank
  have down := cone_chain (raw_calls_accessible rz) (rootAt g n).1 w2 w1 rW rX (by
    rw [hv,ord_add v 1,ord_one,← add_assoc]; exact lt_add_one _)
  rcases reach_down bS.valid bS.stable down rfl f.body.valid f.body.isolated with ⟨Z,e,h,_⟩|h
  · rw [inflate_inj e]; exact ⟨m,rv.trans h⟩
  · -- the rank of the right part is not zero
    exfalso
    obtain ⟨t,Y,rfl⟩ := List.exists_cons_of_ne_nil ne
    have st := first_row vD d
    have rs := add_isolated vU sU (D:=[t]) (by rw [st]; exact valid_iff_syntax.mpr (by decide)) (fun r m => d r (by rw [List.mem_singleton.mp m]; exact List.mem_cons_self ..)) ra
      (show HasRankRaw (base++[t]) (0+1) by rw [st]; exact .succ (by decide) (.zero (by decide)))
    have pre : inflate (base++S) [t] <+: inflate (base++S) (t::Y) := by
      rw [inflate,inflate]; exact (List.prefix_append_right_inj _).mpr (by simp [Lift])
    have r2 := h.trans (reach_pre hW pre (by simp [inflate,base]))
    obtain ⟨y,ly,ry⟩ := reach_rank r2 ra
    rw [hasRankRaw_unique ry rs,zero_add] at ly
    exact absurd ly (not_le.mpr (lt_add_one _))

/-! ## What holds for every class -/

theorem lf_base (c : Cla) : Lf c base := .inl clear_base
theorem Lf.call_clear {c : Cla} (h : Clear P) (v : Valid P) (e : rawStep P m = some Q) : Gen (Lf c) Q :=
  .leaf (raw_call_valid v e) (.inl (h.call ⟨m,e⟩))
theorem blo_root {c : Cla} (h : Blo c U) : Root (stem++U) := by
  have a : Wide.BlkA U → Root (stem++U) := fun h => h.block.choose_spec.1.root
  cases c with
  | tree => cases h
  | ordZ => rcases h with h|⟨x,h⟩; exacts [a (.leaf (.inl (.tree h))),a (.leaf (.inl (.asm h)))]
  | ordP => exact a (Wide.BlkC.toA h.toC)
  | ordW => exact a (.leaf (.inr h))
  | ordK => exact a (.leaf (.inl h))
  | ordC => rcases h with h|h; exacts [a (.leaf (.inl h)),a (Wide.BlkC.toA h)]
  | ordA => rcases h with h|h; exacts [a (.leaf (.inl h)),a h]

/-- The last row of a tape over a block does not call for rule 3. -/
theorem linked_succ (l : Linked U) (ne : U ≠ []) : Raw.case (stem++U) ≠ .successor := by
  obtain ⟨Y,t,rfl⟩ := (RawTransientClosure.nil_or_last U).resolve_left ne
  intro h
  unfold Raw.case at h
  split at h
  · cases h
  split at h
  · cases h
  unfold Raw.kind at h
  rw [← List.append_assoc] at h
  split at h
  · cases h
  rw [List.getLast?_concat] at h
  obtain ⟨s,k⟩ := t
  dsimp only at h
  split at h
  · cases h
  split at h
  swap
  · cases h
  next q =>
    have f := l (s,k) (by simp)
    cases f with
    | upper g =>
      have : (0:ℕ) ∈ s := List.mem_of_mem_take (by rw [q.1]; simp)
      exact absurd (g.1 0 this) (by omega)
    | link w _ => have := q.2; simp [w] at this

/-- **Rules 2 and 3 do not lead out of any class.** -/
theorem call_low {c : Cla} (e : Unary P Q) (n : Raw.case P ≠ .M) (h : c.In P) : c.In Q := by
  have st := Joint.unary_step e
  have key : ∀ {c : Cla} {P Q m}, Lf c P → Valid P → (Raw.case P = .del ∨ Raw.case P = .successor) → rawStep P m = some Q → Gen (Lf c) Q := by
    intro c P Q m h v r e
    rcases h with h|⟨g,i,h⟩|⟨U,rfl,h⟩
    · exact Lf.call_clear h v e
    · exact .leaf (raw_call_valid v e) (.inr (.inl ⟨g,i,h.trans (Relation.ReflTransGen.single ⟨m,e⟩)⟩))
    · rcases r with r|r
      · exact absurd r (blo_root h).free.here
      · rcases eq_or_ne U [] with rfl|ne
        · rw [List.append_nil] at e r
          have : m = 0 := by
            by_contra n
            rw [rawStep,r] at e; simp only [if_neg n] at e; cases e
          subst this
          rw [rawStep,r] at e
          obtain rfl := Option.some.inj e
          exact .leaf (valid_iff_syntax.mpr (by decide)) (.inl clear_base)
        · exact absurd r (linked_succ (blo_linked h) ne)
  have r : Raw.case P = .del ∨ Raw.case P = .successor := by
    rcases e with ⟨c,_⟩|⟨c,_⟩|⟨c,_⟩
    exacts [.inl c,absurd c n,.inr c]
  rcases eq_or_ne c .tree with rfl|t
  · exfalso
    obtain ⟨U,rfl,h⟩ := h
    have b : Blo .ordZ U := .inl h
    rcases r with r|r
    · exact (blo_root b).free.here r
    · refine linked_succ (blo_linked b) (fun e => ?_) r
      have := tree_least ⟨U,rfl,h⟩
      rw [e] at this; exact absurd this (by decide)
  · exact (gen_iff t).mpr (Gen.call (R := fun c => c = .del ∨ c = .successor) (fun v h r e => key h v r e) (lf_base c) ((gen_iff t).mp h) r st)

/-- **Both parts of a proper isolated sum in a class are in the class.** For the recursive class there is no such sum. -/
theorem parts_in {c : Cla} (h : c.In (inflate U D)) (ne : D ≠ []) (two : 2 < U.length) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
    c.In U ∧ c.In (base++D) := by
  rcases eq_or_ne c .tree with rfl|t
  · obtain ⟨W,e,h⟩ := h
    exact absurd e.symm (linked_uncut (blo_linked (c:=.ordZ) (.inl h)) two ne vD)
  · rw [gen_iff t,gen_iff t]
    refine Gen.parts (fun {U D} h ne two vU sU vD d => ?_) (lf_base c) ((gen_iff t).mp h) rfl ne two vU sU vD d
    rcases h with h|⟨g,i,h⟩|⟨W,e,h⟩
    · obtain ⟨a,b⟩ := clear_part vU sU vD d h
      exact ⟨.leaf vU (.inl a),.leaf vD (.inl b)⟩
    · obtain ⟨a,b⟩ := cone_parts h ne vU sU vD d
      exact ⟨.leaf vU (.inr (.inl ⟨g,a⟩)),.leaf vD (.inr (.inl ⟨g,b⟩))⟩
    · exact absurd e.symm (linked_uncut (blo_linked h) two ne vD)

/-- **Isolated sums stay in the class**, for all classes but the recursive one. -/
theorem sum_in {c : Cla} (t : c ≠ .tree) (hU : c.In U) (hD : c.In (base++D)) (s : Stable U) (d : Isolated D) : c.In (inflate U D) :=
  (gen_iff t).mpr (.add ((gen_iff t).mp hU) ((gen_iff t).mp hD) s d)

/-- **For rules 4 and 5 only the blocks matter**: a class is closed under one of these rules exactly if the calls of the tapes over its blocks stay in it. -/
theorem call_iff {c : Cla} (t : c ≠ .tree) (r : Case) : (∀ P Q m, c.In P → Raw.case P = r → rawStep P m = some Q → c.In Q) ↔
    ∀ U Q m, Blo c U → Raw.case (stem++U) = r → rawStep (stem++U) m = some Q → c.In Q := by
  constructor
  · intro h U Q m b k e
    exact h _ Q m ((gen_iff t).mpr (.leaf (blo_root b).valid (.inr (.inr ⟨U,rfl,b⟩)))) k e
  · intro h P Q m p k e
    refine (gen_iff t).mpr (Gen.call (R := fun c => c = r) (fun {P Q m} v l k e => ?_) (lf_base c) ((gen_iff t).mp p) k e)
    rcases l with l|⟨g,i,l⟩|⟨U,rfl,l⟩
    · exact Lf.call_clear l v e
    · exact .leaf (raw_call_valid v e) (.inr (.inl ⟨g,i,l.trans (Relation.ReflTransGen.single ⟨m,e⟩)⟩))
    · exact (gen_iff t).mp (h U Q m l k e)

/-! ## Where a class is left -/

/-- A tape of the recursive class with 8 rows; its first limit call `treeQ` is not in `OrdW`. -/
def treeP : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3)]
def treeQ : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([3,4,5,8,9],2),([5,8,9,10],1)]
/-- A tape of `OrdW` with 12 rows; its first limit call `farQ` is not even in `OrdA`. -/
def farP : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([3,5,6,7],1),([3,5,6,7,8],2),([6,7,8,9],1),([0,1,2,7,9,10],3),([3,4,10,11],1),([0,1,2,10,11,12],3),([0,1,2,10,12,13],3)]
def farQ : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([3,5,6,7],1),([3,5,6,7,8],2),([6,7,8,9],1),([0,1,2,7,9,10],3),([3,4,10,11],1),([0,1,2,10,11,12],3),([3,4,12,13],1),([0,1,2,12,13,14],3)]

theorem treeP_in : TreeIn treeP := ⟨treeP.drop 3,rfl,(readD_class _).mp (by decide +kernel)⟩
theorem treeP_call : Raw.case treeP = .limit ∧ rawStep treeP 0 = some treeQ := by decide +kernel
theorem treeQ_out : ¬ Wide.OrdW treeQ := inW_no (k:=8) (by decide +kernel)
theorem treeQ_in : OrdK treeQ := Tool.inK_yes (k:=5) (by decide +kernel)
theorem farP_in : Wide.OrdW farP := inW_yes (k:=2) (by decide +kernel)
theorem farP_call : Raw.case farP = .limit ∧ rawStep farP 0 = some farQ := by decide +kernel
theorem farQ_out : ¬ Wide.OrdA farQ := inA_none (k:=8) (by decide +kernel)

/-- A tape of `OrdZ` with 5 rows whose completed form (7 rows) is not in `OrdA`. -/
def compP : Pat := base ++ [([1,2,3,4],1),([0,1,2,3,4,5],2),([0,1,4,5,6],2)]
theorem compP_in : OrdZ compP := in_wide 30 (by decide +kernel)
theorem compP_out : ¬ Wide.OrdA (completed compP) := inA_none (k:=12) (by decide +kernel)

/-- The tape `r.tape` of the recursive class, twice. -/
def twiceP : Pat := inflate (Reg.tape .tree) ((Reg.tape .tree).drop 2)
theorem twice_spec : Stable (Reg.tape .tree) ∧ Isolated ((Reg.tape .tree).drop 2) ∧ base ++ (Reg.tape .tree).drop 2 = Reg.tape .tree ∧ ¬ TreeIn twiceP := by
  refine ⟨stable_of_local (by decide +kernel),(Calc.isolatedOK_iff).mp (by decide +kernel),by decide +kernel,?_⟩
  rintro ⟨U,e,h⟩
  obtain rfl : twiceP.drop 3 = U := by rw [e]; rfl
  have := (readD_class _).mpr h
  exact absurd this (by decide +kernel)

/-! ## The table -/

/-- The operations: the call by rule 2, 3, 5, 4 (all indices), first rows (at least two), completion of all suitable rows, isolated sums, and both parts of a proper isolated sum. -/
inductive Op | del | succ | trans | limit | first | comp | sum | parts
  deriving DecidableEq, Fintype
/-- `C` is closed under the operation. -/
def Op.Closed (C : Pat → Prop) : Op → Prop
  | .del => ∀ P Q m, C P → Raw.case P = .del → rawStep P m = some Q → C Q
  | .succ => ∀ P Q m, C P → Raw.case P = .successor → rawStep P m = some Q → C Q
  | .trans => ∀ P Q m, C P → Raw.case P = .M → rawStep P m = some Q → C Q
  | .limit => ∀ P Q m, C P → Raw.case P = .limit → rawStep P m = some Q → C Q
  | .first => ∀ P H, C P → H <+: P → 2 ≤ H.length → C H
  | .comp => ∀ P, C P → C (completed P)
  | .sum => ∀ U D, C U → C (base++D) → Stable U → Isolated D → C (inflate U D)
  | .parts => ∀ U D, C (inflate U D) → D ≠ [] → 2 < U.length → Valid U → Stable U → Valid (base++D) → Isolated D → C U ∧ C (base++D)
/-- The answers; `none`: no answer in this file. Rule 5 is answered in `RoadCrossRootOpsCountFive` (table `ans5`). -/
def ans : Cla → Op → Option Bool
  | _, .del | _, .succ | _, .parts => some true
  | _, .first => some false
  | .tree, .sum => some false
  | _, .sum => some true
  | .tree, .comp => some true
  | _, .comp => some false
  | _, .trans => none
  | .ordK, .limit | .ordC, .limit => none
  | _, .limit => some false

/-- **The table.** Every answer of `ans` is right. -/
theorem class_closed (c : Cla) (o : Op) (b : Bool) (h : ans c o = some b) : o.Closed c.In ↔ b = true := by
  have yes : ∀ {A : Prop}, some true = some b → A → (A ↔ b = true) := fun e a => by cases e; exact iff_of_true a rfl
  have no : ∀ {A : Prop}, some false = some b → ¬ A → (A ↔ b = true) := fun e a => by cases e; exact iff_of_false a Bool.false_ne_true
  have zero : ∀ {P Q m}, Raw.case P ≠ .limit → rawStep P m = some Q → Unary P Q := fun {P Q m} c e => by
    have : m = 0 := by
      by_contra n
      unfold rawStep at e
      cases h : Raw.case P <;> rw [h] at e <;> simp only [if_neg n] at e <;> first | cases e | exact c h
    subst this; exact unary_of c e
  -- a tape in the class and one not in a larger class
  have low : c ≠ .tree → ∀ {P}, OrdZ P → c.In P := fun t P z => sub_in .ordZ c (by cases c <;> first | rfl | exact absurd rfl t) z
  have up : ∀ {P}, ¬ Wide.OrdA P → ¬ c.In P := fun n i => n (sub_in c .ordA (by cases c <;> rfl) i)
  cases o with
  | del => exact yes (by cases c <;> exact h) fun P Q m i k e => call_low (zero (by rw [k]; decide) e) (by rw [k]; decide) i
  | succ => exact yes (by cases c <;> exact h) fun P Q m i k e => call_low (zero (by rw [k]; decide) e) (by rw [k]; decide) i
  | parts => exact yes (by cases c <;> exact h) fun U D i ne two vU sU vD d => parts_in i ne two vU sU vD d
  | first =>
    refine no (by cases c <;> exact h) fun f => ?_
    rcases eq_or_ne c .tree with rfl|t
    · exact base_no_tree (f _ base in_tree (List.prefix_append base _) le_rfl)
    · obtain ⟨⟨v,o,_⟩,p,z,_⟩ := loose_spec
      exact up o (f _ _ (low t z) p v.base_len)
  | sum =>
    rcases eq_or_ne c .tree with rfl|t
    · refine no h fun f => ?_
      obtain ⟨s,d,e,n⟩ := twice_spec
      exact n (f _ _ in_tree (by rw [e]; exact in_tree) s d)
    · exact yes (by cases c <;> first | exact h | exact absurd rfl t) fun U D a b s d => sum_in t a b s d
  | comp =>
    rcases eq_or_ne c .tree with rfl|t
    · refine yes h fun P i => ?_
      obtain ⟨U,rfl,h⟩ := i
      rw [completed_eq (blo_root (c:=.ordZ) (.inl h)).stable]; exact ⟨U,rfl,h⟩
    · exact no (by cases c <;> first | exact h | exact absurd rfl t) fun f => up compP_out (f _ (low t compP_in))
  | trans => cases c <;> cases h
  | limit =>
    have g : c = .tree ∨ c = .ordZ ∨ c = .ordP ∨ c = .ordW → ¬ Op.Closed c.In .limit := fun g f => by
      have i : c.In treeP := sub_in .tree c (by cases c <;> rfl) treeP_in
      exact treeQ_out (sub_in c .ordW (by rcases g with rfl|rfl|rfl|rfl <;> rfl) (f _ _ 0 i treeP_call.1 treeP_call.2))
    cases c with
    | ordK => cases h
    | ordC => cases h
    | ordA => exact no h fun f => farQ_out (f _ _ 0 (Wide.OrdW.toA farP_in) farP_call.1 farP_call.2)
    | tree => exact no h (g (by simp))
    | ordZ => exact no h (g (by simp))
    | ordP => exact no h (g (by simp))
    | ordW => exact no h (g (by simp))

/-- **A call can lead out of all classes**: from `OrdW` to a tape outside `OrdA`. -/
theorem call_out : ∃ P Q, Wide.OrdW P ∧ Raw.case P = .limit ∧ rawStep P 0 = some Q ∧ ¬ Wide.OrdA Q := ⟨farP,farQ,farP_in,farP_call.1,farP_call.2,farQ_out⟩
/-- From the recursive class a call can lead out of `OrdW`; the result shown here is in `OrdK`. -/
theorem call_tree : ∃ P Q, TreeIn P ∧ Raw.case P = .limit ∧ rawStep P 0 = some Q ∧ ¬ Wide.OrdW Q ∧ OrdK Q := ⟨treeP,treeQ,treeP_in,treeP_call.1,treeP_call.2,treeQ_out,treeQ_in⟩

/-! ## The largest part closed under all calls -/

/-- All tapes reached from `P` by calls are in the class. -/
def Safe (c : Cla) (P : Pat) : Prop := ∀ Q, Reaches P Q → c.In Q

theorem Safe.here {c : Cla} (h : Safe c P) : c.In P := h P (.refl _)
/-- `Safe c` is closed under all calls, and it contains every part of the class that is. -/
theorem safe_largest (c : Cla) : (∀ P Q m, Safe c P → rawStep P m = some Q → Safe c Q) ∧
    ∀ C : Pat → Prop, (∀ P, C P → c.In P) → (∀ P Q m, C P → rawStep P m = some Q → C Q) → ∀ P, C P → Safe c P := by
  refine ⟨fun P Q m h e R w => h R (Relation.ReflTransGen.tail w ⟨m,e⟩),fun C a b P p Q w => a Q ?_⟩
  unfold Reaches at w
  revert p
  induction w with
  | refl => exact id
  | tail _ st ih => exact fun p => ih (b _ _ _ p st.choose_spec)

theorem ranked_in {c : Cla} (h : c.In P) : Ranked P := by
  obtain ⟨x,r,_⟩ := Wide.OrdA.low (sub_in c .ordA (by cases c <;> rfl) h)
  exact ⟨x,r⟩
theorem in_valid {c : Cla} (h : c.In P) : Valid P := JointInput.valid (sub_in c .ordA (by cases c <;> rfl) h)

/-- Clear tapes are safe in all classes but the recursive one, and tapes of the chain cones in `OrdK`, `OrdC`, `OrdA`. -/
theorem safe_clear {c : Cla} (t : c ≠ .tree) (v : Valid P) (h : Clear P) : Safe c P := fun _ w =>
  (gen_iff t).mpr (.leaf ((Joint.reach_ranked w v (DotCrossRootJunkWord.clear_ranked v h)).1) (.inl fun R r => h R (w.trans r)))
theorem safe_cone {c : Cla} (g : c.cone = true) (h : Reaches (family epsStep i) P) : Safe c P := fun Q w =>
  (gen_iff (by rintro rfl; cases g)).mpr (.leaf ((rootAt epsilon_jump i).1.reached (h.trans w)).valid (.inr (.inl ⟨g,i,h.trans w⟩)))
theorem safe_base {c : Cla} (t : c ≠ .tree) : Safe c base := safe_clear t (valid_iff_syntax.mpr (by decide)) clear_base
/-- In the recursive class nothing is safe: every ranked tape runs down to the base. -/
theorem safe_tree : ¬ Safe .tree P := fun h => by
  obtain ⟨x,r⟩ := ranked_in h.here
  exact base_no_tree (h base (Joint.to_base r (in_valid h.here)))

theorem safe_parts {c : Cla} (t : c ≠ .tree) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) (h : Safe c (inflate U D)) :
    Safe c U ∧ Safe c (base++D) := by
  refine ⟨fun Q w => h Q ((Joint.sum_reach vU sU vD d (ranked_in h.here)).trans w),fun Q w => ?_⟩
  obtain ⟨Z,rfl,r,vZ,dZ⟩ := Joint.lift_reach_sum vU sU w vD d
  have i := h _ r
  rcases eq_or_ne Z [] with rfl|nZ
  · rw [List.append_nil]; exact (safe_base t).here
  · rcases vU.base_len.lt_or_eq with two|two
    · exact (parts_in i nZ two vU sU vZ dZ).2
    · obtain rfl : U = base := (vU.starts.eq_of_length (by rw [← two]; rfl)).symm
      rwa [inflate_base] at i

/-- **The largest part of a class closed under all calls** is made by sums, ω-pointers and unary calls backwards from the safe leaves: clear tapes, tapes of the chain cones
(for `OrdK`, `OrdC`, `OrdA`), and the tapes over blocks from which no call leads out. In particular it is closed under sums, ω-pointers and unary calls backwards. -/
theorem safe_iff {c : Cla} (t : c ≠ .tree) : Safe c P ↔ Gen (fun P => Lf c P ∧ Safe c P) P := by
  have go : ∀ {P}, Safe c P → Gen (fun P => Lf c P ∧ Safe c P) P := fun {P} h => by
    have g := (gen_iff t).mp h.here
    induction g with
    | leaf v l => exact .leaf v ⟨l,h⟩
    | add u v s d iu iv =>
      obtain ⟨a,b⟩ := safe_parts t u.valid s v.valid d h
      exact .add (iu a) (iv b) s d
    | times u s d l iu =>
      obtain ⟨Q,m,e,w⟩ := Joint.omega_reach u.valid s d l (ranked_in h.here)
      exact .times (iu fun R r => (safe_largest c).1 _ _ m h e R (w.trans r)) s d l
    | back q v w iq => exact .back (iq ((safe_largest c).1 _ _ 0 h (Joint.unary_step w))) v w
  refine ⟨go,fun g => (safe_largest c).2 (Gen fun P => Lf c P ∧ Safe c P) (fun P g => ?_) (fun P Q m g e => ?_) P g⟩
  · refine gen_sub (C := c.In) (fun _ l => l.2.here) (fun a b s d => sum_in t a b s d) (fun a s d l => ?_) (fun a v w => ?_) g
    · exact (gen_iff t).mpr (.times ((gen_iff t).mp a) s d l)
    · exact (gen_iff t).mpr (.back ((gen_iff t).mp a) v w)
  · exact Gen.call (R := fun _ => True) (fun {P Q m} _ l _ e => go ((safe_largest c).1 _ _ m l.2 e)) ⟨lf_base c,safe_base t⟩ g trivial e

/-- `Safe` is the whole class exactly if the class is closed under rules 4 and 5. -/
theorem safe_all (c : Cla) : (∀ P, c.In P → Safe c P) ↔ Op.Closed c.In .limit ∧ Op.Closed c.In .trans := by
  constructor
  · exact fun h => ⟨fun P Q m i _ e => h P i Q (Relation.ReflTransGen.single ⟨m,e⟩),fun P Q m i _ e => h P i Q (Relation.ReflTransGen.single ⟨m,e⟩)⟩
  · rintro ⟨a,b⟩
    refine (safe_largest c).2 c.In (fun _ => id) fun P Q m i e => ?_
    cases k : Raw.case P with
    | zero => unfold rawStep at e; rw [k] at e; cases e
    | del => exact (class_closed c .del true (by cases c <;> rfl)).mpr rfl P Q m i k e
    | successor => exact (class_closed c .succ true (by cases c <;> rfl)).mpr rfl P Q m i k e
    | limit => exact a P Q m i k e
    | M => exact b P Q m i k e

/-- The tape `mixP` of `OrdP` with 9 rows; its first limit call is in `OrdC`, but in neither of `OrdP`, `OrdW`, `OrdK`. -/
def midP : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([3,5,6,7],1),([3,5,6,7,8],2),([6,7,8,9],1),([0,1,2,7,9,10],3)]
def midQ : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([3,5,6,7],1),([3,5,6,7,8],2),([6,7,8,9],1),([3,5,6,9,10],2),([6,9,10,11],1)]
theorem call_mid : OrdP midP ∧ Raw.case midP = .limit ∧ rawStep midP 0 = some midQ ∧ OrdC midQ ∧ ¬ OrdP midQ ∧ ¬ Wide.OrdW midQ ∧ ¬ OrdK midQ :=
  ⟨inP_yes (k:=3) (by decide +kernel),by decide +kernel,by decide +kernel,inC_yes (k:=8) (by decide +kernel),inP_no (k:=8) (by decide +kernel),
    inW_no (k:=8) (by decide +kernel),Tool.inK_no (k:=8) (by decide +kernel)⟩

/-- **What is open for `OrdK`**: only the calls of tapes over a tree block, an assembled block or a gap block; those over a cone block stay in the class. -/
theorem call_iff_k (r : Case) : (∀ P Q m, OrdK P → Raw.case P = r → rawStep P m = some Q → OrdK Q) ↔
    ∀ U Q m, (TreeBase U ∨ (∃ x, Assembled U x) ∨ (gapT U).isSome = true) → Raw.case (stem++U) = r → rawStep (stem++U) m = some Q → OrdK Q := by
  refine (call_iff (c:=.ordK) (by decide) r).trans ⟨fun h U Q m b => h U Q m ?_,fun h U Q m b k e => ?_⟩
  · rcases b with b|⟨x,b⟩|b
    exacts [.tree b,.asm b,.gap b]
  · cases b with
    | tree b => exact h U Q m (.inl b) k e
    | asm b => exact h U Q m (.inr (.inl ⟨_,b⟩)) k e
    | gap b => exact h U Q m (.inr (.inr b)) k e
    | cone b => exact (safe_largest .ordK).1 _ _ m (safe_cone (c:=.ordK) rfl b.2.choose_spec) e |>.here

end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
