import LogicUnity.CrossRepo.RoadCrossRootOpsCountMap
import LogicUnity.CrossRepo.RoadCrossRootOpsNormLaw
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
      cases h : Raw.case P <;> rw [h] at e <;> simp only [if_neg n] at e <;> first | (cases e; done) | exact c h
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
theorem cone_p0 (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
    (∃ n, Reaches (family epsStep n) U) ∧ ∃ n, Reaches (family epsStep n) (base++D) := by
  have g := epsilon_jump
  sorry

open CNam in
/-- **The parts of a sum in a chain cone are in chain cones.** -/
theorem cone_p1 (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
    (∃ n, Reaches (family epsStep n) U) ∧ ∃ n, Reaches (family epsStep n) (base++D) := by
  have g := epsilon_jump
  have hW := (rootAt g i).1.reached w
  refine ⟨⟨i,w.trans (reach_pre hW (List.prefix_append U _) vU.base_len)⟩,?_⟩
  sorry

open CNam in
/-- **The parts of a sum in a chain cone are in chain cones.** -/
theorem cone_p2 (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
    (∃ n, Reaches (family epsStep n) U) ∧ ∃ n, Reaches (family epsStep n) (base++D) := by
  have g := epsilon_jump
  have hW := (rootAt g i).1.reached w
  refine ⟨⟨i,w.trans (reach_pre hW (List.prefix_append U _) vU.base_len)⟩,?_⟩
  obtain ⟨x,rW⟩ := hW.ranked
  obtain ⟨a,b,ra,rb,rfl⟩ := Joint.sum_parts vU sU vD d rW
  sorry

open CNam in
/-- **The parts of a sum in a chain cone are in chain cones.** -/
theorem cone_p3 (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
    (∃ n, Reaches (family epsStep n) U) ∧ ∃ n, Reaches (family epsStep n) (base++D) := by
  have g := epsilon_jump
  have hW := (rootAt g i).1.reached w
  refine ⟨⟨i,w.trans (reach_pre hW (List.prefix_append U _) vU.base_len)⟩,?_⟩
  obtain ⟨x,rW⟩ := hW.ranked
  obtain ⟨a,b,ra,rb,rfl⟩ := Joint.sum_parts vU sU vD d rW
  have lt : a+b < PointerCover.Stack.height εF := ordK_ranks.mp ⟨_,.path w,rW⟩
  obtain ⟨u,rfl⟩ := ord_onto (lt_of_le_of_lt le_self_add lt)
  obtain ⟨v,rfl⟩ := ord_onto (lt_of_le_of_lt le_add_self lt)
  sorry

open CNam in
/-- **The parts of a sum in a chain cone are in chain cones.** -/
theorem cone_p4 (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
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
  sorry

open CNam in
/-- **The parts of a sum in a chain cone are in chain cones.** -/
theorem cone_p5 (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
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
  have keep' : ∀ p ∈ u.parts, v+1 < p.mulW := fun p m => by
    have hp := ((parts_is u).2 p m).mulW
    exact hp.add_lt (keep p m) (lt_of_le_of_lt ((zero_add (1:CNam)) ▸ next_le ((parts_is u).2 p m).pos) ((parts_is u).2 p m).lt_mulW)
  sorry

open CNam in
/-- **The parts of a sum in a chain cone are in chain cones.** -/
theorem cone_p6 (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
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
  have keep' : ∀ p ∈ u.parts, v+1 < p.mulW := fun p m => by
    have hp := ((parts_is u).2 p m).mulW
    exact hp.add_lt (keep p m) (lt_of_le_of_lt ((zero_add (1:CNam)) ▸ next_le ((parts_is u).2 p m).pos) ((parts_is u).2 p m).lt_mulW)
  obtain ⟨m,hm⟩ : ∃ m, (u+(v+1)).ord < ceilingAt (stage εF m) := ⟨_,below_root g (u+(v+1)).ord_spec (Nat.lt_succ_self _)⟩
  sorry

open CNam in
/-- **The parts of a sum in a chain cone are in chain cones.** -/
theorem cone_p7 (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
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
  have keep' : ∀ p ∈ u.parts, v+1 < p.mulW := fun p m => by
    have hp := ((parts_is u).2 p m).mulW
    exact hp.add_lt (keep p m) (lt_of_le_of_lt ((zero_add (1:CNam)) ▸ next_le ((parts_is u).2 p m).pos) ((parts_is u).2 p m).lt_mulW)
  obtain ⟨m,hm⟩ : ∃ m, (u+(v+1)).ord < ceilingAt (stage εF m) := ⟨_,below_root g (u+(v+1)).ord_spec (Nat.lt_succ_self _)⟩
  obtain ⟨ds,f,dd⟩ := digits_positive (ceiling_block (support g m)) ((le_ord.mp (le_add_left' (v+1) u)).trans_lt hm)
  sorry

open CNam in
/-- **The parts of a sum in a chain cone are in chain cones.** -/
theorem cone_p8 (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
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
  have keep' : ∀ p ∈ u.parts, v+1 < p.mulW := fun p m => by
    have hp := ((parts_is u).2 p m).mulW
    exact hp.add_lt (keep p m) (lt_of_le_of_lt ((zero_add (1:CNam)) ▸ next_le ((parts_is u).2 p m).pos) ((parts_is u).2 p m).lt_mulW)
  obtain ⟨m,hm⟩ : ∃ m, (u+(v+1)).ord < ceilingAt (stage εF m) := ⟨_,below_root g (u+(v+1)).ord_spec (Nat.lt_succ_self _)⟩
  obtain ⟨ds,f,dd⟩ := digits_positive (ceiling_block (support g m)) ((le_ord.mp (le_add_left' (v+1) u)).trans_lt hm)
  have pl : ∀ p ∈ u.parts, p.ord < ceilingAt (stage εF m) := fun p q =>
    (le_ord.mp (((le_head q).trans (headP_le u)).trans (le_add_right' _ _))).trans_lt hm
  sorry

open CNam in
/-- **The parts of a sum in a chain cone are in chain cones.** -/
theorem cone_p9 (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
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
  have keep' : ∀ p ∈ u.parts, v+1 < p.mulW := fun p m => by
    have hp := ((parts_is u).2 p m).mulW
    exact hp.add_lt (keep p m) (lt_of_le_of_lt ((zero_add (1:CNam)) ▸ next_le ((parts_is u).2 p m).pos) ((parts_is u).2 p m).lt_mulW)
  obtain ⟨m,hm⟩ : ∃ m, (u+(v+1)).ord < ceilingAt (stage εF m) := ⟨_,below_root g (u+(v+1)).ord_spec (Nat.lt_succ_self _)⟩
  obtain ⟨ds,f,dd⟩ := digits_positive (ceiling_block (support g m)) ((le_ord.mp (le_add_left' (v+1) u)).trans_lt hm)
  have pl : ∀ p ∈ u.parts, p.ord < ceilingAt (stage εF m) := fun p q =>
    (le_ord.mp (((le_head q).trans (headP_le u)).trans (le_add_right' _ _))).trans_lt hm
  obtain ⟨S,bS,k⟩ := front_ex (parts_is u).2 (parts_is u).1 m pl
  sorry

open CNam in
/-- **The parts of a sum in a chain cone are in chain cones.** -/
theorem cone_p10 (w : Reaches (family epsStep i) (inflate U D)) (ne : D ≠ []) (vU : Valid U) (sU : Stable U) (vD : Valid (base++D)) (d : Isolated D) :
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
  have keep' : ∀ p ∈ u.parts, v+1 < p.mulW := fun p m => by
    have hp := ((parts_is u).2 p m).mulW
    exact hp.add_lt (keep p m) (lt_of_le_of_lt ((zero_add (1:CNam)) ▸ next_le ((parts_is u).2 p m).pos) ((parts_is u).2 p m).lt_mulW)
  obtain ⟨m,hm⟩ : ∃ m, (u+(v+1)).ord < ceilingAt (stage εF m) := ⟨_,below_root g (u+(v+1)).ord_spec (Nat.lt_succ_self _)⟩
  obtain ⟨ds,f,dd⟩ := digits_positive (ceiling_block (support g m)) ((le_ord.mp (le_add_left' (v+1) u)).trans_lt hm)
  have pl : ∀ p ∈ u.parts, p.ord < ceilingAt (stage εF m) := fun p q =>
    (le_ord.mp (((le_head q).trans (headP_le u)).trans (le_add_right' _ _))).trans_lt hm
  obtain ⟨S,bS,k⟩ := front_ex (parts_is u).2 (parts_is u).1 m pl
  obtain ⟨es,f',_,q⟩ := k (v+1) ds f dd keep'
  sorry

end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
