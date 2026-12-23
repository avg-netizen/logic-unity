import LogicUnity.CrossRepo.RoadCrossRootPlainLeaves

/-! # The classes `OrdP`, `OrdK`, `OrdC` of section 4 and appendix D of the exposition, with their blocks, as worded -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open scoped Ordinal
open Ordinal
open BOPath.Above.Product (epsStep epsilon_jump Block)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Tm)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix eps_form)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (TreeBase OrdP OrdK OrdC BlkM BlkC gapT)
open LogicUnity.CrossRepo.DotCrossRootGapTermParse (ExG expoG)

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {P Q U V D : Tape} {i j k n : ℕ} {x y z a : O} {K L : Tape → Prop}

/-! ## As worded -/

/-- **The further blocks** over a class `K` of blocks, with their ranks: assembled like the assembled blocks, but from other basic blocks,
with larger indices, and with one more operation. -/
inductive Further (K : Tape → Prop) : Tape → O → Prop
  /-- Basic: every row has the form `(0,1,2,p,j,j+1)/3` with p ≥ 3. -/
  | pointers {U : Tape} {x : O} : (∀ r ∈ U, ∃ p j, p ≥ 3 ∧ r = ([0,1,2,p,j,j+1],3)) → Valid (stem ++ U) → PlainRank (stem ++ U) x → Further K U x
  /-- Basic: a block of `K` with a rank ε_f, f < ε₀. -/
  | recursive {U : Tape} {f : O} : K U → PlainRank (stem ++ U) (ε_ f) → f < ε₀ → Further K U (ε_ f)
  /-- x·y: `V` is placed over 3. -/
  | mul {U V : Tape} {x y : O} : Further K U x → Further K V y → Further K (U ++ place 3 (next U) V) (x*y)
  /-- x^y: `V` is placed over 4. -/
  | pow {U V : Tape} {x y : O} : Further K U x → Further K V y → U ≠ [] → Further K (U ++ place 4 (next U) V) (x^y)
  /-- x^x: the row `(3,4,j,j+1)` is appended. -/
  | self {U : Tape} {x : O} : Further K U x → U ≠ [] → Further K (U ++ [([3,4,next U,next U+1],1)]) (x^x)
  /-- The limit of x, x^x, x^(x^x), …: the ε-jump is appended. -/
  | tower {U : Tape} {x z : O} : Further K U x → U ≠ [] → IsLUB (Set.range (tower x)) z → Further K (U ++ epsJump (next U)) z
  /-- ε_(a+y): the ε-jump is appended, and `V` is placed over the row number of the jump. -/
  | index {U V : Tape} {a y : O} : Further K U (ε_ a) → Further K V y → y < ε₀ →
      Further K (U ++ epsJump (next U) ++ place (next U) (next U+2) V) (ε_ (a+y))
  /-- ε_(a+y) from a block of rank ω·y: only the first row of the ε-jump is appended, and `V` is placed over its number. -/
  | short {U V : Tape} {a y : O} : Further K U (ε_ a) → Further K V (ω*y) → ω*y < ε₀ →
      Further K (U ++ [([3,4,next U,next U+1],1)] ++ place (next U) (next U+1) V) (ε_ (a+y))

/-- **Closure under x·y, x^y and x^x** of a class `B` of blocks. -/
inductive Composed (B : Tape → Prop) : Tape → Prop
  | basic {U : Tape} : B U → Composed B U
  /-- x·y: `V` is placed over 3. -/
  | mul {U V : Tape} : Composed B U → Composed B V → Composed B (U ++ place 3 (next U) V)
  /-- x^y: `V` is placed over 4. -/
  | pow {U V : Tape} : Composed B U → Composed B V → U ≠ [] → Composed B (U ++ place 4 (next U) V)
  /-- x^x: the row `(3,4,j,j+1)` is appended. -/
  | self {U : Tape} : Composed B U → U ≠ [] → Composed B (U ++ [([3,4,next U,next U+1],1)])

/-- **The class over the blocks `B` and the tapes `S`**: the smallest class with the closure properties of the joint class that contains the tapes
with a block of `B` and the tapes of `S`. -/
inductive Over (B S : Tape → Prop) : Tape → Prop
  | block {U : Tape} : B U → Over B S (stem ++ U)
  | tape {P : Tape} : S P → Over B S P
  /-- The valid tapes for which rule 5 is never used, at any depth of the recursion. -/
  | without5 {P : Tape} : Valid P → (∀ Q, Reached P Q → rule Q ≠ 5) → Over B S P
  | sum {U D : Tape} : Over B S U → Over B S (two ++ D) → Stable U → Isolated D → Over B S (sum U D)
  | pointer {D : Tape} : Over B S (two ++ D) → Stable (two ++ D) → Isolated D → D ≠ [] → Over B S (pointer D)
  /-- If `P` is valid, rule 2, 3 or 5 leads from `P` to `Q`, and `Q` is in the class, then `P` is in the class. -/
  | back {P Q : Tape} : Valid P → Leads P Q → Over B S Q → Over B S P

/-- Blocks of `K` and assembled blocks. -/
def BlocksZ (K : Tape → Prop) (U : Tape) : Prop := K U ∨ ∃ x, Assembled U x

/-- The tapes reached by calls from some `T_n`. -/
def InChain (P : Tape) : Prop := ∃ n, Reached (T n) P

/-- The blocks of `OrdK`. -/
def BlocksK (K : Tape → Prop) (U : Tape) : Prop := BlocksZ K U ∨ ∃ x, Further K U x

/-- The blocks of `OrdC` that are not composed: those of `OrdK`, and the lists of allowed rows whose tape is reached by calls from some `T_n`. -/
def BlocksC (K : Tape → Prop) (U : Tape) : Prop := BlocksK K U ∨ ((∀ r ∈ U, BlockRow r) ∧ InChain (stem ++ U))

/-- **The class `OrdP`** over `K`: blocks composed from those of `K` and the assembled ones. -/
def ClassP (K : Tape → Prop) : Tape → Prop := Over (Composed (BlocksZ K)) fun _ => False
/-- **The class `OrdK`** over `K`: also the further blocks, and all tapes reached by calls from some `T_n`. -/
def ClassK (K : Tape → Prop) : Tape → Prop := Over (BlocksK K) InChain
/-- **The class `OrdC`** over `K`. -/
def ClassC (K : Tape → Prop) : Tape → Prop := Over (Composed (BlocksC K)) InChain

/-! ## The further blocks are those that `gapT` reads -/

theorem short_eq (U V : Tape) : U ++ DotCrossRootGapScalar.seg V (BOPath.Above.Product.slot U) =
    U ++ [([3,4,next U,next U+1],1)] ++ place (next U) (next U+1) V := by
  have l := next_len U
  rw [← next_eq,DotCrossRootGapScalar.seg,BOPath.Above.Product.placed,place_eq,List.append_assoc]
  congr 3
  simp [DotCrossRootGapScalar.t0]
  omega

theorem epsilon_nonempty (b : Block U (ε_ a)) : U ≠ [] := by
  rintro rfl
  exact (one_lt_omega0.trans (omega0_lt_epsilon a)).ne (Raw.hasRankRaw_unique BOPath.Above.Product.unit.rank b.rank)

open DotCrossRootGapTermParse Compose.Tm BOPath.Above.Product in
/-- The index by a block of any rank below ε₀ is read. -/
theorem index_ex {L : Tape → Option Tm} (s : Sound L) {V W : Tape} {a b : O} (h : ExG L V) (j : ExG L W)
    (v : Block V (ε_ a)) (w : Block W b) (bu : b < ε₀) : ExG L (V ++ placed epsStep W (slot V)) := by
  have vp := List.length_pos_iff.mpr (epsilon_nonempty v)
  have ln : (V++placed epsStep W (slot V)).length = V.length+(2+W.length) := by simp [placed,epsStep,relabel]; omega
  have ps : placed epsStep W (slot V) = epsStep (slot V)++relabel (slot V-3) (V.length+2) W := by
    have : slot V-4+(epsStep (slot V)).length = V.length+2 := by simp [epsStep,slot_eq]
    rw [placed,this]
  have t : (V++placed epsStep W (slot V)).take V.length = V := by simp
  have d : unlayer (slot V-3) (V.length+2) (((V++placed epsStep W (slot V)).drop V.length).drop 2) = W := by
    rw [List.drop_left,ps,show (2:ℕ) = (epsStep (slot V)).length from rfl,List.drop_left]
    exact unlayer_relabel _ _ _
  refine ExG.cut (i:=V.length) (by omega) fun k m => ?_
  unfold cutAtG
  apply orElse_right
  unfold extraCut
  dsimp only
  rw [if_pos ⟨vp,by omega⟩,t,d]
  apply orElse_right
  rw [if_pos rfl]
  obtain ⟨A,ha⟩ := Option.isSome_iff_exists.mp (h k (by omega))
  obtain ⟨B,hb⟩ := Option.isSome_iff_exists.mp (j k (by omega))
  have ra := expoG_reads s k ha
  have rb := expoG_reads s k hb
  obtain ⟨f,rfl⟩ := eps_form ra.1 (by rw [ra.unique (x:=ε_ a) (by rw [eps_fix]; exact v),eps_fix])
  have bv := Raw.hasRankRaw_unique rb.2.rank w.rank
  obtain ⟨f',hf'⟩ := Option.isSome_iff_exists.mp (noteOf_halts (((right_le_opow _ one_lt_omega0).trans_eq bv).trans_lt bu))
  rw [ha,hb,Option.bind_some,Option.bind_some,fullIndex,hf']; rfl

open DotCrossRootGapTermParse BOPath.Above.Product in
theorem Further.reads (h : Further TreeBase U x) : ExG Calc.Gen.lowTm U ∧ Block U x := by
  have s : Compose.Tm.Sound Calc.Gen.lowTm := Calc.Gen.lowT_sound
  induction h with
  | pointers f v r =>
    have w := valid_iff.mp v
    obtain ⟨l,q⟩ := (pointers_iff w).mp f
    rw [plainRank_iff v] at r
    rw [stem_eq] at w q r
    exact ⟨.old (Compose.Tm.Ex.pure l w q),l,BOPath.Projection.pure_ready w q,r⟩
  | @recursive U f t r l =>
    obtain ⟨D,e⟩ := Option.isSome_iff_exists.mp ((Calc.Gen.descT_class U).mpr t)
    have d := Calc.Gen.descT_sound e
    rw [stem_eq,plainRank_iff (valid_iff.mpr d.block.root.valid)] at r
    have q := Raw.hasRankRaw_unique d.block.rank r
    refine ⟨.old (Compose.Tm.Ex.leaf ?_),q ▸ d.block⟩
    cases D with
    | low f' => rw [Calc.Gen.lowT_low e]; rfl
    | idx c =>
      exfalso
      have q : PointerCover.Stack.cnfVal εF c = f := epsilon_jump.normal.strictMono.injective q
      obtain ⟨gc,pc,w,f',t,rfl⟩ := d.ok
      have a := (Calc.le_sum_iff epsilon_jump gc.sorted (Calc.Gen.expr_eps w)
        (w.val_ge_coreBound epsilon_jump)).mpr le_rfl
      rw [q] at a
      obtain ⟨g,rfl⟩ := Compose.Tm.note_exists l
      exact absurd ((w.val_ge_coreBound epsilon_jump).trans a) (not_le.mpr (PointerCover.Stack.nonote_repr_lt_coreBound g))
  | mul _ _ p q => rw [← product_eq]; exact ⟨p.1.mul q.1,p.2.mul q.2⟩
  | pow _ _ l p q => rw [← layer_eq l]; exact ⟨p.1.power q.1 l,p.2.opow q.2 (List.length_pos_iff.mpr l)⟩
  | self _ l p => rw [← ready_eq]; exact ⟨p.1.self l,p.2.diagonal_rank (List.length_pos_iff.mpr l)⟩
  | @tower U x z _ l t p =>
    rw [tower_sup t,← advance_eq]
    refine ⟨p.1.next l,p.2.advance ?_⟩
    obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp (p.1 _ (Nat.lt_succ_self _))
    have r := expoG_reads s _ e
    rw [Raw.hasRankRaw_unique p.2.rank r.2.rank]
    simpa using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (r.pos l))
  | index _ _ b p q => rw [← index_eq]; exact ⟨index_ex s p.1 q.1 p.2 q.2 b,epsilon_add p.2 q.2⟩
  | @short U V a y _ _ b p q =>
    have y0 : 0 < y := by
      rcases eq_or_ne y 0 with rfl|h
      · exact absurd (by simpa using q.2.positive) (lt_irrefl (0:O))
      · exact pos_iff_ne_zero.mpr h
    rw [← short_eq]
    exact ⟨ExG.absorb s (fun k U A e => expoG_reads s k e) p.1 q.1 p.2 q.2
      (one_lt_omega0.trans_le (Ordinal.le_mul_left _ y0)) b,DotCrossRootGapLift.lift_act y0 q.2 p.2 (List.length_pos_iff.mpr (epsilon_nonempty p.2))⟩

/-- A further block, with some rank. -/
def Fur (U : Tape) : Prop := ∃ x, Further TreeBase U x

theorem root_tree : TreeBase Calc.rootZero := by
  obtain ⟨m,h⟩ := leaf_iff.mpr (.inr ⟨ε₀,by
    obtain ⟨x,h⟩ := Calc.Gen.Asm.zero
    exact assembled_iff.mpr (Raw.hasRankRaw_unique h.block.rank Calc.rootZero_block.rank ▸ h),eps_fix 0⟩)
  exact ⟨.leaf Calc.rootZero m,rfl,h⟩

theorem Fur.low {A : Tm} (h : Calc.Gen.lowTm U = some A) : Fur U := by
  unfold Calc.Gen.lowTm at h
  split at h
  next f e =>
    have d := (Calc.Gen.descT_sound e).block
    have v := valid_iff.mpr d.root.valid
    refine ⟨_,.recursive ((Calc.Gen.descT_class U).mp (by rw [e]; rfl)) (f:=f.repr) ?_ (Calc.Gen.note_lt f)⟩
    rw [stem_eq]
    exact (plainRank_iff v).mpr d.rank
  next => cases h

theorem Fur.index {V W : Tape} {f : NONote} {B : Tm} (p : Fur V) (q : Fur W) (r : Compose.Tm.Reads V (.ep f .z)) (s : Compose.Tm.Reads W B)
    (l : (ω:O)^Compose.Tm.val B < ε₀) : Fur (V ++ BOPath.Above.Product.placed epsStep W (BOPath.Above.Product.slot V)) := by
  obtain ⟨x,p⟩ := p
  obtain ⟨y,q⟩ := q
  obtain rfl := Raw.hasRankRaw_unique p.reads.2.rank r.2.rank
  obtain rfl := Raw.hasRankRaw_unique q.reads.2.rank s.2.rank
  rw [Compose.Tm.val_atom,eps_fix] at p
  rw [index_eq]; exact ⟨_,.index p q l⟩

theorem note_pow (f : NONote) : (ω:O)^f.repr < ε₀ :=
  ((opow_lt_opow_iff_right one_lt_omega0).mpr (Calc.Gen.note_lt f)).trans_eq (eps_fix 0)

open Compose.Tm in
theorem Fur.cut {rec : Tape → Option Tm} {A : Tm} (r : ∀ {U A}, rec U = some A → Reads U A) (s : ∀ {U A}, rec U = some A → Fur U)
    (h : cutAt rec U i = some A) : Fur U := by
  unfold cutAt at h
  dsimp only at h
  split at h
  next c =>
    have vp : U.take i ≠ [] := by
      intro e; have := congrArg List.length e; rw [List.length_take,List.length_nil] at this; omega
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · split at h
        next e =>
          obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨B,q,_⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨_,a⟩ := s p
          obtain ⟨_,b⟩ := s q
          rw [e,product_eq]; exact ⟨_,a.mul b⟩
        next => cases h
      · split at h
        next e =>
          obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨B,q,_⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨_,a⟩ := s p
          obtain ⟨_,b⟩ := s q
          rw [e,layer_eq vp]; exact ⟨_,a.pow b vp⟩
        next => cases h
    · split at h
      next e =>
        obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨B,q,h⟩ := Option.bind_eq_some_iff.mp h
        unfold indexTm at h
        split at h
        next f m hn _ =>
          rw [e]
          refine Fur.index (s p) (s q) (r p) (r q) ?_
          rw [nat_val hn]
          exact ((opow_lt_opow_iff_right one_lt_omega0).mpr ((natCast_lt_omega0 _).trans (omega0_lt_epsilon 0))).trans_eq (eps_fix 0)
        next => cases h
      next => cases h
  next => cases h

open DotCrossRootGapTermParse Compose.Tm in
theorem Fur.extra {rec : Tape → Option Tm} {A : Tm} (r : ∀ {U A}, rec U = some A → Compose.Tm.Reads U A) (s : ∀ {U A}, rec U = some A → Fur U)
    (h : extraCut rec U i = some A) : Fur U := by
  unfold extraCut at h
  dsimp only at h
  split at h
  next =>
    rcases orElse_cases h with h|h
    · split at h
      next e =>
        obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨B,q,h⟩ := Option.bind_eq_some_iff.mp h
        rw [e]
        have ra := r p
        have rb := r q
        obtain ⟨x,pf⟩ := s p
        obtain ⟨y,qf⟩ := s q
        unfold absorbedIndex at h
        split at h
        next f =>
          split at h
          next => cases h
          next bz =>
            obtain ⟨g,hg,_⟩ := Option.map_eq_some_iff.mp h
            have pos : 0 < val B := pos_iff_ne_zero.mpr fun z => bz (val_eq_zero z)
            obtain ⟨n,v⟩ := sub_spec rb.1 DotCrossRootGapCompile.oneT_ok.1
              (DotCrossRootGapCompile.oneT_ok.2.symm ▸ Order.one_le_iff_pos.mpr pos)
            rw [DotCrossRootGapCompile.oneT_ok.2,← noteOf_sound hg] at v
            obtain rfl := Raw.hasRankRaw_unique pf.reads.2.rank ra.2.rank
            obtain rfl := Raw.hasRankRaw_unique qf.reads.2.rank rb.2.rank
            rw [val_atom,eps_fix] at pf
            rw [← v,opow_add,opow_one] at qf
            rw [short_eq]
            refine ⟨_,.short pf qf ?_⟩
            rw [← opow_one_add]
            refine ((opow_lt_opow_iff_right one_lt_omega0).mpr ?_).trans_eq (eps_fix 0)
            have w := isPrincipal_add_omega0_opow (ε₀:O)
            rw [eps_fix] at w
            exact w (one_lt_omega0.trans (omega0_lt_epsilon 0)) (Calc.Gen.note_lt g)
        next => cases h
      next => cases h
    · split at h
      next e =>
        obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨B,q,h⟩ := Option.bind_eq_some_iff.mp h
        rw [e]
        unfold fullIndex at h
        split at h
        next f =>
          obtain ⟨g,hg,_⟩ := Option.map_eq_some_iff.mp h
          refine Fur.index (s p) (s q) (r p) (r q) ?_
          rw [← noteOf_sound hg]; exact note_pow g
        next => cases h
      next => cases h
  next => cases h

open Compose.Tm in
theorem Fur.selfAlt {rec : Tape → Option Tm} {A : Tm} (s : ∀ {U A}, rec U = some A → Fur U) (h : selfAlt rec U = some A) : Fur U := by
  unfold Compose.Tm.selfAlt at h
  split at h
  next e =>
    obtain ⟨B,p,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,a⟩ := s p
    rw [e.2,ready_eq]; exact ⟨_,a.self e.1⟩
  next => cases h

open Compose.Tm in
theorem Fur.nextAlt {rec : Tape → Option Tm} {A : Tm} (s : ∀ {U A}, rec U = some A → Fur U) (h : nextAlt rec U = some A) : Fur U := by
  unfold Compose.Tm.nextAlt at h
  split at h
  next e =>
    obtain ⟨B,p,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,a⟩ := s p
    rw [e.2,advance_eq]; exact ⟨_,a.tower e.1 (tower_lub _)⟩
  next => cases h

open Compose.Tm in
theorem Fur.expo : ∀ k {U : Tape} {A : Tm}, expo Calc.Gen.lowTm k U = some A → Fur U
  | 0,_,_,h => by cases h
  | k+1,U,A,h => by
    have ih := @Fur.expo k
    unfold Compose.Tm.expo at h
    split at h
    next e =>
      subst e
      exact ⟨1,.pointers (fun r m => (List.not_mem_nil m).elim) (valid_iff.mpr (stem_eq ▸ BOPath.Above.Product.unit.root.valid))
        ((plainRank_iff (valid_iff.mpr (stem_eq ▸ BOPath.Above.Product.unit.root.valid))).mpr (stem_eq ▸ BOPath.Above.Product.unit.rank))⟩
    split at h
    next e =>
      subst e
      obtain ⟨D,e⟩ := Option.isSome_iff_exists.mp ((Calc.Gen.descT_class _).mpr root_tree)
      have b := Calc.rootZero_block
      refine ⟨_,.recursive root_tree (f:=0) ?_ (epsilon_pos 0)⟩
      rw [stem_eq]
      exact (plainRank_iff (valid_iff.mpr b.root.valid)).mpr b.rank
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · rcases orElse_cases h with h|h
        · rcases orElse_cases h with h|h
          · unfold pureAlt at h
            split at h
            next e =>
              obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
              obtain ⟨v,p⟩ := Calc.pureOK_iff.mp b
              have l := Calc.links_iff.mp a
              obtain ⟨B,_,w⟩ := scoreTm_reads l v p
              rw [← stem_eq] at v p
              have w := w.2.rank
              rw [← stem_eq] at w
              exact ⟨_,.pointers ((pointers_iff v).mpr ⟨l,p⟩) (valid_iff.mpr v) ((plainRank_iff (valid_iff.mpr v)).mpr w)⟩
            next => cases h
          · exact Fur.selfAlt ih h
        · exact Fur.nextAlt ih h
      · obtain ⟨i,h⟩ := Calc.firstSome_some h
        exact Fur.cut (fun h => expo_reads (fun h => Calc.Gen.lowT_sound h) k h) ih h
    · exact Fur.low h

open Compose.Tm in
theorem Fur.expoG : ∀ k {U : Tape} {A : Tm}, DotCrossRootGapTermParse.expoG Calc.Gen.lowTm k U = some A → Fur U
  | 0,_,_,h => by cases h
  | k+1,U,A,h => by
    have ih := @Fur.expoG k
    unfold DotCrossRootGapTermParse.expoG at h
    rcases orElse_cases h with h|h
    · exact Fur.expo _ h
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · exact Fur.selfAlt ih h
      · exact Fur.nextAlt ih h
    · obtain ⟨i,h⟩ := Calc.firstSome_some h
      have r : ∀ {U A}, DotCrossRootGapTermParse.expoG Calc.Gen.lowTm k U = some A → Reads U A :=
        fun h => DotCrossRootGapTermParse.expoG_reads Calc.Gen.lowT_sound k h
      rcases orElse_cases h with h|h
      · exact Fur.cut r ih h
      · exact Fur.extra r ih h

/-- **The further blocks of the text, with their ranks, are the blocks that `gapT` reads.** -/
theorem further_iff : Further TreeBase U x ↔ ∃ A, gapT U = some A ∧ x = ω^Compose.Tm.val A := by
  constructor
  · intro h
    obtain ⟨e,b⟩ := h.reads
    obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp (e _ (Nat.lt_succ_self _))
    exact ⟨A,e,Raw.hasRankRaw_unique b.rank (Calc.Gen.gapT_reads e).2.rank⟩
  · rintro ⟨A,e,rfl⟩
    obtain ⟨x,h⟩ := Fur.expoG _ e
    rwa [Raw.hasRankRaw_unique h.reads.2.rank (Calc.Gen.gapT_reads e).2.rank] at h

/-! ## Agreement: blocks -/

theorem composed_iff {B L : Tape → Prop} (h : ∀ U, B U ↔ L U) : Composed B U ↔ Calc.Gen.BlkG L U := by
  constructor
  · intro c
    induction c with
    | basic b => exact .leaf ((h _).mp b)
    | mul _ _ u v => rw [← product_eq]; exact .mul u v
    | pow _ _ l u v => rw [← layer_eq l]; exact .pow u v l
    | self _ l u => rw [← ready_eq]; exact .self u l
  · intro c
    induction c with
    | leaf b => exact .basic ((h _).mpr b)
    | mul _ _ u v => rw [product_eq]; exact .mul u v
    | pow _ _ l u v => rw [layer_eq l]; exact .pow u v l
    | self _ l u => rw [ready_eq]; exact .self u l

/-- The blocks of `OrdP` are those of the library. -/
theorem blocksP_iff : Composed (BlocksZ TreeBase) U ↔ BlkM U := by
  constructor
  · intro c
    induction c with
    | basic b =>
      rcases b with b|⟨x,b⟩
      · exact .tree b
      · exact .asm (assembled_iff.mp b)
    | mul _ _ u v => rw [← product_eq]; exact .mul u v
    | pow _ _ l u v => rw [← layer_eq l]; exact .pow u v l
    | self _ l u => rw [← ready_eq]; exact .self u l
  · intro c
    induction c with
    | tree b => exact .basic (.inl b)
    | asm b => exact .basic (.inr ⟨_,assembled_iff.mpr b⟩)
    | mul _ _ u v => rw [product_eq]; exact .mul u v
    | pow _ _ l u v => rw [layer_eq l]; exact .pow u v l
    | self _ l u => rw [ready_eq]; exact .self u l

/-- The tapes reached by calls from some `T_n` are the cones of the chain of the library. -/
theorem inChain_iff : InChain P ↔ ∃ n, RawLiteralReach.Reaches (family epsStep n) P :=
  exists_congr fun n => by rw [reached_iff (T_valid n),T_eq]

theorem gap_some : (gapT U).isSome = true ↔ ∃ x, Further TreeBase U x := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨A,h⟩ => ⟨_,further_iff.mpr ⟨A,h,rfl⟩⟩,fun ⟨x,h⟩ => (further_iff.mp h).imp fun _ h => h.1⟩

theorem blocksC_leaf (U : Tape) : BlocksC TreeBase U ↔ Calc.Gen.LeafC U := by
  have q : ((∀ r ∈ U, BlockRow r) ∧ InChain (stem ++ U)) ↔ Calc.Gen.ConeB U := by
    rw [inChain_iff,stem_eq]
    exact and_congr_left fun _ => forall₂_congr fun r _ => blockRow_iff r
  constructor
  · rintro (((h|⟨x,h⟩)|h)|h)
    exacts [.tree h,.asm (assembled_iff.mp h),.gap (gap_some.mpr h),.cone (q.mp h)]
  · rintro (h|h|h|h)
    exacts [.inl (.inl (.inl h)),.inl (.inl (.inr ⟨_,assembled_iff.mpr h⟩)),.inl (.inr (gap_some.mp h)),.inr (q.mpr h)]

/-- The blocks of `OrdC` are those of the library. -/
theorem blocksC_iff : Composed (BlocksC TreeBase) U ↔ BlkC U := composed_iff blocksC_leaf

/-! ## Agreement: the classes -/

open LogicUnity.CrossRepo.RoadCrossRoot.Joint (JointInput)

/-- **The class `OrdP` of the text over the recursive class is that of the library.** -/
theorem classP_iff : ClassP TreeBase P ↔ OrdP P := by
  constructor
  · intro h
    unfold ClassP at h
    induction h with
    | block h => rw [stem_eq]; exact .block (blocksP_iff.mp h)
    | tape h => exact h.elim
    | without5 v h => exact .clear (valid_iff.mp v) ((without5_iff v).mp h)
    | sum _ _ s i p q => rw [sum_eq]; exact .add p q ((stable_iff (valid_iff.mpr p.valid)).mp s) (isolated_iff.mp i)
    | pointer _ s i l p =>
      rw [pointer_eq]
      exact .times p ((stable_iff (valid_iff.mpr p.valid)).mp s) (isolated_iff.mp i) (List.length_pos_iff.mpr l)
    | back v l _ q => exact .back q (valid_iff.mp v) ((leads_iff (valid_iff.mp v)).mp l)
  · intro h
    unfold ClassP
    induction h with
    | block h => rw [← stem_eq]; exact .block (blocksP_iff.mpr h)
    | clear v c => exact .without5 (valid_iff.mpr v) ((without5_iff (valid_iff.mpr v)).mpr c)
    | add u v s i p q => rw [← sum_eq]; exact .sum p q ((stable_iff (valid_iff.mpr u.valid)).mpr s) (isolated_iff.mpr i)
    | times u s i l p =>
      rw [← pointer_eq]
      exact .pointer p ((stable_iff (valid_iff.mpr u.valid)).mpr s) (isolated_iff.mpr i) (List.length_pos_iff.mp l)
    | back _ v w q => exact .back (valid_iff.mpr v) ((leads_iff v).mpr w) q

section
variable {B W : Tape → Prop}

theorem over_joint (hb : ∀ U, B U → JointInput W (stem ++ U)) (hc : ∀ P, DotCrossRootJunkWord.Clear P → W P)
    (h : Over B InChain P) : JointInput W P := by
  induction h with
  | block h => exact hb _ h
  | tape h => exact .path (inChain_iff.mp h).choose_spec
  | without5 v h => exact .extra (valid_iff.mp v) (hc _ ((without5_iff v).mp h))
  | sum _ _ s i p q => rw [sum_eq]; exact .add p q ((stable_iff (valid_iff.mpr p.valid)).mp s) (isolated_iff.mp i)
  | pointer _ s i l p =>
    rw [pointer_eq]
    exact .times p ((stable_iff (valid_iff.mpr p.valid)).mp s) (isolated_iff.mp i) (List.length_pos_iff.mpr l)
  | back v l _ q => exact .back q (valid_iff.mp v) ((leads_iff (valid_iff.mp v)).mp l)

theorem joint_over (hb : ∀ U, BlocksZ TreeBase U → B U) (hw : ∀ P, RawBLPWellFormed.Valid P → W P → Over B InChain P)
    (h : JointInput W P) : Over B InChain P := by
  induction h with
  | mixed r =>
    obtain ⟨U,rfl,t⟩ := Calc.Gen.mixed_tree r
    rw [← stem_eq]; exact .block (hb _ (.inl t))
  | path r => exact .tape (inChain_iff.mpr ⟨_,r⟩)
  | pure v q => exact .without5 (valid_iff.mpr v) ((without5_iff (valid_iff.mpr v)).mpr (Calc.Gen.pure_clear v q))
  | block h => rw [← stem_eq]; exact .block (hb _ (.inr ⟨_,assembled_iff.mpr h⟩))
  | extra v h => exact hw _ v h
  | add u v s i p q => rw [← sum_eq]; exact .sum p q ((stable_iff (valid_iff.mpr u.valid)).mpr s) (isolated_iff.mpr i)
  | times u s i l p =>
    rw [← pointer_eq]
    exact .pointer p ((stable_iff (valid_iff.mpr u.valid)).mpr s) (isolated_iff.mpr i) (List.length_pos_iff.mp l)
  | back _ v w q => exact .back (valid_iff.mpr v) ((leads_iff v).mpr w) q

theorem wide_over (hb : ∀ U, BlocksK TreeBase U → B U) (v : RawBLPWellFormed.Valid P) (h : Calc.Gen.WideK P) : Over B InChain P := by
  rcases h with ⟨U,rfl,t⟩|c|⟨e,g⟩
  · rw [← stem_eq]; exact .block (hb _ (.inl (.inl t)))
  · exact .without5 (valid_iff.mpr v) ((without5_iff (valid_iff.mpr v)).mpr c)
  · rw [e,← stem_eq]; exact .block (hb _ (.inr (gap_some.mp g)))
end

/-- **The class `OrdK` of the text over the recursive class is that of the library.** -/
theorem classK_iff : ClassK TreeBase P ↔ OrdK P := by
  refine ⟨over_joint ?_ fun _ c => .inr (.inl c),joint_over (fun _ h => .inl h) fun _ v h => wide_over (fun _ h => h) v h⟩
  intro U h
  have l := (blocksC_leaf U).mp (.inl h)
  rw [stem_eq]; exact l.ordK

/-- **The class `OrdC` of the text over the recursive class is that of the library.** -/
theorem classC_iff : ClassC TreeBase P ↔ OrdC P := by
  refine ⟨over_joint ?_ fun _ c => .inl (.inr (.inl c)),joint_over (fun _ h => .basic (.inl (.inl h))) ?_⟩
  · intro U h
    rw [stem_eq]; exact (blocksC_iff.mp h).ordC
  · rintro P v (h|⟨U,rfl,h⟩)
    · exact wide_over (fun _ h => .basic (.inl h)) v h
    · rw [← stem_eq]; exact .block (blocksC_iff.mpr h)

theorem ClassP.valid (h : ClassP TreeBase P) : Valid P := valid_iff.mpr (classP_iff.mp h).valid
theorem ClassK.valid (h : ClassK TreeBase P) : Valid P := valid_iff.mpr (classK_iff.mp h).valid
theorem ClassC.valid (h : ClassC TreeBase P) : Valid P := valid_iff.mpr (classC_iff.mp h).valid

/-- `OrdC` contains both classes, and each of them contains the joint class. -/
theorem class_order : (Joint TreeBase P → ClassP TreeBase P ∧ ClassK TreeBase P) ∧ (ClassP TreeBase P ∨ ClassK TreeBase P → ClassC TreeBase P) := by
  rw [joint_iff,classP_iff,classK_iff,classC_iff]
  exact ⟨fun h => ⟨h.toP,h.toK⟩,fun h => h.elim (·.toC) (·.toC)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.further_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classP_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classK_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.classC_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.class_order
