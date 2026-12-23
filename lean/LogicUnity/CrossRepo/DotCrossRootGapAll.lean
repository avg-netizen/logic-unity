import LogicUnity.CrossRepo.RoadCrossRootSymName
import LogicUnity.CrossRepo.RoadCrossRootEpsilonPath
/-! CROSS-ROOT: absorbed epsilon instruction, arbitrary Cantor indices below epsilon zero, and complete names for the iterated closing descriptions. See the dated inbox memo for scope. -/

-- PART Scalar
set_option maxHeartbeats 1500000
namespace LogicUnity.CrossRepo.DotCrossRootGapScalar
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Product
open RoadCrossRoot.Calc
open BOGainMultiplication (stub)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- The placed segment with its first base instruction absorbed. -/
def t0 (j : ℕ) : Pat := [stub j]

def seg (V : Pat) := placed t0 V

theorem t0_segment : Segment t0 := by
  refine ⟨fun _ _ => ⟨[],rfl⟩,?_⟩
  intro j g c e l d
  simp [t0,stub,liftAt,mapRow,sh,show 3<c by omega,show 4<c by omega,
    show ¬j<c by omega,show ¬j+1<c by omega]
  omega

theorem seg_segment (V : Pat) : Segment (seg V) := t0_segment.placed V

theorem ready_eq (U : Pat) : U ++ t0 (slot U) = ready U := rfl

theorem shift_eq (U V : Pat) :
    U ++ seg V (slot U) = layer (slot U-3) (ready U) V := by
  rw [seg,place_at,ready_eq]

/-- The rank parameter of the absorbed segment is the left quotient
by omega at every nonempty power block. The empty block is the
literal stub and has its separate scalar. -/
noncomputable def phi (a b : O) : O :=
  if b=1 then (ε_ a)^(ε_ a) else ε_ (a+b/ω)

theorem phi_unit (a : O) : phi a 1 = (ε_ a)^(ε_ a) := by simp [phi]

theorem phi_mul {a q : O} (p : 0<q) :
    phi a (ω*q) = ε_ (a+q) := by
  have h : (1:O) < ω*q := one_lt_omega0.trans_le
    (Ordinal.le_mul_left _ p)
  rw [phi,if_neg h.ne',Ordinal.mul_div_cancel _ omega0_ne_zero]

theorem power_split {b : O} (h : ∃ e : O, b=ω^e) :
    b=1 ∨ ∃ q : O,0<q ∧ b=ω*q := by
  obtain ⟨e,rfl⟩ := h
  rcases eq_or_ne e 0 with rfl|ne
  · exact .inl (opow_zero _)
  have l : (1:O)≤e := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ne)
  refine .inr ⟨ω^(e-1),opow_pos _ omega0_pos,?_⟩
  calc
    (ω:O)^e = ω^(1+(e-1)) := by rw [Ordinal.add_sub_cancel_of_le l]
    _ = ω^1*ω^(e-1) := opow_add _ _ _
    _ = ω*ω^(e-1) := by rw [opow_one]

theorem block_split {V : Pat} {b : O} (h : Block V b) :
    b=1 ∨ ∃ q : O,0<q ∧ b=ω*q :=
  power_split (RankLinked.ofBlock h).power

theorem phi_unit_low (a : O) : ε_ a ≤ phi a 1 := by
  rw [phi_unit]
  calc
    ε_ a = (ε_ a)^1 := (opow_one _).symm
    _ ≤ (ε_ a)^(ε_ a) := opow_le_opow_right (epsilon_pos _) (Order.one_le_iff_pos.mpr (epsilon_pos _))

theorem phi_unit_high (a : O) : phi a 1 ≤ ε_ (a+1) := by
  rw [phi_unit]
  have l := (isNormal_veblen 1).strictMono (lt_add_one a)
  exact (opow_le_opow_right (epsilon_pos _) l.le).trans (at_epsilon (eps_range _ ) l)

/-- Only the real linked power spectrum is needed for continuity.
This is not an assumption of normality of the piecewise scalar
on arbitrary ordinals. -/
theorem phi_sup (a : O) (g : ℕ → O)
    (h : ∀ n,g n=1 ∨ ∃ q : O,0<q ∧ g n=ω*q)
    (l : 1 < ⨆ n,g n) :
    phi a (⨆ n,g n) = ⨆ n,phi a (g n) := by
  let q : ℕ → O := fun n=>g n/ω
  have hq : ∀ n,g n=1 ∧ q n=0 ∨ 0<q n ∧ g n=ω*q n := by
    intro n
    rcases h n with e|⟨b,p,e⟩
    · exact .inl ⟨e,by dsimp [q]; rw [e,div_eq_zero_of_lt one_lt_omega0]⟩
    · have v : q n=b := by dsimp [q]; rw [e,Ordinal.mul_div_cancel _ omega0_ne_zero]
      exact .inr ⟨v.symm ▸ p,by rw [v,e]⟩
  obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.mp l
  have mp : 0<q m := ((hq m).resolve_left (fun e=>hm.ne' e.1)).1
  have Q : 0<⨆ n,q n := mp.trans_le (Ordinal.le_iSup _ m)
  have eq : (⨆ n,g n)=ω*(⨆ n,q n) := by
    rw [Ordinal.mul_iSup]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro n
      rcases hq n with e|e
      · rw [e.1]
        exact (one_lt_omega0.trans_le (Ordinal.le_mul_left _ mp)).le.trans
          (Ordinal.le_iSup _ m)
      · rw [e.2];exact Ordinal.le_iSup _ n
    · exact Ordinal.iSup_le fun n => by
        rcases hq n with e|e
        · rw [e.2,mul_zero];exact zero_le
        · rw [←e.2];exact Ordinal.le_iSup _ n
  have map : ε_ (⨆ n,a+q n) = ⨆ n,ε_ (a+q n) :=
    (isNormal_veblen (1:O)).map_iSup bddAbove_of_small
  rw [eq,phi_mul Q,Ordinal.add_iSup,map]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    have hn : ε_ (a+q n) ≤ phi a (g n) := by
      rcases hq n with e|e
      · rw [e.1,e.2,add_zero];exact phi_unit_low a
      · rw [e.2,phi_mul e.1]
    exact hn.trans (Ordinal.le_iSup _ n)
  · apply Ordinal.iSup_le
    intro n
    rcases hq n with e|e
    · rw [e.1]
      calc
        phi a 1 ≤ ε_ (a+1) := phi_unit_high a
        _ ≤ ε_ (a+q m) := (isNormal_veblen (1:O)).monotone
          ((isNormal_add_right a).monotone (Order.one_le_iff_pos.mpr mp))
        _ ≤ ⨆ n,ε_ (a+q n) := Ordinal.le_iSup _ m
    · rw [e.2,phi_mul e.1];exact Ordinal.le_iSup _ n

#print axioms phi_sup
#print axioms block_split
#print axioms shift_eq
end LogicUnity.CrossRepo.DotCrossRootGapScalar

-- PART Lift
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootGapLift
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Product
open RoadCrossRoot.Calc DotCrossRootGapScalar
open BOGainMultiplication (stub)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {U V D W P : Pat} {a b c : O} {r : Row×ℕ}

def LiftSmaller (P : Pat) : Prop :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c → ∀ ⦃X⦄, StepR rawStep X P →
    Reaches X (stem++W) →
    ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (ε_ a) → 0<U.length →
      Block (U++seg W (slot U)) (phi a c)

theorem LiftSmaller.short (ih : LiftSmaller P) (k : Block W c)
    (e : Reaches P (stem++W)) (ne : P≠stem++W)
    (h : Block U (ε_ a)) (l : 0<U.length) : Block (U++seg W (slot U)) (phi a c) := by
  cases e with
  | refl => exact False.elim (ne rfl)
  | tail w r => exact ih k r w h l

theorem LiftSmaller.prev (ih : LiftSmaller P) (h : Block U (ε_ a)) (l : 0<U.length) :
    Prev (slot U-3) (ready U) (phi a) P := by
  intro W c k X e z
  rw [←shift_eq]
  exact ih k e z h l

theorem unit_lift (h : Block U (ε_ a)) (l : 0<U.length) :
    Block (U++seg [] (slot U)) (phi a 1) := by
  have p := h.diagonal_rank l
  rw [shift_eq,phi_unit]
  simpa [layer,relabel,ready,Product.diagonal] using p

theorem segment_atom (j : ℕ) (g : 4<j) : seg [nodeRow 3 4] j = epsStep j := by
  have e : 3+(j-3)=j := by omega
  simp [seg,Product.placed,t0,epsStep,relabel,mapRow,nodeRow,jump,sh,e,
    show j≠0 by omega,show j-4+1=j-3 by omega] <;> omega

theorem first_lift (k : Block (D++[nodeRow 3 (slot D)]) b)
    (ih : LiftSmaller (stem++(D++[nodeRow 3 (slot D)])))
    (h : Block U (ε_ a)) (l : 0<U.length) : Block (U++seg (D++[nodeRow 3 (slot D)]) (slot U)) (phi a b) := by
  obtain ⟨c,j,e⟩ := k.prefix
  have ne : stem++(D++[nodeRow 3 (slot D)])≠stem++D := by
    intro eq
    have := congrArg List.length eq
    simp at this
  have small : ∀ {X : Pat} {z : O}, Block X (ε_ z) → 0<X.length →
      Block (X++seg D (slot X)) (phi z c) := fun f n=>ih.short j e ne f n
  have bE := hasRankRaw_unique k.rank j.first.rank
  rcases block_split j with cE|⟨q,qp,cE⟩
  · have d : D=[] := by
      by_contra n
      exact (j.large (List.length_pos_iff.mpr n)).ne cE.symm
    subst D
    rw [bE,cE,one_mul,show (ω:O)=ω*1 by rw [mul_one],phi_mul zero_lt_one]
    change Block (U++seg [nodeRow 3 4] (slot U)) (ε_ (a+1))
    rw [segment_atom _ (slot_gt l)]
    exact base_step.step h l
  · have F : Acts (seg D) (fun z=>ε_ z) q := by
      intro X z f n
      change Block (X++seg D (slot X)) (ε_ (z+q))
      rw [←phi_mul (a:=z) qp,←cE]
      exact small f n
    rw [bE,cE,mul_assoc,phi_mul (mul_pos qp omega0_pos)]
    rw [seg,Product.place_first t0_segment l]
    exact (seg_segment D).close_rank F base_step.normal h l

theorem later_lift {p i : ℕ} (k : Block (D++[nodeRow p i]) b)
    (lo : 4 ≤ p) (fit : p < slot D) (big : 4 ≤ i)
    (ih : LiftSmaller (stem++(D++[nodeRow p i])))
    (h : Block U (ε_ a)) (l : 0<U.length) : Block (U++seg (D++[nodeRow p i]) (slot U)) (phi a b) := by
  have base : Block (ready U) ((ε_ a)^(ε_ a)) := h.diagonal_rank l
  have hist := ih.prev h l
  obtain ⟨_,j,_⟩ := k.prefix
  obtain ⟨z,g⟩ := node_tags (pivot:=slot U-3) (U:=ready U) (D:=D) (by omega : 3≤p) big
  obtain ⟨f,q,rfl,e,r⟩ := rank_lim z k.rank
  have match' := fun m => later_calls (pivot:=slot U-3) base j.root.valid j.linked lo fit big (m+1)
  have hf : ∀ m,f m=1 ∨ ∃ y : O,0<y ∧ f m=ω*y := by
    intro m
    obtain ⟨W,eW,_,lk⟩ := match' m (q m) (e m)
    have sw : rawStep (stem++(D++[nodeRow p i])) m = some (q m) := by
      simpa [rawStep,z] using e m
    exact block_split (V:=W) ⟨lk,eW ▸ k.root.child sw,eW ▸ r m⟩
  choose w step safe ranked using fun m=>hist.matched (m:=m) k.root (r m)
    (by simpa [rawStep,z] using e m) (e m) (match' m)
  rw [shift_eq]
  apply assemble base k (limit_free g fun m=>⟨_,step m,safe m⟩)
  rw [phi_sup a f hf (k.large (by simp))]
  exact .lim _ w g step ranked

theorem build (k : Block V b) (ih : LiftSmaller (stem++V))
    (h : Block U (ε_ a)) (l : 0<U.length) : Block (U++seg V (slot U)) (phi a b) := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · rw [hasRankRaw_unique k.rank unit.rank]
    exact unit_lift h l
  have v := k.root.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
  · rw [shift_eq]
    exact transfer_m (show Block (ready U) ((ε_ a)^(ε_ a)) from h.diagonal_rank l)
      k z (ih.prev h l)
  rcases lo.eq_or_lt with e|e
  · subst p
    exact first_lift k ih h l
  · exact later_lift k (by omega) fit (by simp) ih h l

private theorem accessible (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem++V) →
      ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (ε_ a) → 0<U.length →
        Block (U++seg V (slot U)) (phi a b) := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl =>
      intro U a h l
      exact build k (fun W c q X e z => ih X e q z) h l
    | tail w e => exact ih _ e k w

theorem lift_rank (k : Block V b) (h : Block U (ε_ a)) (l : 0<U.length) :
    Block (U++seg V (slot U)) (phi a b) :=
  accessible (raw_calls_accessible k.rank) k (.refl _) h l

theorem lift_act {q : O} (qp : 0<q) (k : Block V (ω*q)) :
    Acts (seg V) (fun a=>ε_ a) q := by
  intro U a h l
  change Block (U++seg V (slot U)) (ε_ (a+q))
  rw [←phi_mul (a:=a) qp]
  exact lift_rank k h l

#print axioms lift_rank
#print axioms lift_act
end LogicUnity.CrossRepo.DotCrossRootGapLift

-- PART Emit
set_option maxHeartbeats 1500000
namespace LogicUnity.CrossRepo.DotCrossRootGapEmit
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawAffineTransient
open BOPath BOPath.Above BOPath.Above.Product
open RoadCrossRoot.Calc RoadCrossRoot.Compose RoadCrossRoot.Compose.Tm
open DotCrossRootGapScalar DotCrossRootGapLift
open BOGainMultiplication (stub)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {U V B X : Pat} {a b x y : O}

/-- Rank-index digits are weighted by a single leading omega in the
source block. The absorbed segment removes exactly that weight. -/
inductive QFits : Pat → Digits → O → Prop
  | nil (B : Pat) : QFits B [] 0
  | cons {B X : Pat} {x y : O} {k : ℕ} {ds : Digits} :
      0<x → Block X (ω*x) → InPlace B (initial X) → QFits X ds y →
      QFits B ((X,k)::ds) (x*(k:O)+y)

def emit : Pat → Digits → Pat
  | U,[] => U
  | U,(X,k)::ds => emit (Product.sequence U (seg X (slot U)) k) ds

theorem emit_prefix (U : Pat) (ds : Digits) : U <+: emit U ds := by
  induction ds generalizing U with
  | nil => exact List.prefix_refl _
  | cons hd ds ih =>
    obtain ⟨X,k⟩ := hd
    exact List.IsPrefix.trans (List.prefix_append ..) (ih _)

theorem seg_inplace (h : Block U (ε_ a)) (l : 0<U.length) (r : Block B b)
    (d : InPlace B X) : InPlace (U++seg B (slot U)) (U++seg X (slot U)) := by
  rw [shift_eq,shift_eq]
  exact InPlace.layered (show Block (ready U) ((ε_ a)^(ε_ a)) from h.diagonal_rank l) d r

theorem digit (h : Block U (ε_ a)) (l : 0<U.length) (r : Block B b) (xp : 0<x)
    (v : Block X (ω*x)) (d : InPlace B (initial X)) (k : ℕ) :
    let W := Product.sequence U (seg X (slot U)) k
    Block W (ε_ (a+x*(k:O))) ∧ 0<W.length ∧
      InPlace (U++seg B (slot U)) (W++seg X (slot W)) := by
  have s := seg_segment X
  have act := lift_act xp v
  refine ⟨s.repeat_rank act h l k,by simp only [Product.sequence,List.length_append];omega,?_⟩
  have down := seg_inplace h l r d
  change InPlace _ (U++placed t0 (initial X) (slot U)) at down
  rw [initial,Product.place_first t0_segment l] at down
  refine down.trans (inplace_close (act h l) (s.pos (slot_gt l)) l k ?_)
  refine .pre ?_ (.refl _)
  have u : k+1 ≤ 2^(k+1) := (Nat.lt_two_pow_self (n:=k+1)).le
  have w := sequence_mono (U:=U) (V:=seg X (slot U)) u
  rw [s.repeat_step l k] at w
  exact w

theorem QFits.place {ds : Digits} (f : QFits B ds x) (h : Block U (ε_ a))
    (l : 0<U.length) (r : Block B b) :
    Block (emit U ds) (ε_ (a+x)) ∧ InPlace (U++seg B (slot U)) (ready (emit U ds)) := by
  induction f generalizing U a b with
  | nil B =>
    rw [emit,add_zero]
    exact ⟨h,.pre (ready_prefix (seg_segment B) l) (.refl _)⟩
  | @cons B X x y k ds xp v d f ih =>
    obtain ⟨p,m,z⟩ := digit h l r xp v d k
    obtain ⟨u,w⟩ := ih p m v
    rw [emit,←add_assoc]
    exact ⟨u,z.trans w⟩

/-- The first row of a nonempty linked block is its atom. The upper
alternative is impossible in slot 4 because its copy cut would
start at or above 4 and end at or below 4. -/
theorem block_fronted (h : Block B b) (l : 0<B.length) : fronted B := by
  obtain ⟨t,D,rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp l)
  obtain ⟨z,hz⟩ := blockOfPrefix (U:=[t]) h ⟨D,rfl⟩
  have v := rowAt_last (show Valid ((stem:Pat)++[t]) from hz.root.valid)
  have vt : RowAt 4 t := by simpa only [stem_len] using v
  rcases Form.view vt (hz.linked t (by simp)) with u|⟨p,lo,fit,rfl⟩
  · have m := u.cut vt
    have n := RawBLPWellFormed.cuts vt
    omega
  · have e : p=3 := by omega
    subst p
    exact ⟨D,rfl⟩

theorem seg_mono {B X : Pat} (j : ℕ) (h : X<+:B) : seg X j <+:seg B j := by
  obtain ⟨Y,rfl⟩ := h
  exact ⟨relabel (j-3) (j-4+(t0 j).length) Y,by simp [seg,Product.placed,relabel,List.append_assoc]⟩

theorem advance_prefix (h : Block B b) (bl : 0<B.length) (ul : 0<U.length) :
    Product.advance U <+: U++seg B (slot U) := by
  have p := seg_mono (slot U) (block_fronted h bl)
  rw [segment_atom _ (slot_gt ul)] at p
  have e : Product.advance U = U++epsStep (slot U) := by
    simp only [Product.advance,closeAt,slot_add,List.length_singleton,epsStep,
      List.append_assoc,List.cons_append,List.nil_append]
  rw [e]
  exact (List.prefix_append_right_inj _).mpr p

/-- The emitter gives a full epsilon successor instruction as a spare,
not merely a stub. This supports subsequent arbitrary-power naming. -/
theorem QFits.advance {ds : Digits} (f : QFits B ds x) (h : Block U (ε_ a))
    (l : 0<U.length) (r : Block B b) (bl : 0<B.length) :
    Block (emit U ds) (ε_ (a+x)) ∧ InPlace (U++seg B (slot U)) (Product.advance (emit U ds)) := by
  induction f generalizing U a b with
  | nil B =>
    rw [emit,add_zero]
    exact ⟨h,.pre (advance_prefix r bl l) (.refl _)⟩
  | @cons B X x y k ds xp v d f ih =>
    obtain ⟨p,m,z⟩ := digit h l r xp v d k
    have xl : 0<X.length := by
      by_contra! n
      obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero n)
      have rank := hasRankRaw_unique v.rank unit.rank
      exact (one_lt_omega0.trans_le (Ordinal.le_mul_left _ xp)).ne' rank
    obtain ⟨u,w⟩ := ih p m v xl
    rw [emit,←add_assoc]
    exact ⟨u,z.trans w⟩

/-- The actual six-call route to the whole absorbed small-index library. -/
theorem library_walk :
    clips (stem++factorRows) [7,7,7,7,7,8] =
      some (stem++(rootZero++seg rootZero (slot rootZero))) := by decide

theorem library_place : InPlace factorRows (rootZero++seg rootZero (slot rootZero)) := by
  have h := clips_reach factor_block.root library_walk
  have linked : Linked (rootZero++seg rootZero (slot rootZero)) := by
    rw [shift_eq]
    exact Linked.cat.mpr ⟨(show Block (ready rootZero) ((ε_ 0)^(ε_ 0)) from
      rootZero_block.diagonal_rank (by decide)).linked,rootZero_block.linked.place _ _⟩
  exact inplace_complete _ (raw_calls_accessible factor_block.rank) factor_block (.refl _) linked h

theorem zero_place : InPlace factorRows rootZero :=
  .pre ⟨[([5,6,7,8],1),nodeRow 6 8],rfl⟩ (.refl _)

#print axioms QFits.place
#print axioms QFits.advance
#print axioms library_walk
#print axioms library_place
end LogicUnity.CrossRepo.DotCrossRootGapEmit

-- PART Compile
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootGapCompile
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Product BOPath.Above.Words PointerCover.Stack
open BOPath.Successor Mixed.Normal
open RoadCrossRoot.Calc RoadCrossRoot.Compose RoadCrossRoot.Compose.Tm RoadCrossRoot.Walk
open DotCrossRootGapScalar DotCrossRootGapLift DotCrossRootGapEmit
open scoped Ordinal
private abbrev O := Ordinal.{0}

def oneT : Tm := .pw .z .z

theorem oneT_ok : Nf oneT ∧ val oneT=1 := by simp [oneT,Nf,val]

def digitBlock (e : ONote) : Pat := pTape (add oneT (ofNote e))

theorem digitBlock_ok {e : ONote} (h : e.NF) :
    Block (digitBlock e) (ω*(ω:O)^e.repr) ∧ InPlace factorRows (initial (digitBlock e)) := by
  obtain ⟨n,v⟩ := add_spec oneT_ok.1 (ofNote_spec h).1
  rw [oneT_ok.2,(ofNote_spec h).2] at v
  have s : 1+e.repr < ε₀ := by
    have k := isPrincipal_add_omega0_opow (ε₀:O)
    rw [eps_fix 0] at k
    exact k (one_lt_omega0.trans (omega0_lt_epsilon 0)) (note_small e)
  have lp : val (add oneT (ofNote e)) < powerLimit := by
    rw [v]
    exact s.trans_le (base_step.normal.monotone (show 0≤(ω:O)^ω from zero_le))
  refine ⟨?_,pTape_place n lp⟩
  unfold digitBlock
  have w := pTape_block n lp
  rwa [v,opow_add,opow_one] at w

def digits : ONote → Digits
  | .zero => []
  | .oadd e n r => (digitBlock e,n)::digits r

theorem digits_fit : ∀ {f : ONote} {B : Pat} {b : O}, f.NF → f.repr<b →
    Block B (ω*b) → InPlace factorRows B → QFits B (digits f) f.repr
  | .zero,_,_,_,_,_,_ => .nil _
  | .oadd e n r,B,b,h,l,k,d => by
    obtain ⟨v,t⟩ := digitBlock_ok h.fst
    have le : (ω:O)^e.repr ≤ (ONote.oadd e n r).repr :=
      (Ordinal.le_mul_left _ (by exact_mod_cast n.pos)).trans le_self_add
    have lt := le.trans_lt l
    have p := initial_below factor_block k v d t
      ((isNormal_mul_right omega0_pos).strictMono lt)
    have z := digits_fit h.snd h.snd'.repr_lt v t.forget
    exact .cons (opow_pos _ omega0_pos) v p z

theorem omega_eps0 : (ω:O)*ε₀=ε₀ := by
  calc
    ω*ε₀ = (ω:O)^1*ω^ε₀ := by rw [opow_one,eps_fix 0]
    _ = (ω:O)^(1+ε₀) := (opow_add ω 1 ε₀).symm
    _ = ε₀ := by rw [one_add_of_omega0_le (omega0_lt_epsilon 0).le,eps_fix 0]

/-- The rank of the complete absorbed library, not just its cofinal
finite sublibraries. -/
theorem library_rank : Block (rootZero++seg rootZero (slot rootZero)) (ε_ ε₀) := by
  have k : Block rootZero ((ω:O)*ε₀) := omega_eps0.symm ▸ rootZero_block
  have r := lift_act (epsilon_pos 0) k rootZero_block (by decide)
  rwa [zero_add] at r

def edgeName (fuel : ℕ) : Option CutAddr :=
  endpointE epsStep fuel (stem++(rootZero++seg rootZero (slot rootZero)))

theorem edgeName_sound {fuel : ℕ} {i : CutAddr} (h : edgeName fuel=some i) :
    denotesE epsStep i (ε_ ε₀) := endpointE_rank epsilon_jump h library_rank.rank

theorem edgeName_total : Some' edgeName := by
  have d : InPlace (ceilingRows epsStep 0) (rootZero++seg rootZero (slot rootZero)) :=
    .pre (List.prefix_append ..) library_place
  exact endpointE_halts epsilon_jump (d.reaches (ceiling_block (support epsilon_jump 0)))

def tape (f : NONote) : Pat := emit rootZero (digits f.1)

theorem tape_ok (f : NONote) :
    Block (tape f) (ε_ f.repr) ∧ InPlace factorRows (initial (tape f)) := by
  have k : Block rootZero ((ω:O)*ε₀) := omega_eps0.symm ▸ rootZero_block
  have d := digits_fit f.2 (note_small f.1) k zero_place
  obtain ⟨p,q⟩ := d.place rootZero_block (by decide) k
  rw [zero_add] at p
  exact ⟨p,library_place.trans (q.trans (ready_initial p
    (rootZero_front.trans (emit_prefix _ _))))⟩

theorem tape_spare (f : NONote) :
    Block (tape f) (ε_ f.repr) ∧ InPlace factorRows (Product.advance (tape f)) := by
  have k : Block rootZero ((ω:O)*ε₀) := omega_eps0.symm ▸ rootZero_block
  have d := digits_fit f.2 (note_small f.1) k zero_place
  obtain ⟨p,q⟩ := d.advance rootZero_block (by decide) k (by decide)
  rw [zero_add] at p
  exact ⟨p,library_place.trans q⟩

/-- Actual accepted walk, constructed from the Cantor index, without a
search over alternative tape codes. Covers every NONote, hence every
low epsilon description of the iterated-closing calculus. -/
def name (fuel : ℕ) (f : NONote) : Option CutAddr :=
  endpointE epsStep fuel (stem++tape f)

theorem name_sound {fuel : ℕ} {f : NONote} {i : CutAddr} (h : name fuel f=some i) :
    denotesE epsStep i (ε_ f.repr) :=
  endpointE_rank epsilon_jump h (tape_ok f).1.rank

theorem name_total (f : NONote) : Some' (fun fuel=>name fuel f) := by
  have p := tape_ok f
  have d : InPlace (ceilingRows epsStep 0) (tape f) :=
    .pre (List.prefix_append ..) p.2.forget
  exact endpointE_halts epsilon_jump (d.reaches (ceiling_block (support epsilon_jump 0)))

def nameD' (fuel : ℕ) : Desc → Option CutAddr
  | .low f => name fuel f
  | .tail w s => nameD fuel (.tail w s)

theorem nameD'_sound {D : Desc} (ok : D.Ok) {fuel : ℕ} {i : CutAddr}
    (h : nameD' fuel D=some i) : denotesE epsStep i D.rank := by
  cases D with
  | low f => exact name_sound h
  | tail w s => exact nameD_sound ok h

theorem nameD'_total {D : Desc} (ok : D.Ok) : Some' (fun fuel=>nameD' fuel D) := by
  cases D with
  | low f => exact name_total f
  | tail w s =>
    obtain ⟨c,⟨N,hit⟩,_⟩ :=
      tailName_hits epsilon_jump core_fixed ok.1.2.2 ok.1.2.1 ok.2.1 ok.2.2
    refine ⟨N,fun fuel hf => ?_⟩
    dsimp only
    rw [nameD',nameD,(tailName epsStep w s).stays hf hit]
    rfl

#print axioms library_rank
#print axioms edgeName_total
#print axioms tape_ok
#print axioms name_sound
#print axioms name_total
#print axioms nameD'_total
end LogicUnity.CrossRepo.DotCrossRootGapCompile

-- PART Joint
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.DotCrossRootGapJoint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Product
open RoadCrossRoot.Calc RoadCrossRoot.Compose RoadCrossRoot.Walk
open DotCrossRootGapCompile
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P U : Pat} {fuel : ℕ} {i : CutAddr}

/-- Drop-in improvement of the proved iterated closing clause. There
is no longer a Far promise on the rank. -/
def symC' (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem ++ P.drop 3 then
    (symD fuel ((P.drop 3).length+1) (P.drop 3)).bind (nameD' fuel)
  else none

theorem symC'_sound (h : symC' fuel P=some i) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold symC' at h
  split at h
  next c =>
    obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
    have r := symD_sound _ hD
    refine ⟨D.rank,?_,nameD'_sound r.ok h⟩
    rw [c]
    exact r.block.rank
  next => cases h

theorem symC'_settles (h : SymBase U) : Some' fun fuel => symC' fuel (stem++U) := by
  obtain ⟨N,f⟩ := h.found
  obtain ⟨D,rd⟩ := h.reads
  obtain ⟨M,n⟩ := nameD'_total rd.ok
  refine ⟨max N M,fun fuel hf => ?_⟩
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp (f fuel (by omega) _ (Nat.lt_succ_self _))
  have d : (stem ++ U).drop 3 = U := rfl
  obtain rfl := (symD_sound _ hE).unique rd rd.block.rank rd.block.rank
  dsimp only
  rw [symC',d,if_pos rfl,hE]
  exact n fuel (by omega)

def gapSample : NONote := wall+nOne

theorem sample_in_gap : powerLimit < ε_ gapSample.repr := by
  rw [←wall_rank,gapSample,NONote.repr_add,nOne_repr]
  exact (isNormal_veblen 1).strictMono (lt_add_one _)

set_option maxRecDepth 8192 in
theorem sample_run : (name 100 gapSample).map (fun a=>(a.1,a.2.length))=some (0,16) := by decide
set_option maxRecDepth 8192 in
theorem edge_run : (edgeName 100).map (fun a=>(a.1,a.2.length))=some (0,8) := by decide

#print axioms sample_run
#print axioms edge_run

#print axioms symC'_sound
#print axioms symC'_settles
end LogicUnity.CrossRepo.DotCrossRootGapJoint
