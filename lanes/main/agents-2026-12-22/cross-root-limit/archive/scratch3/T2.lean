import LogicUnity.CrossRepo.RoadCrossRootLimitShapes

/-!
# CROSS-ROOT: one twin per class of bases, and the general closing-row program
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X Y B : Pat} {a b z zB zU : O}

/-! ## A single jumping step over any epsilon base -/

/-- **The closing row over a jumping step**, over any epsilon base. -/
theorem jump_close {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) :
    Block (closeAt U (L (slot U))) (G (offset G z + ω)) := by
  have adv := tail_advances j e (offset_next j.normal z).symm
  have hU0 : Block U (pre z (fun ξ => G (offset G z + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  have cl := advances_close adv hU0 l
  rw [zero_add,pre_absorb _ _ (Ordinal.one_add_omega0)] at cl
  exact cl

/-- Its finite sequences. -/
theorem jump_seq {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) (t : ℕ) :
    Block (Product.sequence U (L (slot U)) (t+1)) (G (offset G z + t)) := by
  have adv := tail_advances j e (offset_next j.normal z).symm
  have hU0 : Block U (pre z (fun ξ => G (offset G z + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  have s := adv.toSegment.repeat_rank adv.step hU0 l (t+1)
  have ct : (0:O) + 1 * ((t+1 : ℕ) : O) = 1 + (t : O) := by
    rw [zero_add,one_mul]
    norm_cast
    omega
  rw [ct,pre_add] at s
  exact s

/-- **The class of a base**: two bases, the second between the first and a finite sequence over
the first, have the same closing rank. -/
theorem class_eq {G : O → O} (nG : IsNormal G) (t : ℕ) (lo : zB ≤ zU)
    (hi : zU < G (offset G zB + t)) : offset G zU + ω = offset G zB + ω := by
  have pB := next_spec nG zB
  have pU := next_spec nG zU
  have c1 : offset G zB ≤ offset G zU := by
    have x : nextOf G zB ≤ nextOf G zU := pB.2 ⟨lo.trans_lt pU.1.1,pU.1.2⟩
    rw [← offset_next nG zB,← offset_next nG zU] at x
    exact nG.strictMono.le_iff_le.mp x
  have c2 : offset G zU ≤ offset G zB + t := by
    have x : nextOf G zU ≤ G (offset G zB + t) := pU.2 ⟨hi,_,rfl⟩
    rw [← offset_next nG zU] at x
    exact nG.strictMono.le_iff_le.mp x
  have small : offset G zU - offset G zB < ω :=
    ((Ordinal.sub_le).mpr c2).trans_lt (Ordinal.natCast_lt_omega0 t)
  conv_lhs => rw [← Ordinal.add_sub_cancel_of_le c1]
  rw [add_assoc,Ordinal.add_omega0 small]

/-- **One twin per class, selected by comparison.** If the rank of the base `U` lies between
the rank of `B` and the rank of some finite sequence over `B`, the closing rows over `U` and
over `B` have the same rank. -/
theorem jump_twin {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (hB : Block B zB)
    (eB : (ω:O)^zB = zB) (lB : 0 < B.length) (hU : Block U zU) (eU : (ω:O)^zU = zU)
    (lU : 0 < U.length) (t : ℕ) {y x : O}
    (hy : HasRankRaw (stem ++ Product.sequence B (L (slot B)) (t+1)) y) (lo : zB ≤ zU)
    (hi : zU < y) (hx : HasRankRaw (stem ++ closeAt B (L (slot B))) x) :
    HasRankRaw (stem ++ closeAt U (L (slot U))) x := by
  obtain rfl := hasRankRaw_unique hy (jump_seq j hB eB lB t).rank
  obtain rfl := hasRankRaw_unique hx (jump_close j hB eB lB).rank
  rw [← class_eq j.normal t lo hi]
  exact (jump_close j hU eU lU).rank

/-- The same for a step that adds β to the index of a normal function, over bases that are
points of the function. -/
theorem acts_twin {T' : ℕ → Pat} {F' : O → O} {β αB αU : O} (sg : Segment T')
    (nF : IsNormal F') (act : Acts T' F' β) (hβ : 0 < β) (hU : Block U (F' αU))
    (lU : 0 < U.length) (t : ℕ) (lo : F' αB ≤ F' αU) (hi : F' αU < F' (αB + β * t)) :
    Block (closeAt U (T' (slot U))) (F' (αB + β * ω)) := by
  have c1 : αB ≤ αU := nF.strictMono.le_iff_le.mp lo
  have c2 : αU < αB + β * t := nF.strictMono.lt_iff_lt.mp hi
  have d : αU - αB < β * t := (Ordinal.sub_lt_of_le c1).mpr c2
  have e : αU + β * ω = αB + β * ω := by
    conv_lhs => rw [← Ordinal.add_sub_cancel_of_le c1]
    rw [add_assoc]
    congr 1
    apply le_antisymm
    · calc αU - αB + β * ω ≤ β * t + β * ω := add_le_add_left d.le _
        _ = β * ω := by rw [← mul_add,Ordinal.natCast_add_omega0]
    · exact le_add_self
  rw [← e]
  exact acts_close sg nF act hβ hU lU

/-! ## The base test -/

section program

/-- An executable test for "block of epsilon rank": the base is the row part of a Mixed tape,
the image of a source, or a reading base of the chain. -/
def goodBase (U : Pat) (n : ℕ) : Bool :=
  recognized epsStep (stem ++ U) ||
  (List.range n).any fun c =>
    (Src.ofNat c.unpair.1 c.unpair.1).lv4.isSome &&
      (decide (U = Src.im4 epsStep (Src.ofNat c.unpair.1 c.unpair.1)) ||
        decide (U = seqB epsStep (Src.im4 epsStep (Src.ofNat c.unpair.1 c.unpair.1))
          c.unpair.2.unpair.1 c.unpair.2.unpair.2))

theorem im4_len (s : Src) : 0 < (Src.im4 epsStep s).length := by
  cases s with
  | seed => decide
  | mv p q =>
    rw [Src.im4,img,List.length_append]
    exact Nat.lt_of_lt_of_le (seqB_len _ _ _ _) (Nat.le_add_right _ _)

theorem src_base {s : Src} (h : s.lv4.isSome = true) :
    Block (Src.im4 epsStep s) (s.term.rank (fun a => ε_ a)) ∧
      (ω:O)^(s.term.rank (fun a => ε_ a)) = s.term.rank (fun a => ε_ a) := by
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h
  exact ⟨(Src.spec4 epsilon_jump s m hm).1,(Mixed.exact epsilon_jump s.term (Src.legal s)).eps⟩

theorem goodBase_sound {U : Pat} {n : ℕ} (h : goodBase U n = true) :
    ∃ z, Block U z ∧ (ω:O)^z = z ∧ 0 < U.length := by
  unfold goodBase at h
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact mixed_base h
  · obtain ⟨c,_,hc⟩ := List.any_eq_true.mp h
    obtain ⟨lv,hc⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨bk,ep⟩ := src_base lv
    rcases Bool.or_eq_true_iff.mp hc with e|e
    · rw [of_decide_eq_true e]
      exact ⟨_,bk,ep,im4_len _⟩
    · rw [of_decide_eq_true e]
      exact ⟨_,seqB_block epsilon_jump bk _ _,rB_eps epsilon_jump _ _ _,seqB_len _ _ _ _⟩

theorem goodBase_mono {U : Pat} {n n' : ℕ} (l : n ≤ n') (h : goodBase U n = true) :
    goodBase U n' = true := by
  unfold goodBase at h ⊢
  rcases Bool.or_eq_true_iff.mp h with h|h
  · rw [h]
    rfl
  · obtain ⟨c,mc,hc⟩ := List.any_eq_true.mp h
    exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
      ⟨c,List.mem_range.mpr ((List.mem_range.mp mc).trans_le l),hc⟩))

theorem goodBase_mixed {U : Pat} (h : recognized epsStep (stem ++ U) = true) (n : ℕ) :
    goodBase U n = true := by
  unfold goodBase
  rw [h]
  rfl

/-- The image of a source passes the test, and is named. -/
theorem goodBase_src {s : Src} (h : s.lv4.isSome = true) :
    goodBase (Src.im4 epsStep s) (Nat.pair s.code 0 + 1) = true ∧
      CompositeInput (stem ++ Src.im4 epsStep s) := by
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h
  constructor
  · unfold goodBase
    refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
      ⟨Nat.pair s.code 0,List.mem_range.mpr (Nat.lt_succ_self _),?_⟩))
    simp only [Nat.unpair_pair]
    rw [Src.ofNat_code s _ le_rfl,h]
    simp
  · obtain ⟨_,_,_,d,_⟩ := Src.spec4 epsilon_jump s m hm
    exact .old (Covered.path (reached_of_inplace epsilon_jump m
      (d.trans (.pre (List.prefix_append _ _) (.refl _)))))

/-- A reading base of the chain passes the test, and is named. -/
theorem goodBase_seq {s : Src} {ms : ℕ} (h : s.lv4 = some ms) (m k : ℕ) (l : ms ≤ m) :
    goodBase (seqB epsStep (Src.im4 epsStep s) m k) (Nat.pair s.code (Nat.pair m k) + 1) = true ∧
      CompositeInput (stem ++ seqB epsStep (Src.im4 epsStep s) m k) := by
  have g := epsilon_jump
  constructor
  · unfold goodBase
    refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
      ⟨Nat.pair s.code (Nat.pair m k),List.mem_range.mpr (Nat.lt_succ_self _),?_⟩))
    simp only [Nat.unpair_pair]
    rw [Src.ofNat_code s _ le_rfl,h]
    simp
  · obtain ⟨hV,_,_,d,_⟩ := Src.spec4 g s ms h
    cases k with
    | zero =>
      rw [seqB_zero]
      exact .old (Covered.path (reached_of_inplace g m (.refl _)))
    | succ k =>
      exact .old (Covered.path (reached_of_inplace g (m+1)
        (seqB_inplace g hV m (pb_keep g l d) k)))

/-! ## The general closing-row program -/

/-- The twin's reading base, the step, and the three tapes the program names. -/
def gBase (p : Src) (m k : ℕ) : Pat := seqB epsStep (Src.im4 epsStep p) m k

def gStep (p q : Src) : ℕ → Pat :=
  inscribe (atBlock (Src.im4 epsStep p)) (Src.im4 epsStep q) epsStep

def gSeq (p q : Src) (m k t : ℕ) : Pat :=
  stem ++ Product.sequence (gBase p m k) (gStep p q (slot (gBase p m k))) (t+1)

def gTwin (p q : Src) (m k : ℕ) : Pat :=
  closingTape (gBase p m k) (Src.im4 epsStep p) (Src.im4 epsStep q)

/-- The position-led case: the twin base is the self-position base of the position's level. -/
def lvOK (p q : Src) (m k : ℕ) : Bool :=
  decide (k = 0) && decide (p.lv4 = some m) && q.lv4.any (fun k' => decide (k' ≤ m))

theorem lvOK_spec {p q : Src} {m k : ℕ} (h : lvOK p q m k = true) :
    k = 0 ∧ p.lv4 = some m ∧ ∃ k', q.lv4 = some k' ∧ k' ≤ m := by
  unfold lvOK at h
  obtain ⟨h12,h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h12
  cases e : q.lv4 with
  | none =>
    rw [e] at h3
    cases h3
  | some k' =>
    rw [e] at h3
    exact ⟨of_decide_eq_true h1,of_decide_eq_true h2,k',rfl,of_decide_eq_true h3⟩

/-- One attempt. -/
def tryG (P : Pat) (n : ℕ) (p q : Src) (m k t : ℕ) : Option Address :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q) ∧
      goodBase (baseOf P) n = true then
    (transFirst n (stem ++ baseOf P)).bind fun iz =>
    (transFirst n (stem ++ Src.im4 epsStep p)).bind fun ia =>
    (transFirst n (stem ++ gBase p m k)).bind fun ib =>
    (transFirst n (gSeq p q m k t)).bind fun it =>
      if (ltName epsStep iz ib = false ∨ (lvOK p q m k = true ∧ ltName epsStep iz ia = false)) ∧
          ltName epsStep iz it = true then
        transFirst n (gTwin p q m k)
      else none
  else none

def bodyG (P : Pat) (n c : ℕ) : Option Address :=
  tryG P n (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1)
    c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1
    c.unpair.2.unpair.2.unpair.2.unpair.2

/-- **The general closing-row program.** -/
def closeG : LimitCode := fun P n _ => firstSome (bodyG P n) n

end program

/-- Soundness of one attempt, on every valid ranked input. -/
theorem tryG_sound {p q : Src} {m k t n : ℕ} {P : Pat} {i : Address} {x : O}
    (tg : Target P x) (h : tryG P n p q m k t = some i) : denotes epsStep i x := by
  have g := epsilon_jump
  unfold tryG at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q) ∧
      goodBase (baseOf P) n = true
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,eP,gb⟩ := c
  obtain ⟨iz,hz,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ia,hia,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ib,hib,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨it,hit,h⟩ := Option.bind_eq_some_iff.mp h
  by_cases d : (ltName epsStep iz ib = false ∨
      (lvOK p q m k = true ∧ ltName epsStep iz ia = false)) ∧ ltName epsStep iz it = true
  swap
  · rw [if_neg d] at h
    cases h
  rw [if_pos d] at h
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  obtain ⟨z,hU,eU,lU⟩ := goodBase_sound gb
  obtain ⟨_,_,z',rz,fz,_⟩ := transFirst_sound hz
  obtain ⟨_,_,a',ra,fa,_⟩ := transFirst_sound hia
  obtain ⟨_,_,zB,rb,fb,_⟩ := transFirst_sound hib
  obtain ⟨_,_,y,ry,fy,_⟩ := transFirst_sound hit
  obtain ⟨_,_,w,rw',fw,_⟩ := transFirst_sound h
  obtain rfl := hasRankRaw_unique hU.rank rz
  obtain rfl := hasRankRaw_unique hV.rank ra
  have hz' := (comparison g fz.1 fy.1).mp d.2
  have rP : HasRankRaw (closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q)) w := by
    rcases d.1 with d1|⟨ok,d1⟩
    · have hB : Block (gBase p m k) _ := seqB_block g hV m k
      obtain rfl := hasRankRaw_unique hB.rank rb
      have lo : rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) m k ≤ z :=
        le_of_not_gt fun lt => by
          have x := (comparison g fz.1 fb.1).mpr lt
          rw [d1] at x
          cases x
      exact jump_twin (linked_level hV hW g) hB (rB_eps g _ m k) (seqB_len _ _ m k) hU eU lU t
        ry lo hz' rw'
    · obtain ⟨rfl,hp,k',hq,km⟩ := lvOK_spec ok
      obtain ⟨rT,_,rS,_,_⟩ := twin_facts hp hq km t
      obtain rfl := hasRankRaw_unique rS ry
      obtain rfl := hasRankRaw_unique rT rw'
      have lo : p.term.rank (fun a => ε_ a) ≤ z := le_of_not_gt fun lt => by
        have x := (comparison g fz.1 fa.1).mpr lt
        rw [d1] at x
        cases x
      exact (any_close g hV hW hU eU lU lo t hz').rank
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact fw.1

theorem closeG_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {s : Answers}
    {i : Address} (h : closeG P n s = some i) : denotes epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryG_sound tg hc

/-- **The class of the general program.** A closing row of the inscribed step of two sources
over a base that passes the base test and is a composite input, such that for some reading
base of the chain at the same position: the base, some finite sequence over it and the
closing row over it are composite inputs, and the rank of the given base lies below the
rank of that finite sequence and either above the rank of the reading base, or (position-led
case, self-position base of the position's level) above the rank of the position. -/
def ClosingG (P : Pat) : Prop :=
  ∃ (U : Pat) (p q : Src) (m k t n₀ : ℕ) (z zB y : O),
    p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
    P = closingTape U (Src.im4 epsStep p) (Src.im4 epsStep q) ∧ goodBase U n₀ = true ∧
    CompositeInput (stem ++ U) ∧ CompositeInput (stem ++ gBase p m k) ∧
    CompositeInput (gSeq p q m k t) ∧ CompositeInput (gTwin p q m k) ∧
    HasRankRaw (stem ++ U) z ∧ HasRankRaw (stem ++ gBase p m k) zB ∧
    HasRankRaw (gSeq p q m k t) y ∧ z < y ∧
    (zB ≤ z ∨ (lvOK p q m k = true ∧ p.term.rank (fun a => ε_ a) ≤ z))

theorem closeG_solves {P : Pat} (K : ClosingG P) :
    ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, (closeG P n s).isSome = true := by
  obtain ⟨U,p,q,m,k,t,n₀,z,zB,y,lp,lq,eP,gb,cU,cB,cS,cT,rz,rb,ry,hi,lo⟩ := K
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨n1,iz,h1⟩ := transFirst_domain.mpr cU
  obtain ⟨n2,ia,h2⟩ := transFirst_domain.mpr (goodBase_src lp).2
  obtain ⟨n3,ib,h3⟩ := transFirst_domain.mpr cB
  obtain ⟨n4,it,h4⟩ := transFirst_domain.mpr cS
  obtain ⟨n5,iw,h5⟩ := transFirst_domain.mpr cT
  obtain ⟨_,_,z',rz',fz,_⟩ := transFirst_sound h1
  obtain ⟨_,_,a',ra,fa,_⟩ := transFirst_sound h2
  obtain ⟨_,_,zB',rb',fb,_⟩ := transFirst_sound h3
  obtain ⟨_,_,y',ry',fy,_⟩ := transFirst_sound h4
  obtain rfl := hasRankRaw_unique rz rz'
  obtain rfl := hasRankRaw_unique hV.rank ra
  obtain rfl := hasRankRaw_unique rb rb'
  obtain rfl := hasRankRaw_unique ry ry'
  have no : ∀ {j : Address} {u : O}, denotes epsStep j u → u ≤ z → ltName epsStep iz j = false := by
    intro j u dj le
    cases e : ltName epsStep iz j with
    | false => rfl
    | true => exact absurd ((comparison g fz.1 dj).mp e) (not_lt.mpr le)
  have cmp1 : ltName epsStep iz ib = false ∨
      (lvOK p q m k = true ∧ ltName epsStep iz ia = false) := by
    rcases lo with lo|⟨ok,lo⟩
    · exact .inl (no fb.1 lo)
    · exact .inr ⟨ok,no fa.1 lo⟩
  have cmp2 : ltName epsStep iz it = true := (comparison g fz.1 fy.1).mpr hi
  have bU : baseOf P = U := by rw [eP,baseOf_closing]
  let c := Nat.pair p.code (Nat.pair q.code (Nat.pair m (Nat.pair k t)))
  refine ⟨max (max (max n1 n2) (max n3 n4)) (max (max n5 n₀) (c+1)),fun n hn s => ?_⟩
  have l1 : n1 ≤ n := by omega
  have l2 : n2 ≤ n := by omega
  have l3 : n3 ≤ n := by omega
  have l4 : n4 ≤ n := by omega
  have l5 : n5 ≤ n := by omega
  have l0 : n₀ ≤ n := by omega
  refine firstSome_hits (c:=c) ?_ (by omega)
  unfold bodyG
  simp only [c,Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl]
  unfold tryG
  rw [bU,if_pos ⟨lp,lq,eP,goodBase_mono l0 gb⟩,transFirst_mono l1 h1,transFirst_mono l2 h2,
    transFirst_mono l3 h3,transFirst_mono l4 h4]
  change (if (ltName epsStep iz ib = false ∨
      (lvOK p q m k = true ∧ ltName epsStep iz ia = false)) ∧ ltName epsStep iz it = true then
    transFirst n (gTwin p q m k) else none).isSome = true
  rw [if_pos ⟨cmp1,cmp2⟩,transFirst_mono l5 h5]
  rfl

/-- **The general program is a limit law on its class.** -/
theorem closeG_law : LimitLawOn ClosingG closeG :=
  ⟨fun _ _ tg _ _ _ _ _ h => closeG_safe tg h,
    fun _ _ _ _ K => by
      obtain ⟨k,h⟩ := closeG_solves K
      exact ⟨k,fun n hn s _ _ => h n hn s⟩⟩

/-- **An explicit part of the class**: position-led sources, any base that passes the test
and is a composite input, with rank between the position and some finite point. -/
theorem closingG_led {U : Pat} {p q : Src} {m k' t n₀ : ℕ} {z : O} (hp : p.lv4 = some m)
    (hq : q.lv4 = some k') (km : k' ≤ m) (gb : goodBase U n₀ = true)
    (cU : CompositeInput (stem ++ U)) (rz : HasRankRaw (stem ++ U) z)
    (lo : p.term.rank (fun a => ε_ a) ≤ z)
    (hi : z < sectionAfter (fun a => ε_ a) (p.term.rank (fun a => ε_ a))
      (q.term.rank (fun a => ε_ a)) t) :
    ClosingG (closingTape U (Src.im4 epsStep p) (Src.im4 epsStep q)) := by
  obtain ⟨rT,aT,rS,aS,_⟩ := twin_facts hp hq km t
  have ok : lvOK p q m 0 = true := by
    unfold lvOK
    rw [hp,hq]
    simp [km]
  exact ⟨U,p,q,m,0,t,n₀,z,_,_,by rw [hp]; rfl,by rw [hq]; rfl,rfl,gb,cU,
    (goodBase_seq hp m 0 le_rfl).2,.old (Covered.path aS),.old (Covered.path aT),rz,
    (seqB_block epsilon_jump (Src.spec4 epsilon_jump p m hp).1 m 0).rank,rS,hi,.inr ⟨ok,lo⟩⟩

/-- The class of round 2 is contained in the new class. -/
theorem closing_sub {P : Pat} (K : Closing P) : ClosingG P := by
  obtain ⟨U,p,q,m,k,t,z,hp,hq,km,eP,rec,rz,lo,hz⟩ := K
  rw [eP]
  exact closingG_led hp hq km (goodBase_mixed rec 0) (.old (Covered.mixed rec)) rz lo hz

/-- **The residue after the general program.** -/
theorem limitLaw_of_restG {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ ClosingG P) f) :
    LimitLaw (orCode closeG f) := by
  refine limitLaw_iff.mpr ((closeG_law.or h).mono fun P n => ?_)
  by_cases c : ClosingG P
  · exact .inl c
  · exact .inr ⟨n,c⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jump_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jump_twin
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.acts_twin
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.goodBase_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.goodBase_seq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.tryG_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.closeG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.closingG_led
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.closing_sub
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_restG
