import LogicUnity.CrossRepo.RoadCrossRootLimitShapes

/-!
# CROSS-ROOT: one twin per class of bases, and the combined closing-row program

* `jump_close`, `jump_seq`, `class_eq`, `jump_twin`: a single jumping step over any epsilon
  base; two bases, the second between the first and a finite sequence over the first, have
  the same closing rank. `acts_twin`: the same for a step adding β, over points.
* `goodBase`: an executable test for "block of epsilon rank" that Mixed rows, images of
  sources and the chain's reading bases pass.
* `closeG`, `ClosingG`, `closeG_law`: the general closing-row program for inscribed steps;
  `closingG_led`, `closingG_chain`, `closing_sub`: explicit parts of its class.
* `twin_law`: a twin map with equal ranks is a limit law on the parents whose twin is a
  composite input; `self_law`, `index_law`, `reader_law`.
* `all_law`, `limitLaw_of_rest3`: the combined program and the residue.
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

/-- An explicit part of the class from chain data: the twin over any reading base in the
window, for coefficients in place in that base (this includes coefficients deeper than the
position), and any tested base between the reading base and a finite sequence over it. -/
theorem closingG_chain {U : Pat} {p q : Src} {m n j t n₀ : ℕ} {z y : O} (hp : p.lv4 = some m)
    (mn : m ≤ n) (lq : q.lv4.isSome = true)
    (dW : InPlace (seqB epsStep (Src.im4 epsStep p) n j)
      (Src.im4 epsStep q ++ [nodeRow 3 (slot (Src.im4 epsStep q))]))
    (ha : p.term.rank (fun a => ε_ a) < zr (fun a => ε_ a) (n+1))
    (hi : rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) n j <
      nextOf (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
        (q.term.rank (fun a => ε_ a))) (p.term.rank (fun a => ε_ a)))
    (gb : goodBase U n₀ = true) (cU : CompositeInput (stem ++ U))
    (rz : HasRankRaw (stem ++ U) z)
    (lo : rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) n j ≤ z)
    (ry : HasRankRaw (gSeq p q n j t) y) (hy : z < y) :
    ClosingG (closingTape U (Src.im4 epsStep p) (Src.im4 epsStep q)) := by
  have g := epsilon_jump
  obtain ⟨hV,_,_,d,_⟩ := Src.spec4 g p m hp
  have dV := pb_keep g mn d
  obtain ⟨hW,_⟩ := src_base lq
  have sI := (twinSeq g hV dV hW dW ha hi t).1
  exact ⟨U,p,q,n,j,t,n₀,z,_,y,by rw [hp]; rfl,lq,rfl,gb,cU,(goodBase_seq hp n j mn).2,
    .old (Covered.path (reached_of_inplace g (n+1) sI)),
    .old (Covered.path (reached_of_inplace g (n+1) (twin_inplace g hV dV hW dW ha hi))),
    rz,(seqB_block g hV n j).rank,ry,hy,.inl lo⟩

/-! ## Twin maps -/

theorem baseOf_close (U S : Pat) : baseOf (stem ++ closeAt U S) = U := by
  unfold baseOf closeAt
  rw [← List.append_assoc,List.getLast?_concat]
  have e : ((nodeRow (slot U) (slot (U ++ S))).1.getD 3 0) = slot U := by
    rw [slot_eq U]
    simp [nodeRow]
  simp only [Option.map_some,Option.getD_some,e]
  rw [slot_eq,Nat.add_sub_cancel_left,List.append_assoc,
    List.drop_left' (show stem.length = 3 from rfl),List.append_assoc,List.take_left' rfl]

theorem firstSome_mono {α : Type} {f : ℕ → Option α} {x : α} {n n' : ℕ} (l : n ≤ n')
    (h : firstSome f n = some x) : firstSome f n' = some x := by
  induction l with
  | refl => exact h
  | step _ ih =>
    rw [firstSome,ih]
    rfl

/-- The program of a twin map: name the twin. -/
def twinCode (tw : Pat → ℕ → Option Pat) : LimitCode :=
  fun P n _ => (tw P n).bind (transFirst n)

/-- **A twin map with equal ranks is a limit law on the parents whose twin is a composite
input.** -/
theorem twin_law {tw : Pat → ℕ → Option Pat}
    (same : ∀ ⦃P n Q x⦄, tw P n = some Q → Target P x → HasRankRaw Q x)
    (mono : ∀ ⦃P n n' Q⦄, n ≤ n' → tw P n = some Q → tw P n' = some Q) :
    LimitLawOn (fun P => ∃ n Q, tw P n = some Q ∧ CompositeInput Q) (twinCode tw) := by
  constructor
  · intro P x tg _ n s i _ h
    obtain ⟨Q,hQ,hi⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,x',r,f,_⟩ := transFirst_sound hi
    rw [hasRankRaw_unique (same hQ tg) r]
    exact f.1
  · intro P x _ _ K
    obtain ⟨n0,Q,hQ,cQ⟩ := K
    obtain ⟨n1,i,hi⟩ := transFirst_domain.mpr cQ
    refine ⟨max n0 n1,fun n hn s _ _ => ?_⟩
    unfold twinCode
    rw [mono (le_of_max_le_left hn) hQ]
    change (transFirst n Q).isSome = true
    rw [transFirst_mono (le_of_max_le_right hn) hi]
    rfl

/-! ### Self-position closings: the root -/

def selfTwin (P : Pat) (n : ℕ) : Option Pat :=
  firstSome (fun m => if P = stem ++ closeAt (pb epsStep m)
    (movePosition epsStep (slot (pb epsStep m))) then some (family epsStep 0) else none) n

def SelfClosing (P : Pat) : Prop :=
  ∃ m, P = stem ++ closeAt (pb epsStep m) (movePosition epsStep (slot (pb epsStep m)))

theorem self_law : LimitLawOn SelfClosing (twinCode selfTwin) := by
  have g := epsilon_jump
  refine (twin_law (tw:=selfTwin) ?_ fun _ _ _ _ l h => firstSome_mono l h).mono ?_
  · intro P n Q x h tg
    obtain ⟨m,hm⟩ := firstSome_some h
    by_cases c : P = stem ++ closeAt (pb epsStep m) (movePosition epsStep (slot (pb epsStep m)))
    · rw [if_pos c] at hm
      obtain rfl := Option.some.inj hm
      have r := self_twin g m
      rw [← c] at r
      rw [hasRankRaw_unique tg.2.1 r]
      exact (rootAt g 0).2
    · rw [if_neg c] at hm
      cases hm
  · rintro P ⟨m,rfl⟩
    have hit : (firstSome (fun m' => if stem ++ closeAt (pb epsStep m)
        (movePosition epsStep (slot (pb epsStep m))) = stem ++ closeAt (pb epsStep m')
        (movePosition epsStep (slot (pb epsStep m'))) then some (family epsStep 0) else none)
        (m+1)).isSome = true :=
      firstSome_hits (c:=m) (by rw [if_pos rfl]; rfl) (Nat.lt_succ_self m)
    obtain ⟨Q,hQ⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨m',hm'⟩ := firstSome_some hQ
    have eQ : Q = family epsStep 0 := by
      by_cases c : stem ++ closeAt (pb epsStep m) (movePosition epsStep (slot (pb epsStep m))) =
          stem ++ closeAt (pb epsStep m') (movePosition epsStep (slot (pb epsStep m')))
      · rw [if_pos c] at hm'
        exact (Option.some.inj hm').symm
      · rw [if_neg c] at hm'
        cases hm'
    exact ⟨m+1,Q,hQ,eQ ▸ .old (Covered.path (.refl _))⟩

/-! ### Index-step closings: the index letter β·ω on the same base -/

/-- Over any epsilon base: the closing row over the index step `X` and the index step with
the letter `X ++ [nodeRow 3 (slot X)]` have the same rank. -/
theorem index_any {L : ℕ → Pat} {G : O → O} {β : O} (j : Jumps L G) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) (hX : Block X β) (hβ : 0 < β) :
    Block (closeAt U (Product.placed L X (slot U))) (G (offset G z + β * ω)) ∧
      Block (U ++ Product.placed L (X ++ [nodeRow 3 (slot X)]) (slot U))
        (G (offset G z + β * ω)) := by
  have adv := tail_advances j e (offset_next j.normal z).symm
  have hU0 : Block U (pre z (fun ξ => G (offset G z + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  have hY : Block (X ++ [nodeRow 3 (slot X)]) (β * ω) := by
    have f := hX.first
    have e1 : (stem ++ X).length + 1 = slot X := by
      rw [slot_eq,List.length_append]
      have : stem.length = 3 := rfl
      omega
    rwa [e1] at f
  have c1 := acts_close (adv.toSegment.placed X) adv.normal (adv.index hX) hβ hU0 l
  have c2 := (adv.index hY) hU0 l
  rw [zero_add,pre_absorb _ _ (absorb_mul hβ)] at c1 c2
  exact ⟨c1,c2⟩

def indexTry (P : Pat) (p q r : Src) (f : ℕ) : Option Pat :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ r.lv4.isSome = true ∧
      goodBase (baseOf P) f = true ∧
      P = stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r)
        (slot (baseOf P))) then
    some (stem ++ (baseOf P ++ Product.placed (gStep p q)
      (Src.im4 epsStep r ++ [nodeRow 3 (slot (Src.im4 epsStep r))]) (slot (baseOf P))))
  else none

def indexTwin (P : Pat) (n : ℕ) : Option Pat :=
  firstSome (fun c => indexTry P (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1)
    (Src.ofNat c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1)
    c.unpair.2.unpair.2.unpair.2) n

/-- Index-step closings whose twin (the letter β·ω on the same base) is a composite input. -/
def IndexClosing (P : Pat) : Prop := ∃ n Q, indexTwin P n = some Q ∧ CompositeInput Q

theorem indexTry_same {P Q : Pat} {p q r : Src} {f : ℕ} {x : O}
    (h : indexTry P p q r f = some Q) (tg : Target P x) : HasRankRaw Q x := by
  have g := epsilon_jump
  unfold indexTry at h
  by_cases cond : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ r.lv4.isSome = true ∧
      goodBase (baseOf P) f = true ∧
      P = stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r)
        (slot (baseOf P)))
  swap
  · rw [if_neg cond] at h
    cases h
  rw [if_pos cond] at h
  obtain ⟨lp,lq,lr,gb,eP⟩ := cond
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  obtain ⟨hX,_⟩ := src_base lr
  obtain ⟨z,hU,eU,lU⟩ := goodBase_sound gb
  have pos : (0:O) < r.term.rank (fun a => ε_ a) := by
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp lr
    exact (zero_lt_one.trans strong).trans_le
      ((zr_mono g (Nat.zero_le m)).trans (Src.spec4 g _ m hm).2.1)
  obtain ⟨c1,c2⟩ := index_any (linked_level hV hW g) hU eU lU hX pos
  have r1 : HasRankRaw (stem ++ closeAt (baseOf P) (Product.placed (gStep p q)
      (Src.im4 epsStep r) (slot (baseOf P)))) _ := c1.rank
  rw [← eP] at r1
  rw [hasRankRaw_unique tg.2.1 r1,← Option.some.inj h]
  exact c2.rank

theorem index_law : LimitLawOn IndexClosing (twinCode indexTwin) := by
  refine twin_law (tw:=indexTwin) ?_ fun _ _ _ _ l h => firstSome_mono l h
  intro P n Q x h tg
  obtain ⟨c,hc⟩ := firstSome_some h
  exact indexTry_same hc tg

/-! ### Reading-segment closings: the step at the raised position on the same base -/

def readTry (P : Pat) (p : Src) (f : ℕ) : Option Pat :=
  if p.lv4.isSome = true ∧ goodBase (baseOf P) f = true ∧
      P = stem ++ closeAt (baseOf P) (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep
        (slot (baseOf P))) then
    some (stem ++ (baseOf P ++ Product.attach (extendBy [] (atBlock (Src.im4 epsStep p)))
      epsStep (slot (baseOf P))))
  else none

def readTwin (P : Pat) (n : ℕ) : Option Pat :=
  firstSome (fun c => readTry P (Src.ofNat c.unpair.1 c.unpair.1) c.unpair.2) n

/-- Reading-segment closings whose twin (the step at the position raised by the unit block,
on the same base) is a composite input. -/
def ReaderClosing (P : Pat) : Prop := ∃ n Q, readTwin P n = some Q ∧ CompositeInput Q

theorem readTry_same {P Q : Pat} {p : Src} {f : ℕ} {x : O}
    (h : readTry P p f = some Q) (tg : Target P x) : HasRankRaw Q x := by
  have g := epsilon_jump
  unfold readTry at h
  by_cases cond : p.lv4.isSome = true ∧ goodBase (baseOf P) f = true ∧
      P = stem ++ closeAt (baseOf P) (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep
        (slot (baseOf P)))
  swap
  · rw [if_neg cond] at h
    cases h
  rw [if_pos cond] at h
  obtain ⟨lp,gb,eP⟩ := cond
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨z,hU,eU,lU⟩ := goodBase_sound gb
  have r1 : HasRankRaw (stem ++ closeAt (baseOf P) (Product.withReader
      (atBlock (Src.im4 epsStep p)) epsStep (slot (baseOf P)))) _ :=
    (reader_rank hV.position g hU eU lU).rank
  rw [← eP] at r1
  rw [hasRankRaw_unique tg.2.1 r1,← Option.some.inj h]
  exact (reader_twin hV.position g hU eU lU).rank

theorem reader_law : LimitLawOn ReaderClosing (twinCode readTwin) := by
  refine twin_law (tw:=readTwin) ?_ fun _ _ _ _ l h => firstSome_mono l h
  intro P n Q x h tg
  obtain ⟨c,hc⟩ := firstSome_some h
  exact readTry_same hc tg

/-! ### The index twin over a chain reading base is a chain endpoint -/

/-- Any block in place in the reading base, placed as an index letter on the chain's image,
is in place below the next self-position base. -/
theorem letter_inplace (g : Jumps T F) {n j : ℕ} {Z : Pat} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)])) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) (dZ : InPlace (seqB T V n j) Z) :
    InPlace (pb T (n+1)) (seqB T V n j ++
      Product.placed (inscribe (atBlock V) W T) Z (slot (seqB T V n j))) := by
  have hB := seqB_block g hV n j
  have eB := rB_eps g a n j
  have lB := seqB_len T V n j
  have lo := ha.le.trans (rB_ge g a n j)
  have hS : Block (img T (seqB T V n j) V W) (nextOf (level a F b) a) :=
    free_base g hV hW hB eB lB lo hi
  have hBc := (hV.position.atOne g).step hB eB lB
  obtain ⟨up,mm,_⟩ := coeff_M g hB eB lB hV
  have c5 := InPlace.layered (pivot:=slot (seqB T V n j) - 3) hS dZ hB
  have c4 := index_inplace g hB lB hV hS
  have c3 : InPlace (layer (slot (seqB T V n j++T (slot (seqB T V n j)))-3)
      (seqB T V n j++Product.attach (atBlock V) T (slot (seqB T V n j))) (seqB T V n j))
      (layer (slot (seqB T V n j) - 3) (img T (seqB T V n j) V W) Z) := by
    refine (InPlace.layered hBc dW hB).trans ?_
    rw [← inscribe_layer]
    exact c4.trans c5
  have c2 : InPlace (seqB T V n (j+1))
      (layer (slot (seqB T V n j) - 3) (img T (seqB T V n j) V W) Z) := by
    rw [seqB_succ g hV,reader_eq]
    refine .upper up ?_ c3
    rw [as_layer,← List.append_assoc]
    exact mm
  have d := (seqB_inplace g hV n dV j).trans c2
  rwa [place_at,← img]

/-! ## The combined program -/

def allCode : LimitCode :=
  orCode closeG (orCode (twinCode selfTwin) (orCode (twinCode indexTwin) (twinCode readTwin)))

def Covered3 (P : Pat) : Prop :=
  ClosingG P ∨ SelfClosing P ∨ IndexClosing P ∨ ReaderClosing P

/-- **The combined program is a limit law on the union of the four classes.** -/
theorem all_law : LimitLawOn Covered3 allCode :=
  closeG_law.or (self_law.or (index_law.or reader_law))

/-- **The residue.** -/
theorem limitLaw_of_rest3 {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Covered3 P) f) :
    LimitLaw (orCode allCode f) := by
  refine limitLaw_iff.mpr ((all_law.or h).mono fun P n => ?_)
  by_cases c : Covered3 P
  · exact .inl c
  · exact .inr ⟨n,c⟩

/-- The tape that `transFirst` misses is in the class of the combined program. -/
theorem missed_covered3 : Covered3 M0 := .inl (closing_sub missed_closing)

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
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.closingG_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.twin_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.self_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.index_any
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.index_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reader_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest3
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.letter_inplace
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.missed_covered3
