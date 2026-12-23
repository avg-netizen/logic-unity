import LogicUnity.CrossRepo.RoadCrossRootOpsHighTree
import LogicUnity.CrossRepo.RoadCrossRootWqoGapMap
/-!
# CROSS-ROOT: `LiftEmb` is a well-quasi-order on the tapes of all chain cones without a row `V`

* **`tree_up`**: a map of the trees with labels `lb` that satisfies the gap condition is a map of rows in the sense of `LiftEmb`. It uses only `Good` and `JL`.
* **`lift_wqo_all`**: among infinitely many tapes of chain cones without a row `V` there are two, an earlier and a later one, in the relation `LiftEmb`. No bound for the rank and no hypothesis.
* `GapTop`: the same tree theorem with one more label above `⊤` (order type ω+2), as a definition. **`lift_wqo_V`**: under `GapTop` rows `V` are allowed too.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open Kd
open Nest (Up Par Gr UMap)
variable {g h : ℕ → Kd} {n m a b c d q r s t y z x i j u v : ℕ} {p p' : ℕ → ℕ} {f : ℕ → ℕ} {κ : ℕ × ℕ} {L : ℕ∞}

/-- The chain of references from `x` leads to `a`, through rows of at least the kind and level `κ`. -/
inductive Rc (h : ℕ → Kd) (κ : ℕ × ℕ) (a : ℕ) : ℕ → Prop
  | one {x : ℕ} : pt h x = a → Rc h κ a x
  | cons {x : ℕ} : 3 ≤ pt h x → kle κ (kno h (pt h x)) → Rc h κ a (pt h x) → Rc h κ a x
theorem Rc.chn (H : Rc h κ a x) (G : Good h (m+1)) (x3 : 3 ≤ x) (xm : x ≤ m) : Chn κ h m a x := by
  have key : ∀ x, Rc h κ a x → 3 ≤ x → x ≤ m → ∃ k ≤ x, 1 ≤ k ∧ (pt h)^[k] x = a ∧ ∀ j < k, 1 ≤ j → 3 ≤ (pt h)^[j] x ∧ kle κ (kno h ((pt h)^[j] x)) := by
    intro x H
    induction H with
    | one e => exact fun a b => ⟨1,by omega,le_rfl,by simpa using e,fun j u v => by omega⟩
    | @cons x y3 kl _ ih =>
      intro a b
      have := pt_lt (G x (by omega) (by omega)) (by omega)
      obtain ⟨k,k1,k2,k3,k4⟩ := ih y3 (by omega)
      refine ⟨k+1,by omega,by omega,by rw [Function.iterate_succ_apply]; exact k3,fun j u v => ?_⟩
      obtain ⟨j,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
      rw [Function.iterate_succ_apply]
      rcases Nat.eq_zero_or_pos j with rfl|w
      · exact ⟨y3,kl⟩
      · exact k4 j (by omega) w
  obtain ⟨k,k1,k2⟩ := key x H x3 xm
  exact ⟨k,by omega,k2⟩
theorem Rc.zero (G : Good h (m+1)) : ∀ x, 3 ≤ x → x ≤ m → Rc h (0,0) 2 x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro a b
    have l := pt_lt (G x (by omega) (by omega)) (by omega)
    rcases (pt_two G a b).eq_or_lt with e|e
    · exact .one e.symm
    · exact .cons e (by unfold kle; dsimp only; omega) (ih _ l e (by omega))

theorem lb_one (w : 1 ≤ lb h p' r) : kle (0,1) (kno h r) := by
  unfold kle kno
  cases e : h r <;> simp
  · rw [lb_B e] at w; exact absurd w (by decide)
  · rw [lb_R e] at w; exact absurd w (by decide)
/-- From a row with label at least 2, by edges with labels of at least `L`. -/
theorem PL.rc (P : PL h p' m) (G : Good h (m+1)) (L2 : 1 < L) (hk : ∀ r, L ≤ lb h p' r → kle κ (kno h r)) (a2 : 2 ≤ a) :
    ∀ x, x ≤ m → 3 ≤ x → Up (dep (trK p')) a x → L ≤ lb h p' x → (∀ r, a < r → Up (dep (trK p')) r x → L ≤ lb h p' r) → Rc h κ a x := by
  have D := P.dp G
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro xm x3 U lx H
    have e : p' x = pt h x := (lb_cases P x3 xm).resolve_right fun w => absurd (L2.trans_le lx) (by rw [w.1]; exact lt_irrefl _)
    have l := P.lt x x3 xm
    rcases D.up_pt x3 xm U with w|w
    · rw [pt_trK] at w; exact .one (by omega)
    · rw [pt_trK] at w
      have w1 := w.1
      have q : Up (dep (trK p')) (p' x) x := ⟨(D.par x3 xm).1,(D.par x3 xm).2.2⟩
      have lq := H _ w1 q
      rw [e] at w q lq w1 l
      exact .cons (by omega) (hk _ lq) (ih _ l (by omega) (by omega) w lq fun r u v => H r u (Shape.Up.trans' v q))

/-- Down the block of a head. -/
theorem Hh.up (H : Hh h u q) (P : PL h p' m) (G : Good h (m+1)) (q1 : 1 ≤ q) (qm : q ≤ m) : 3 ≤ q ∧ Up (dep (trK p')) u q := by
  have D := P.dp G
  induction H with
  | @F q e =>
    have := (law_F e).mp (G q q1 (by omega))
    have w := D.par (i:=q) (by omega) qm
    have : p' q = u := (P.plain q (by omega) qm fun _ _ f => by rw [e] at f; cases f).trans (pt_F e)
    rw [pt_trK,this] at w
    exact ⟨by omega,w.1,w.2.2⟩
  | @S q z e _ ih =>
    have := (law_S e).mp (G q q1 (by omega))
    have w := D.par (i:=q) (by omega) qm
    have : p' q = z := (P.plain q (by omega) qm fun _ _ f => by rw [e] at f; cases f).trans (pt_S e)
    rw [pt_trK,this] at w
    exact ⟨by omega,Shape.Up.trans' (ih (by omega) (by omega)).2 ⟨w.1,w.2.2⟩⟩
theorem Hh.spine (H : Hh h u q) (P : PL h p' m) (G : Good h (m+1)) (q1 : 1 ≤ q) (qm : q ≤ m) (t' : lb h p' x = ⊤) (U : x = q ∨ Up (dep (trK p')) x q) :
    h x = Kd.F u ∨ x = u ∨ Up (dep (trK p')) x u := by
  have D := P.dp G
  induction H with
  | @F q e =>
    have := (law_F e).mp (G q q1 (by omega))
    have w : p' q = u := (P.plain q (by omega) qm fun _ _ f => by rw [e] at f; cases f).trans (pt_F e)
    rcases U with rfl|U
    · exact .inl e
    · have := D.up_pt (by omega) qm U
      rw [pt_trK,w] at this; exact .inr this
  | @S q z e _ ih =>
    have := (law_S e).mp (G q q1 (by omega))
    have w : p' q = z := (P.plain q (by omega) qm fun _ _ f => by rw [e] at f; cases f).trans (pt_S e)
    rcases U with rfl|U
    · rw [lb_S e] at t'; exact absurd t' (ENat.coe_ne_top _)
    · have := D.up_pt (by omega) qm U
      rw [pt_trK,w] at this; exact ih (by omega) (by omega) this
/-- The row `F u` of the block, and the labels on the way to it. -/
theorem Hh.bot (H : Hh h u q) (P : PL h p' m) (G : Good h (m+1)) (q1 : 1 ≤ q) (qm : q ≤ m) :
    ∃ x, 3 ≤ x ∧ x ≤ q ∧ h x = Kd.F u ∧ (x = q ∨ Up (dep (trK p')) x q) ∧ ∀ r, x < r → (r = q ∨ Up (dep (trK p')) r q) → 1 ≤ lb h p' r := by
  have D := P.dp G
  induction H with
  | @F q e =>
    have := (law_F e).mp (G q q1 (by omega))
    exact ⟨q,by omega,le_rfl,e,.inl rfl,fun r a b => by
      rcases b with b|b
      · omega
      · have := b.1; omega⟩
  | @S q z e _ ih =>
    have := (law_S e).mp (G q q1 (by omega))
    have w : p' q = z := (P.plain q (by omega) qm fun _ _ f => by rw [e] at f; cases f).trans (pt_S e)
    have pz := D.par (i:=q) (by omega) qm
    rw [pt_trK,w] at pz
    obtain ⟨x,x3,xz,f,U,H⟩ := ih (by omega) (by omega)
    refine ⟨x,x3,by omega,f,.inr ?_,fun r a b => ?_⟩
    · rcases U with rfl|U
      · exact ⟨pz.1,pz.2.2⟩
      · exact Shape.Up.trans' U ⟨pz.1,pz.2.2⟩
    · rcases b with rfl|b
      · rw [lb_S e]; exact_mod_cast (show 1 ≤ lvl h _+3 by omega)
      · have := D.up_pt (by omega) qm b
        rw [pt_trK,w] at this; exact H r a this

/-- **From a row with label at least 1 to a row with label `⊤`, and on by edges `⊤`.** -/
theorem PL.rc_one (P : PL h p' m) (G : Good h (m+1)) (a2 : 2 ≤ a) (xt : lb h p' s = ⊤) (sm : s ≤ m) (A : Up (dep (trK p')) a s)
    (At : ∀ r, a < r → Up (dep (trK p')) r s → lb h p' r = ⊤) :
    ∀ x, x ≤ m → Up (dep (trK p')) s x → 1 ≤ lb h p' x → (∀ r, s < r → Up (dep (trK p')) r x → 1 ≤ lb h p' r) → Rc h (0,1) a x := by
  have D := P.dp G
  have as := A.1
  have k1 : ∀ {r}, 1 ≤ lb h p' r → kle (0,1) (kno h r) := lb_one
  have top : (1 : ℕ∞) < ⊤ := by decide
  have fromS : Rc h (0,1) a s := P.rc G top (fun r w => k1 (le_top.trans w)) a2 s sm (by omega) A xt.ge fun r u v => (At r u v).ge
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro xm U lx H
    have sx := U.1
    have l := P.lt x (by omega) xm
    have px := D.par (i:=x) (by omega) xm
    rw [pt_trK] at px
    have U' := D.up_pt (by omega) xm U
    rw [pt_trK] at U'
    rcases lb_cases P (by omega) xm with e|⟨_,u,y,e1,e2,e3⟩
    · rw [e] at U' px l
      rcases U' with w|w
      · exact .cons (by omega) (k1 (by rw [← w,xt]; exact le_top)) (w ▸ fromS)
      · have := w.1
        have lq := H _ this ⟨px.1,px.2.2⟩
        exact .cons (by omega) (k1 lq) (ih _ l (by omega) w lq fun r u v => H r u (Shape.Up.trans' v ⟨px.1,px.2.2⟩))
    · have pe := pt_N e1
      have p1 : 1 ≤ p' x := by have := pt_two G (i:=x) (by omega) xm; have := P.ge x (by omega) xm; omega
      have ul := e3.lt G p1 (by omega)
      have u3 := e3.ge G p1 (by omega)
      have uu := Shape.Up.trans' (e3.up P G p1 (by omega)).2 ⟨px.1,px.2.2⟩
      have lu : lb h p' u = ⊤ := lb_K e2
      rcases e3.spine P G p1 (by omega) xt U' with w|w|w
      · -- the row `F u` of the block
        have pu : p' s = u := (P.plain s (by omega) sm fun _ _ f => by rw [w] at f; cases f).trans (pt_F w)
        have ps := D.par (i:=s) (by omega) sm
        have A' := D.up_pt (by omega) sm A
        rw [pt_trK,pu] at A' ps
        rcases A' with rfl|A'
        · exact .one pe
        · refine .cons (by omega) (by rw [pe]; exact k1 (by rw [lu]; exact le_top)) ?_
          rw [pe]
          exact P.rc G top (fun r w => k1 (le_top.trans w)) a2 u (by omega) u3 A' lu.ge fun r u' v => (At r u' (Shape.Up.trans' v ⟨ps.1,ps.2.2⟩)).ge
      · refine .cons (by omega) (by rw [pe]; exact k1 (by rw [lu]; exact le_top)) ?_
        rw [pe,← w]; exact fromS
      · refine .cons (by omega) (by rw [pe]; exact k1 (by rw [lu]; exact le_top)) ?_
        rw [pe]
        exact ih u (by omega) (by omega) w (by rw [lu]; exact le_top) fun r u' v => H r u' (Shape.Up.trans' v uu)

/-- A map takes a path to a path, with the least label on it. -/
theorem path_top {e e' : ℕ → ℕ} {l l' : ℕ → ℕ∞} (M : UMap e l n e' l' m f) (G : Gr e n) (L : ℕ∞) (a2 : 2 ≤ c) : ∀ x, x ≤ n → Up e c x → L ≤ l x → (∀ r, c < r → Up e r x → L ≤ l r) →
    Up e' (f c) (f x) ∧ ∀ r, f c < r → Up e' r (f x) → L ≤ l' r := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro xn U lx H
    have := U.1
    obtain ⟨p,p2,P,hp⟩ := G.par (x:=x) (by omega) xn
    have A := M.anc p x p2 xn P
    have B := M.gap p x p2 xn P
    rcases hp c U with rfl|U'
    · exact ⟨A,fun r u v => lx.trans (B r u v)⟩
    · have p1 := P.1; have := U'.1
      have Pu : Up e p x := ⟨P.1,P.2.2⟩
      obtain ⟨I1,I2⟩ := ih p p1 (by omega) U' (H p U'.1 Pu) fun r u v => H r u (Shape.Up.trans' v Pu)
      refine ⟨Shape.Up.trans' I1 A,fun r u v => ?_⟩
      rcases Nat.lt_trichotomy r (f p) with w|rfl|w
      · exact I2 r u ⟨w,fun r' a b => v.2 r' a (b.trans A.1.le)⟩
      · exact (H p U'.1 Pu).trans (M.num p (by omega) (by omega))
      · exact lx.trans (B r w v)

/-- **A map of the trees is a map of rows.** -/
theorem tree_up (P : PL g p n) (P' : PL h p' m) (G : Good g (n+1)) (G' : Good h (m+1)) (M : UMap (dep (trK p)) (lb g p) n (dep (trK p')) (lb h p') m f)
    (hv : ∀ i, 3 ≤ i → i ≤ n → g i = V → h (f i) = V ∧ ∀ r, f (p i) < r → Up (dep (trK p')) r (f i) → h r = V) : UpMap g n h m f := by
  have D := P.dp G
  have f3 : ∀ i, 3 ≤ i → i ≤ n → 3 ≤ f i := fun i a b => by have := M.mono 2 i le_rfl (by omega) b; rw [M.two] at this; omega
  have f2 : ∀ i, 2 ≤ i → i ≤ n → 2 ≤ f i := fun i a b => by
    rcases a.eq_or_lt with rfl|a
    · exact M.two.ge
    · have := f3 i a b; omega
  refine ⟨M.two,fun j a i b c => M.mono i j c b (by omega),fun i a b => M.le i b (by omega),fun i a b => ?_,fun i a b => ?_⟩
  · by_cases v : g i = V
    · have := (hv i b (by omega) v).1
      unfold kno kle; rw [v,this]; simp
    · exact lb_kle v (M.num i b (by omega))
  · have im : i ≤ n := by omega
    have two := pt_two G b im
    have l := pt_lt (G i (by omega) a) (by omega)
    have fm := M.le i (by omega) im
    refine ⟨two,l,Rc.chn ?_ G' (f3 i b im) fm⟩
    have px := D.par (i:=i) b im
    rw [pt_trK] at px
    rcases lb_cases P b im with e|⟨l1,u,y,e1,e2,e3⟩
    · by_cases v : g i = V
      · obtain ⟨v1,v2⟩ := hv i b im v
        have A := M.anc _ i ((pt_two G b im).trans (P.ge i b im)) im px
        have q := f3 i b im
        have px' := (P'.dp G').par (i:=f i) q fm
        rw [pt_trK,P'.plain _ q fm (fun _ _ c => by rw [v1] at c; cases c),pt_V v1] at px'
        obtain ⟨m5,t,es,_⟩ := (law_V v1).mp (G' (f i) (by omega) (by omega))
        refine .one ?_
        rw [pt_V v1,← e]
        by_contra c
        have := A.1
        have := v2 (f i-1) (by omega) ⟨px'.1,px'.2.2⟩
        rw [this] at es; cases es
      have nv := v
      rw [e] at px
      by_cases z : 1 < lb g p i
      · exact P'.rc G' z (fun r w => lb_kle nv w) (f2 _ two (by omega)) _ fm (f3 i b im) (M.anc _ i two im px) (M.num i b im) fun r u v => M.gap _ i two im px r u v
      · cases k : g i with
        | B => have := (law_B k).mp (G i (by omega) a); omega
        | R =>
          rw [pt_R k,M.two]
          have : kno g i = (0,0) := by unfold kno; rw [k]
          rw [this]; exact .zero G' _ (f3 i b im) fm
        | K _ => rw [lb_K k] at z; exact absurd (by decide) z
        | F _ => rw [lb_F k] at z; exact absurd (by decide) z
        | V => exact absurd k nv
        | S t _ => rw [lb_S k] at z; exact absurd (by exact_mod_cast (show 1 < lvl g t+3 by omega)) z
        | N u =>
          exfalso; refine z ?_
          rw [pt_N k] at e
          unfold lb; rw [k]; dsimp only
          split
          · rw [if_pos e]; decide
          · decide
    · -- a row `N u` that is hung on another row of the block of `u`
      have p1 : 1 ≤ p i := by have := P.ge i b im; omega
      obtain ⟨x,x3,xq,k,U,H⟩ := e3.bot P G p1 (by have := px.1; omega)
      have qi := px.1
      have Ux : Up (dep (trK p)) x i := by
        rcases U with rfl|U
        · exact ⟨px.1,px.2.2⟩
        · exact Shape.Up.trans' U ⟨px.1,px.2.2⟩
      have W := path_top M D.gr 1 (by omega) i im Ux l1.ge fun r u v => by
        have := D.up_pt b im v
        rw [pt_trK] at this; exact H r u this
      have pu : p x = u := (P.plain x x3 (by omega) fun _ _ f => by rw [k] at f; cases f).trans (pt_F k)
      have Pu := D.par (i:=x) x3 (by omega)
      rw [pt_trK,pu] at Pu
      have u3 := e3.ge G p1 (by omega)
      have tx : lb g p x = ⊤ := lb_F k
      have kn : kno g i = (0,1) := by unfold kno; rw [e1]
      rw [pt_N e1,kn]
      exact P'.rc_one G' (f2 u (by omega) (by have := Pu.1; omega)) (top_le_iff.mp (tx ▸ M.num x x3 (by omega))) (M.le x (by omega) (by omega)) (M.anc u x (by omega) (by omega) Pu)
        (fun r a b => top_le_iff.mp (tx ▸ M.gap u x (by omega) (by omega) Pu r a b)) _ fm W.1 (l1 ▸ M.num i b im) W.2
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Shape (Kd PL NoV LiftEmb dep trK lb)
/-- **`LiftEmb` is a well-quasi-order on the tapes of all chain cones without a row `V`.** No bound for the rank. -/
theorem lift_wqo_all (P : ℕ → LogicUnity.TrackA.Raw.Pat) (hP : ∀ i, InCh (P i)) (v : ∀ i, NoV (P i)) : ∃ i j, i < j ∧ LiftEmb (P i) (P j) := by
  have q : ∀ i, ∃ g n p, P i = Shape.tape g n ∧ Shape.Lw g n ∧ PL g p n := fun i => by
    obtain ⟨k,w⟩ := hP i
    obtain ⟨g,n,e,T⟩ := Shape.cone_lw w
    obtain ⟨p,H⟩ := T.par
    exact ⟨g,n,p,e,T,H⟩
  choose g n p e T H using q
  obtain ⟨i,j,f,ij,M⟩ := WqoGap.gap_thm (fun i => dep (trK (p i))) (fun i => lb (g i) (p i)) n fun i => ((H i).dp (T i).good).gr
  refine ⟨i,j,ij,?_⟩
  rw [e i,e j]
  refine (Shape.lift_iff (T i).good (T j).good).mpr ⟨f,Shape.tree_up (H i) (H j) (T i).good (T j).good M fun a a3 b c => absurd ?_ (v i a (by rw [e i,Shape.tape_length]; omega) a3)⟩
  rw [e i,Shape.kdAt_tape (T i).good (by omega) b]; exact c

/-! ## With rows `V` -/

/-- **The form of the tree theorem that rows `V` need**: the gap statement for labels in `ℕ` with two more labels `⊤ < ⊤⊤` at the top (order type ω+2). A definition, not a theorem. -/
def GapTop : Prop := ∀ (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → WithTop ℕ∞) (n : ℕ → ℕ), (∀ i, Nest.Gr (e i) (n i)) → ∃ i j f, i < j ∧ Nest.UMap (e i) (l i) (n i) (e j) (l j) (n j) f
/-- The labels with `V` on top. -/
def lbV (g : ℕ → Kd) (p : ℕ → ℕ) (i : ℕ) : WithTop ℕ∞ := match g i with | .V => ⊤ | _ => (lb g p i : WithTop ℕ∞)
theorem lbV_V {g : ℕ → Kd} {p : ℕ → ℕ} {i : ℕ} : lbV g p i = ⊤ ↔ g i = .V := by
  unfold lbV; cases g i <;> simp
theorem lbV_le {g h : ℕ → Kd} {p p' : ℕ → ℕ} {i r : ℕ} (H : lbV g p i ≤ lbV h p' r) : lb g p i ≤ lb h p' r := by
  by_cases c : h r = .V
  · have : lb h p' r = ⊤ := by unfold lb; rw [c]
    rw [this]; exact le_top
  · by_cases d : g i = .V
    · rw [lbV_V.mpr d,top_le_iff] at H; exact absurd (lbV_V.mp H) c
    · have a : lbV g p i = (lb g p i : WithTop ℕ∞) := by unfold lbV; cases q : g i <;> first | rfl | exact absurd q d
      have b : lbV h p' r = (lb h p' r : WithTop ℕ∞) := by unfold lbV; cases q : h r <;> first | rfl | exact absurd q c
      rw [a,b] at H; exact WithTop.coe_le_coe.mp H
/-- **Under `GapTop`, `LiftEmb` is a well-quasi-order on all tapes of the chain cones**, with rows `V` and with no bound for the rank. -/
theorem lift_wqo_V (T2 : GapTop) (P : ℕ → LogicUnity.TrackA.Raw.Pat) (hP : ∀ i, InCh (P i)) : ∃ i j, i < j ∧ LiftEmb (P i) (P j) := by
  have q : ∀ i, ∃ g n p, P i = Shape.tape g n ∧ Shape.Lw g n ∧ PL g p n := fun i => by
    obtain ⟨k,w⟩ := hP i
    obtain ⟨g,n,e,T⟩ := Shape.cone_lw w
    obtain ⟨p,H⟩ := T.par
    exact ⟨g,n,p,e,T,H⟩
  choose g n p e T H using q
  obtain ⟨i,j,f,ij,M⟩ := T2 (fun i => dep (trK (p i))) (fun i => lbV (g i) (p i)) n fun i => ((H i).dp (T i).good).gr
  refine ⟨i,j,ij,?_⟩
  rw [e i,e j]
  refine (Shape.lift_iff (T i).good (T j).good).mpr ⟨f,Shape.tree_up (H i) (H j) (T i).good (T j).good
    ⟨M.two,M.mono,M.le,fun a b c => lbV_le (M.num a b c),M.anc,fun z a b c d r u v => lbV_le (M.gap z a b c d r u v)⟩ fun a a3 b c => ⟨?_,fun r u v => ?_⟩⟩
  · have := M.num a a3 b
    rw [lbV_V.mpr c,top_le_iff] at this; exact lbV_V.mp this
  · have px := ((H i).dp (T i).good).par (i:=a) a3 b
    rw [Shape.pt_trK] at px
    have := M.gap _ a ((Shape.pt_two (T i).good a3 b).trans ((H i).ge a a3 b)) b px r u v
    rw [lbV_V.mpr c,top_le_iff] at this; exact lbV_V.mp this
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.tree_up
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lift_wqo_all
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lift_wqo_V
