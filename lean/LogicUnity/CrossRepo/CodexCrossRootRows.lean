import LogicUnity.CrossRepo.RoadCrossRootOpsNestMain

/-!
# CROSS-ROOT. The rows above the self-copying row

Below the tape of C, keep the first four rows and allow after them
only copies of row 4 (the shape K 4) and references to rows 5 or later.
The initial strings of pairs below C obey the condition. A limit step
preserves it. A transient step preserves it unless it opens a K 4, and
then we can read the rank directly as the diagonal power.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words PointerCover.Stack BOPath.Above.Product
open RoadCrossRoot.Calc (reach_pre)
open RoadCrossRoot.Calc.Gen (pairK pairK_F pairK_K pair_core pairR pair_cover pairR_in pair_nest prefix_lt)
open RoadCrossRoot.Walk
open RoadCrossRoot.Calc.Gen.Shape RoadCrossRoot.Calc.Gen.Shape.Kd
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open scoped Ordinal

set_option maxHeartbeats 800000

private abbrev O := Ordinal.{0}
variable {g h : ℕ → Kd} {n m a b d i j W st en : ℕ} {x y z : O} {U P : Pat}

/-- The row restriction after the first four rows of the seed of C. -/
structure Tall (g : ℕ → Kd) (n : ℕ) : Prop where
  four : 4 ≤ n
  seed : ∀ i ≤ 4, g i = pairK i
  rest : ∀ i, 5 ≤ i → i ≤ n → g i = K 4 ∨ 5 ≤ pt g i

theorem pairTall (b : ℕ) : Tall pairK (5+2*b) := by
  refine ⟨by omega,fun _ _ => rfl,fun i hi _ => ?_⟩
  rcases hi.eq_or_lt with rfl|hi
  · exact .inl rfl
  rcases Nat.mod_two_eq_zero_or_one i with h|h
  · exact .inr (pt_F (pairK_F hi h)).ge
  · right
    rw [pt_K (pairK_K hi h)]
    omega

theorem Tall.pre (H : Tall g n) (l : 4 ≤ m) (p : m ≤ n) : Tall g m :=
  ⟨l,H.seed,fun i hi h => H.rest i hi (h.trans p)⟩

theorem Tall.fourth (H : Tall g n) : g 4 = N 3 := H.seed 4 le_rfl

theorem Tall.higher (H : Tall g n) (a : 5 ≤ i) (b : i ≤ n) (k : g i ≠ K 4) :
    5 ≤ pt g i := (H.rest i a b).resolve_left k

theorem Tall.notR (H : Tall g n) (a : 5 ≤ i) (b : i ≤ n) : g i ≠ R := by
  intro e
  have t := H.higher a b (by simp [e])
  rw [pt_R e] at t
  omega

theorem Tall.agree (H : Tall g n) (E : ∀ i ≤ n, h i = g i) : Tall h n := by
  have := H.four
  refine ⟨this,fun i l => (E i (by omega)).trans (H.seed i l),fun i l u => ?_⟩
  rw [pt_congr (E i u), E i u]
  exact H.rest i l u

theorem Tall.extend (H : Tall g n) (l : n < m) (E : ∀ i ≤ n, h i = g i)
    (A : ∀ i, n < i → i ≤ m → 5 ≤ pt h i) : Tall h m ∧ 5 ≤ pt h m ∧ ∀ i, n < i → i ≤ m → 5 ≤ pt h i := by
  have t := H.agree E
  exact ⟨⟨t.four.trans l.le, t.seed, fun i a b =>
    (le_or_gt i n).elim (t.rest i a) (fun e => .inr (A i e b))⟩, A _ l le_rfl,A⟩

theorem Tall.copy (H : Tall g n) (C : CoreL W g n) (X : Cop g h st en n d)
    (a : 5 ≤ pt h (n+1)) : Tall h (n+(en-st)) ∧ 5 ≤ pt h (n+(en-st)) ∧
      ∀ i, n < i → i ≤ n+(en-st) → 5 ≤ pt h i := by
  have := H.four
  have := X.lt
  refine H.extend (by omega) X.old ?_
  intro i lo hi
  rcases X.split (by omega) hi with t|rfl|⟨r,c,e,rfl⟩
  · omega
  · exact a
  · rw [X.ptn C c e]
    have := X.sh
    have := X.ov _ c e
    omega

theorem Tall.tameCore (T : TameL W g n) (k : g n ≠ V) : CoreL W g n := by
  rcases T with C|⟨m,_,_,_,rfl,_,_,_,_,e,_⟩
  · exact C
  · exact absurd e k

theorem Tall.close (H : Tall g (n+1)) (T : TameL W g (n+1)) (f : g (n+1) = N a)
    (l : 4 ≤ n) : 5 ≤ a ∧ RepL W g a (n+1-a) := by
  have C := Tall.tameCore T (by simp [f])
  have h := H.higher (by omega) le_rfl (by simp [f])
  rw [pt_N f] at h
  obtain ⟨a3,an,fr⟩ := (law_N f).mp (C.good _ (by omega) (by omega))
  refine ⟨h, C.pre (by omega),a3,by omega,fun i x y =>
    C.refs (n+1) a (by omega) le_rfl (by rw [f]; rfl) i x (by omega),fun t p q r => ?_,fr.key⟩
  have w := C.next a t (by omega) (by omega) p r
  have := ref_F C.good (by omega) (by omega) p
  rcases Nat.lt_or_ge (a+2) (n+1) with c|c
  · have := C.refs (n+1) a (by omega) le_rfl (by rw [f]; rfl) (a+2) (by omega) c
    omega
  · rw [show a+2 = n+1 by omega,pt_N f] at w
    omega

def count (a n j : ℕ) := a-1+1*2^(j+1)*(n+1-a)

theorem count_gt (ha : 1 ≤ a) (an : a ≤ n) (j : ℕ) : n < count a n j := by
  have hh := Nat.mul_le_mul_right (n+1-a)
    (show 2 ≤ 1*2^(j+1) by rw [Nat.one_mul]; exact Nat.pow_le_pow_right (n:=2) (by omega) (show 1 ≤ j+1 by omega))
  unfold count
  omega

theorem count_strict (an : a ≤ n) (j : ℕ) : count a n j < count a n (j+1) := by
  unfold count
  rw [Nat.one_mul, Nat.one_mul]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide) (by omega)) (by omega)) _

/-- A limit row doubles a segment that starts at row 5 or later. -/
theorem Tall.expand (H : Tall g (n+1)) (T : TameL W g (n+1)) (f : g (n+1) = N a)
    (l : 4 ≤ n) (j : ℕ) :
    let r := repL g a (n+1-a)
    E (tape g (n+1)) (j+1) = some (tape r (count a n j)) ∧
    Tall r (count a n j) ∧ CoreL W r (count a n j) ∧ tape r n = tape g n := by
  obtain ⟨ha,R⟩ := H.close T f l
  have an : a ≤ n := Nat.le_of_lt_succ (ref_N T.good (by omega) le_rfl f).2
  let r := repL g a (n+1-a)
  have old : ∀ i ≤ n, r i = g i := fun i l => rep_old (by omega)
  have ln : a-1+1*(n+1-a) = n := by omega
  have G := T.good.mono (show n+1 ≤ n+1+1 by omega)
  have Gr : Good r (a-1+1*(n+1-a)+1) := by
    rw [ln]
    exact G.congr fun i l => old i (by omega)
  obtain ⟨e,A⟩ := R.rounds (j+1) le_rfl Gr
  rw [ln,tape_old G old] at e
  refine ⟨?_, ⟨l.trans (count_gt (by omega) an j).le,
    fun i hi => (old i (by omega)).trans (H.seed i hi), ?_⟩,
    R.core_all _ (by rw [Nat.one_mul]; exact Nat.one_le_two_pow) A,tape_old G old⟩
  · rw [tape_succ,row_N f,E_concat]
    exact e
  · intro i t u
    rcases le_or_gt i n with c|c
    · rw [pt_congr (old i c),rep_old (by omega)]
      exact H.rest i t (by omega)
    rcases R.kinds (show a ≤ i by omega) with v|v
    · have s := H.rest a ha (by omega)
      have L := T.good a (by omega) (by omega)
      have k := (Tall.tameCore T (by simp [f])).noV a (by omega) (by omega)
      have D : pt (repL g a (n+1-a)) i = pt g a := by
        unfold pt
        rw [v]
        cases ea : g a <;> first | rfl | exact absurd ea k | have := (law_B ea).mp L; omega
      rw [D,v]
      exact s
    · exact .inr (ha.trans v)


/-- A transient call replaces the last row by one or more rows. Away
from K 4 every new row has its main reference at least 5. -/
def CopyResult (W : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop :=
  ∃ h m, Goes g n h m ∧ TameL W h m ∧ n < m ∧ tape h n = tape g n ∧ Tall h m ∧ 5 ≤ pt h m ∧
      ∀ i, n < i → i ≤ m → 5 ≤ pt h i

private theorem of_glue {k : Kd}
    (H : Tall g (n+1)) (C : CoreL W g n) (l : 4 ≤ n)
    (s : 3 ≤ st) (t : st < en) (u : en ≤ n+1) (o : Over g st en)
    (p : ∃ z, link k = some z ∧ 5 ≤ z)
    (step : Goes g n (glue g st (n+1-st) (n+1) k) (n+(en-st)))
    (tc : CoreL W (glue g st (n+1-st) (n+1) k) (n+(en-st))) :
    CopyResult W g n := by
  have X : Cop g (glue g st (n+1-st) (n+1) k) st en n (n+1-st) :=
    ⟨s,t,u,by omega,fun i l => glue_old (by omega),fun i a _ => glue_new (by omega) a,o⟩
  refine ⟨_,_,step,.inl tc,by omega,tape_old C.good X.old,(H.pre l (by omega)).copy C X ?_⟩
  obtain ⟨z,e,h⟩ := p
  rw [pt_link (r:=z) (g:=glue g st (n+1-st) (n+1) k) (n:=n+1) (by rw [glue_at]; exact e)]
  exact h

private theorem choiceNS {st z : ℕ} (h : Nfs (g st)) (f : ∀ t, g st ≠ F t) :
    ∃ k, link k = some z ∧ ((∃ a, g st = N a ∧ k = N z) ∨ ∃ s a, g st = S s a ∧ k = S s z) := by
  rcases nfs_cases h with ⟨a,e⟩|⟨t,e⟩|⟨s,a,e⟩
  · exact ⟨N z,rfl,.inl ⟨a,e,rfl⟩⟩
  · exact absurd e (f t)
  · exact ⟨S s z,rfl,.inr ⟨s,a,e,rfl⟩⟩

theorem Tall.copy_case (H : Tall g (n+1)) (T : TameL W g (n+1))
    (l : 4 ≤ n) (kn : g (n+1) ≠ K 4) (nn : ∀ a, g (n+1) ≠ N a) :
    CopyResult W g n := by
  have G := T.good
  have L := G (n+1) (by omega) (by omega)
  have n2 : 2 ≤ n := by omega
  have G' := G.mono (show n+1 ≤ n+1+1 by omega)
  have high := H.higher (by omega) le_rfl kn
  cases f : g (n+1) with
  | B => have := (law_B f).mp L; omega
  | R => exact absurd f (H.notR (by omega) le_rfl)
  | N a => exact absurd f (nn a)
  | F z =>
    have C := Tall.tameCore T (by simp [f])
    rw [pt_F f] at high
    obtain ⟨z3,zn,⟨s,e1,nf⟩,o⟩ := (law_F f).mp L
    obtain ⟨s3,sz,sf,so,_⟩ := (law_K e1).mp (G z (by omega) (by omega))
    obtain ⟨k,q,hk⟩ := choiceNS (z:=z) sf nf
    have pt1 := pt_K e1
    have go : Goes g n (glue g s (n+1-s) (n+1) k) (n+(z-s)) := by
      refine step_FS_at n2 G' e1 nf o zn z3 zn z3 ⟨by simp [e1],fun b h x => ?_,by simp [e1],
        fun i a b => .inl (o i a b)⟩ (fun u h => h) (row_F f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_
      · rw [e1] at h; cases h; exact nf x
      all_goals first | rfl | simp [pt1]
    exact of_glue H T.drop l s3 sz zn.le so ⟨z,q,high⟩ go (C.goF f e1 hk go.2.2)
  | S t z =>
    have C := Tall.tameCore T (by simp [f])
    rw [pt_S f] at high
    obtain ⟨t3,tz,zn,⟨s,e1,nf⟩,o,Tp,fr⟩ := (law_S f).mp L
    obtain ⟨s3,st,sf,so,_⟩ := (law_K e1).mp (G t (by omega) (by omega))
    obtain ⟨k,q,hk⟩ := choiceNS (z:=z) sf nf
    have pt1 := pt_K e1
    have go : Goes g n (glue g s (n+1-s) (n+1) k) (n+(t-s)) := by
      refine step_FS_at n2 G' e1 nf o (by omega) t3 zn (by omega) fr (fun u h => Tp.trans h)
        (row_S f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_ <;> first | rfl | simp [pt1]
    exact of_glue H T.drop l s3 st (by omega) so ⟨z,q,high⟩ go (C.goS f e1 hk go.2.2)
  | K b =>
    have C := Tall.tameCore T (by simp [f])
    rw [pt_K f] at high
    obtain ⟨b3,bn,nf,o,ad,_⟩ := (law_K f).mp L
    by_cases kp : ∀ a, g b ≠ F a
    · obtain ⟨k,q,hk⟩ := choiceNS (z:=b) nf kp
      have go := step_K_at n2 G f kp hk
      exact of_glue H T.drop l b3 bn le_rfl o ⟨b,q,high⟩ go (C.goK f hk go.2.2)
    push Not at kp
    obtain ⟨a,q⟩ := kp
    have bn_eq : b = n := by have := ad a q; omega
    subst b
    have go := step_KF_at n2 G f q
    let h : ℕ → Kd := fun i => if i < n+1 then g i else if i = n+1 then S a n else V
    have eq : ∀ i ≤ n, h i = g i := fun i l => if_pos (by omega)
    refine ⟨h,n+2,go,C.goKF f q go.2.2,
      by omega,tape_old G' eq,(H.pre l (by omega)).extend (by omega) eq ?_⟩
    intro i a' b'
    rcases (show i = n+1 ∨ i = n+2 by omega) with rfl|rfl
    · rw [pt_S (t:=a) (z:=n) (g:=h) (n:=n+1) (by simp [h])]; exact high
    · rw [pt_V (g:=h) (n:=n+2) (by simp [h])]; omega
  | V =>
    obtain ⟨n5,t,_,et⟩ := (law_V f).mp L
    have ef : g (n-1) = F t := by rw [← et]; congr 1
    obtain ⟨t3,tn,_,o⟩ := (law_F ef).mp (G _ (by omega) (by omega))
    have go := step_V_at n2 G f ef
    exact of_glue H T.drop l t3 tn (by omega) o ⟨n,rfl,by omega⟩ go (T.goV f ef go.2.2)

theorem Tall.transient_strong (H : Tall g (n+1)) (T : TameL W g (n+1))
    (l : 4 ≤ n) (kn : g (n+1) ≠ K 4) (nn : ∀ a, g (n+1) ≠ N a)
    (r : HasRankRaw (tape g (n+1)) x) :
    ∃ h m, rawStep (tape g (n+1)) 0 = some (tape h m) ∧ HasRankRaw (tape h m) x ∧
      TameL W h m ∧ n < m ∧ tape h n = tape g n ∧ Tall h m ∧ 5 ≤ pt h m ∧
      ∀ i, n < i → i ≤ m → 5 ≤ pt h i := by
  obtain ⟨h,m,go,L⟩ := H.copy_case T l kn nn
  have hd := head_three' T.good (by omega) nn (H.notR (by omega) le_rfl)
  refine ⟨h,m,raw_of_goes (by omega) hd go,?_,L⟩
  have cM : Raw.case (tape g (n+1)) = .M := by
    obtain ⟨C,c⟩ := go.1
    obtain ⟨s,t,re⟩ : ∃ s t, row g (n+1) = (s,t) := ⟨_,_,rfl⟩
    unfold Raw.case
    rw [if_neg (by simp; omega),if_neg (by simp [c]),tape_succ,re,kind_concat (by simp; omega)]
    rw [re] at hd
    have ne : s.take 3 ≠ [0,1,2] := fun e => by
      cases s with
      | nil => cases e
      | cons x xs =>
        rw [List.take_succ_cons] at e
        have := (List.cons.inj e).1
        simp at *; omega
    rw [if_neg (fun h => ne h.1),if_neg (fun h => ne h.1)]
  obtain ⟨Q,q,r'⟩ := rank_m cM r
  rw [go.2.1] at q
  exact Option.some.inj q ▸ r'

theorem Tall.transient (H : Tall g (n+1)) (T : TameL W g (n+1))
    (l : 4 ≤ n) (kn : g (n+1) ≠ K 4) (nn : ∀ a, g (n+1) ≠ N a)
    (r : HasRankRaw (tape g (n+1)) x) :
    ∃ h m, rawStep (tape g (n+1)) 0 = some (tape h m) ∧ HasRankRaw (tape h m) x ∧
      TameL W h m ∧ n < m ∧ tape h n = tape g n ∧ Tall h m ∧ 5 ≤ pt h m := by
  obtain ⟨h,m,s,t,L,a,e,H',z,_⟩ := H.transient_strong T l kn nn r
  exact ⟨_,_,s,t,L,a,e,H',z⟩

end LogicUnity.CrossRepo.CodexCrossRoot

