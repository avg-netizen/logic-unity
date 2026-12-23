import LogicUnity.CrossRepo.RoadCrossRootOpsNestMain
/-!
# CROSS-ROOT: below `C` as a whole there is an infinite antichain

`nest_wqo` needs one bound `θ < C`. Here is a sequence of tapes `P k` of the chain cones with ranks below `C`, reached from `pairR (k+1)`: the tape `P k` has two rows `S` of level `k+2` and only one of each smaller level from 2 on.
* **`nest_antichain`**: for `i ≠ j` there is no injective map of the rows of `P i` into the rows of `P j` that keeps kind and level; the references and the gap condition are not used.
So with exact levels no relation of this kind is a well-quasi-order for all ranks below `C`, and also not for all ranks below a larger bound.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Shape (Kd NestEmb dep num kno kdAt Lev lvl glue Goes)
open Shape.Kd
variable {x y z θ : O} {i j k m n b c s t : ℕ} {s' : ℕ → ℕ} {P Q U : Pat} {g h : ℕ → Kd}

/-- A tape reached from `pairR c`. -/
structure InP (c : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop where
  good : Shape.Good g (n+1)
  cone : Reaches (pairR c) (Shape.tape g n)
theorem InP.goes (H : InP c g (n+1)) (n2 : 2 ≤ n) (hN : ∀ a, g (n+1) ≠ N a) (hR : g (n+1) ≠ R) (q : Goes g n h m) : InP c h m :=
  ⟨q.2.2,H.cone.trans (.call ⟨0,Shape.raw_of_goes n2 (head_three H.good n2 hN hR) q⟩)⟩

/-- Row `t` is a head, and the rows after it are `b` pairs `F t`, `K`. -/
structure HP (c : ℕ) (g : ℕ → Kd) (t n b : ℕ) : Prop where
  cone : InP c g n
  len : n = t+2*b
  three : 3 ≤ t
  isF : ∀ c < b, g (t+1+2*c) = F t
  nxK : ∀ c < b, g (t+2+2*c) = K (t+1+2*c)

/-- The next head, with one pair less. -/
theorem HP.up (H : HP c g t n (b+1)) : ∃ h, HP c h (n+1) (n+1+2*b) b ∧ (∀ i < n, h i = g i) ∧ h n = S t (n-1) ∧ h (n+1) = K n := by
  have l := H.len; have t3 := H.three
  obtain ⟨n,rfl⟩ : ∃ q, n = q+1 := ⟨n-1,by omega⟩
  have e : g (n+1) = K n := by have := H.nxK b (by omega); rwa [show t+2+2*b = n+1 by omega,show t+1+2*b = n by omega] at this
  have f : g n = F t := by have := H.isF b (by omega); rwa [show t+1+2*b = n by omega] at this
  have C1 := H.cone.goes (by omega) (by simp [e]) (by simp [e]) (Shape.step_KF_at (by omega) H.cone.good e f)
  set g1 : ℕ → Kd := fun i => if i < n+1 then g i else if i = n+1 then S t n else V with hg1
  have o1 : ∀ i < n+1, g1 i = g i := fun i l => if_pos l
  have s1 : g1 (n+1) = S t n := by rw [hg1]; dsimp only; rw [if_neg (by omega),if_pos rfl]
  have v1 : g1 (n+1+1) = V := by rw [hg1]; dsimp only; rw [if_neg (by omega),if_neg (by omega)]
  have C2 := InP.goes (n:=n+1) C1 (by omega) (by simp [v1]) (by simp [v1]) (Shape.step_V_at (by omega) C1.good v1 (t:=t) (by rw [show n+1-1 = n by omega,o1 n (by omega)]; exact f))
  set g2 : ℕ → Kd := glue g1 t (n+1+1-t) (n+1+1) (K (n+1)) with hg2
  have o2 : ∀ i ≤ n+1, g2 i = g1 i := fun i l => Shape.glue_old (by omega)
  have k2 : g2 (n+2) = K (n+1) := Shape.glue_at
  have nw : ∀ i, t < i → g2 (i+(n+2-t)) = (g1 i).up t (n+2-t) := fun i l => Shape.glue_new (by omega) l
  refine ⟨g2,⟨by rw [show n+1+1+2*b = n+1+(n+1-1-t) by omega]; exact C2,rfl,by omega,fun c l => ?_,fun c l => ?_⟩,fun i l => (o2 i (by omega)).trans (o1 i l),(o2 _ le_rfl).trans s1,k2⟩
  · have := nw (t+1+2*c) (by omega)
    rw [o1 _ (by omega),H.isF c (by omega),Shape.Kd.up,Shape.up_ge le_rfl] at this
    rw [show n+1+1+1+2*c = t+1+2*c+(n+2-t) by omega,this]; congr 1; omega
  · have := nw (t+2+2*c) (by omega)
    rw [o1 _ (by omega),H.nxK c (by omega),Shape.Kd.up,Shape.up_ge (by omega)] at this
    rw [show n+1+1+2+2*c = t+2+2*c+(n+2-t) by omega,this]; congr 1; omega

/-- The rows of level from 2 on: only up to level `k`, and one of each level. -/
def Once (g : ℕ → Kd) (n k : ℕ) (s : ℕ → ℕ) : Prop := ∀ i, 3 ≤ i → i ≤ n → ∀ j, 2 ≤ j → kno g i = (0,j) → j ≤ k ∧ i = s j

theorem HP.up' (H : HP c g t n (b+1)) (L : Lev g t (k+1)) (o : Once g n (k+1) s') : ∃ h s', HP c h (n+1) (n+1+2*b) b ∧ Lev h (n+1) (k+2) ∧ Once h (n+1+2*b) (k+2) s' ∧
    h n = S t (n-1) ∧ h (n+1) = K n ∧ kno h n = (0,k+2) := by
  obtain ⟨h,H',E,e1,e2⟩ := H.up
  have l := H.len; have t3 := H.three
  have G : Shape.Good g (n-1+1) := H.cone.good.mono (by omega)
  have L' : Lev h t (k+1) := L.old G (fun i a => E i (by omega)) (by omega) (by omega)
  have kn : kno h n = (0,k+2) := by unfold kno; rw [e1]; dsimp only; rw [L'.lvl H'.cone.good (by omega) (by omega)]
  refine ⟨h,fun j => if j = k+2 then n else s' j,H',.up e2 e1 L',fun i a b' j j2 e => ?_,e1,e2,kn⟩
  rcases Nat.lt_trichotomy i n with c'|rfl|c'
  · have q := (Shape.kno_congr G (fun i _ b => E i (by omega)) (i:=i) (by omega) (by omega)).1
    rw [q] at e
    have := o i a (by omega) j j2 e
    exact ⟨by omega,by dsimp only; rw [if_neg (by omega)]; exact this.2⟩
  · rw [kn] at e; cases e; exact ⟨le_rfl,(if_pos rfl).symm⟩
  · exfalso
    have : (∃ x, h i = K x) ∨ ∃ x, h i = F x := by
      rcases (show i = n+1 ∨ n+1 < i by omega) with rfl|c'
      · exact .inl ⟨_,e2⟩
      · exact Shape.run_top (t:=n+1) (p:=b) (fun j l => ⟨H'.isF j l,H'.nxK j l⟩) c' b'
    unfold kno at e
    rcases this with ⟨x,q⟩|⟨x,q⟩ <;> rw [q] at e <;> cases e

theorem headStair (c : ℕ) : ∀ k b, b+k = c → ∃ g t n s, HP c g t n b ∧ Lev g t (k+1) ∧ Once g n (k+1) s := by
  intro k
  induction k with
  | zero =>
    intro b e
    obtain rfl : b = c := by omega
    refine ⟨pairK,5,5+2*b,id,⟨⟨pairK_good _,.refl _⟩,rfl,by omega,fun j l => (pairK_run b j l).1,fun j l => (pairK_run b j l).2⟩,pairK_lev,fun i a b' j j2 e => ?_⟩
    exfalso
    rcases (show i = 3 ∨ i = 4 ∨ i = 5 ∨ 5 < i by omega) with rfl|rfl|rfl|h
    · cases (show kno pairK 3 = (0,0) from rfl).symm.trans e; omega
    · cases (show kno pairK 4 = (0,1) from rfl).symm.trans e; omega
    · cases (show kno pairK 5 = (1,0) from rfl).symm.trans e
    · unfold kno at e
      rcases Shape.run_top (pairK_run b) h b' with ⟨x,q⟩|⟨x,q⟩ <;> rw [q] at e <;> cases e
  | succ k ih =>
    intro b e
    obtain ⟨g,t,n,s,H,L,o⟩ := ih (b+1) (by omega)
    obtain ⟨h,s',H',L',o',_⟩ := H.up' L o
    exact ⟨h,_,_,s',H',L',o'⟩

/-- The tapes of the antichain. -/
theorem headStair_top (k : ℕ) : ∃ g n s, 4 ≤ n ∧ InP (k+1) g (n+1) ∧ kno g n = (0,k+2) ∧ kno g (n+1) = (0,k+2) ∧ Once g n (k+2) s := by
  obtain ⟨g,t,n,s,H,L,o⟩ := headStair (k+1) k 1 (by omega)
  obtain ⟨h,s',H',L',o',e1,e2,kn⟩ := H.up' L o
  have l := H.len; have t3 := H.three
  have G := H'.cone.good
  have X := H'.cone.goes (n:=n) (by omega) (by simp [e2]) (by simp [e2]) (Shape.step_K_at (by omega) G e2 (by simp [e1]) (k':=S t n) (.inr ⟨t,_,e1,rfl⟩))
  rw [show n+(n+1-n) = n+1 by omega] at X
  have E : ∀ i ≤ n, glue h n (n+1-n) (n+1) (S t n) i = h i := fun i l => Shape.glue_old (by omega)
  have G' : Shape.Good h (n+1) := G.mono (by omega)
  have kc := fun i (a : 1 ≤ i) (b : i ≤ n) => (Shape.kno_congr G' (fun i _ b => E i b) a b).1
  obtain ⟨y,q1,q2⟩ : ∃ y, h (n+1) = K y ∧ y = n := ⟨n,e2,rfl⟩
  have Lt : lvl h t = k+1 := by
    have := kn; unfold kno at this; rw [e1] at this; simpa using this
  refine ⟨_,n,s',by omega,X,(kc n (by omega) le_rfl).trans kn,?_,fun i a b j j2 e => ?_⟩
  · unfold kno; rw [Shape.glue_at]; dsimp only
    rw [Shape.lvl_congr G' (fun i _ b => E i b) t (by omega) (by omega),Lt]
  · rw [kc i (by omega) b] at e
    exact o' i a (by omega) j j2 e

/-- **An infinite antichain below `C`.** -/
theorem nest_antichain : ∃ P : ℕ → Pat, (∀ k, InCh (P k) ∧ ∃ x < coreBound, HasRankRaw (P k) x) ∧
    (∀ i j, i ≠ j → ∀ f : ℕ → ℕ, (∀ a a', 3 ≤ a → a < a' → a' ≤ (P i).length → f a ≠ f a') →
      ¬ ∀ a, 3 ≤ a → a ≤ (P i).length → 3 ≤ f a ∧ f a ≤ (P j).length ∧ kno (kdAt (P j)) (f a) = kno (kdAt (P i)) a) ∧
    ∀ i j, i ≠ j → ¬ NestEmb (P i) (P j) := by
  choose g n s n4 H k1 k2 o using headStair_top
  have low : ∀ k, InCh (Shape.tape (g k) (n k+1)) ∧ ∃ x < coreBound, HasRankRaw (Shape.tape (g k) (n k+1)) x := fun k => by
    obtain ⟨i,w⟩ := pairR_in (k+1)
    obtain ⟨y,ry⟩ := ((rootAt epsilon_jump i).1.reached w).ranked
    obtain ⟨x,lx,rx⟩ := reach_rank (H k).cone ry
    exact ⟨⟨i,w.trans (H k).cone⟩,x,lx.trans_lt (pair_low ry),rx⟩
  have key : ∀ i j, i ≠ j → ∀ f : ℕ → ℕ, (∀ a a', 3 ≤ a → a < a' → a' ≤ (Shape.tape (g i) (n i+1)).length → f a ≠ f a') →
      ¬ ∀ a, 3 ≤ a → a ≤ (Shape.tape (g i) (n i+1)).length → 3 ≤ f a ∧ f a ≤ (Shape.tape (g j) (n j+1)).length ∧
        kno (kdAt (Shape.tape (g j) (n j+1))) (f a) = kno (kdAt (Shape.tape (g i) (n i+1))) a := by
    intro i j ij f inj M
    rw [Shape.tape_length] at inj M
    rw [Shape.tape_length] at M
    have kc := fun i a (a1 : 1 ≤ a) (b : a ≤ n i+1) => (Shape.kno_congr (H i).good (fun a a1 b => Shape.kdAt_tape (H i).good a1 b) a1 b).1
    have m1 := M (n i) (by have := n4 i; omega) (by omega)
    have m2 := M (n i+1) (by have := n4 i; omega) le_rfl
    have n4i := n4 i
    rw [kc i _ (by omega) (by omega),k1 i] at m1
    rw [kc i _ (by omega) (by omega),k2 i] at m2
    rw [kc j _ (by omega) (by omega)] at m1
    rw [kc j _ (by omega) (by omega)] at m2
    have ne := inj (n i) (n i+1) (by omega) (by omega) le_rfl
    have at1 : ∀ x, 3 ≤ x → x ≤ n j+1 → kno (g j) x = (0,i+2) → x = s j (i+2) ∧ i < j := fun x a b e => by
      rcases b.eq_or_lt with rfl|b
      · rw [k2 j] at e; cases e; omega
      · have := o j x a (by omega) (i+2) (by omega) e
        exact ⟨this.2,by omega⟩
    exact ne ((at1 _ m1.1 m1.2.1 m1.2.2).1.trans (at1 _ m2.1 m2.2.1 m2.2.2).1.symm)
  obtain ⟨P,hP⟩ : ∃ P : ℕ → Pat, ∀ k, P k = Shape.tape (g k) (n k+1) := ⟨_,fun _ => rfl⟩
  simp only [← hP] at low key
  refine ⟨P,low,key,fun i j ij ⟨f,M⟩ => key i j ij f (fun a a' a3 l b => (M.mono a' (by omega) a l (by omega)).ne) fun a a3 b => ⟨?_,M.le a (by omega) (by omega),M.kind a (by omega) a3⟩⟩
  have := M.mono a (by omega) 2 (by omega) le_rfl; rw [M.two] at this; omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nest_antichain
