import LogicUnity.CrossRepo.RoadCrossRootOpsNestAnti
/-!
# CROSS-ROOT: an infinite antichain of names below `C`

If the last row `S t n` of the tapes of `nest_antichain` is replaced by a second row `S t (n-1)`, a sibling of row `n`, then the tapes are calls of limit tapes of a chain cone, so they are least tapes.
* **`names_antichain`**: names `U k` below `C`; for `i ≠ j` no injective map of the rows of the least tape of `U i` into the rows of the least tape of `U j` keeps kind and level.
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
open Shape (Kd NestEmb dep num kno kdAt Lev lvl glue Goes openH)
open Shape.Kd
variable {x y θ : O} {i j k m n a b c s t z : ℕ} {s' : ℕ → ℕ} {P Q U : Pat} {g h : ℕ → Kd} {u v : CNam} {k' : Kd}

theorem InP.pre' (h1 : InP c g n) (two : 2 ≤ m) (l : m ≤ n) : InP c g m := by
  obtain ⟨i,w⟩ := pairR_in c
  refine ⟨h1.good.mono (by omega),h1.cone.trans (reach_pre ((rootAt epsilon_jump i).1.reached (w.trans h1.cone)) ?_ (by simpa using two))⟩
  rw [← Shape.tape_take l]; exact List.take_prefix _ _
theorem InP.congr (h1 : InP c g n) (E : ∀ i ≤ n, h i = g i) : InP c h n := by
  refine ⟨Shape.Good.congr h1.good fun i l => E i (by omega),?_⟩
  rw [Shape.tape_old h1.good E]; exact h1.cone
/-- A row `k'` can follow. -/
def NxP (c : ℕ) (g : ℕ → Kd) (n : ℕ) (k' : Kd) : Prop := InP c (ext g n k') (n+1)
theorem NxP.of {m n : ℕ} (h1 : InP c h m) (l : n+1 ≤ m) (one : 1 ≤ n) (E : ∀ i ≤ n, h i = g i) (e : h (n+1) = k') : NxP c g n k' := by
  refine (h1.pre' (by omega) l).congr fun i a => ?_
  rcases Nat.lt_or_ge n i with c|c
  · obtain rfl : i = n+1 := by omega
    rw [ext_new,e]
  · rw [ext_old c,E i c]
theorem NxP.upK (n2 : 2 ≤ n) (h1 : NxP c g n (K b)) (e : g b = S t a) : NxP c g n (S t b) := by
  obtain ⟨b3,bn,_⟩ := (Shape.law_K ext_new).mp (h1.good (n+1) (by omega) (by omega))
  have X := InP.goes (n:=n) h1 n2 (by simp [ext_new]) (by simp [ext_new]) (Shape.step_K_at (k':=S t b) n2 h1.good ext_new (by rw [ext_old (by omega),e]; simp) (.inr ⟨t,a,by rw [ext_old (by omega)]; exact e,rfl⟩))
  exact NxP.of X (by omega) (by omega) (fun i l => by rw [Shape.glue_old (by omega),ext_old l]) Shape.glue_at
theorem InP.goS (h1 : InP c g (n+1)) (n2 : 2 ≤ n) (e : g (n+1) = S t z) (e1 : g t = K s)
    (hk : (∃ a, g s = N a ∧ k' = N z) ∨ ∃ t' a, g s = S t' a ∧ k' = S t' z) : InP c (glue g s (n+1-s) (n+1) k') (n+(t-s)) := by
  have G := h1.good
  obtain ⟨t3,tz,zn,kt,o,T,fr⟩ := (Shape.law_S e).mp (G (n+1) (by omega) (by omega))
  have G' : Shape.Good g (n+1) := G.mono (by omega)
  have pt1 : Shape.pt g t = s := Shape.pt_K e1
  obtain ⟨y,k0,nf⟩ := kt
  obtain rfl : s = y := by rw [e1] at k0; cases k0; rfl
  refine h1.goes n2 (by simp [e]) (by simp [e]) (Shape.step_FS_at n2 G' e1 nf o (by omega) t3 zn (by omega) fr (fun u U => T.trans U) (Shape.row_S e)
    (by simp) ?_ ?_ rfl rfl hk ?_ ?_) <;> first | rfl | simp [pt1]
theorem NxP.downS (n2 : 2 ≤ n) : ∀ t, NxP c g n (S t z) → NxP c g n (N z) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h1
    obtain ⟨t3,tz,zn,⟨st,e1,nf⟩,_⟩ := (Shape.law_S ext_new).mp (h1.good (n+1) (by omega) (by omega))
    obtain ⟨s3,sl,sf,_⟩ := (Shape.law_K e1).mp (h1.good t (by omega) (by omega))
    have old : ∀ {k}, ∀ i ≤ n, glue (ext g n (S t z)) st (n+1-st) (n+1) k i = g i := fun {k} i l => by rw [Shape.glue_old (by omega),ext_old l]
    rcases Shape.nfs_cases sf with ⟨a,f⟩|⟨x,f⟩|⟨t',a,f⟩
    · exact NxP.of (InP.goS h1 n2 ext_new e1 (.inl ⟨a,f,rfl⟩)) (by omega) (by omega) old Shape.glue_at
    · exact absurd f (nf x)
    · have := (Shape.law_S f).mp (h1.good st (by omega) (by omega))
      exact ih t' (by omega) (NxP.of (InP.goS h1 n2 ext_new e1 (.inr ⟨t',a,f,rfl⟩)) (by omega) (by omega) old Shape.glue_at)
/-- **A second row `S`.** If `N n` can follow row `n`, then row `n` can be repeated, and the tape is a least tape. -/
theorem NxP.twice (h1 : NxP c g n (N n)) (e : g n = S t z) (n3 : 3 ≤ n) :
    ∃ h, InP c h (n+1) ∧ Early (Shape.tape h (n+1)) ∧ (∀ i ≤ n, h i = g i) ∧ h (n+1) = S t z := by
  have n2 : 2 ≤ n := by omega
  have cs : Raw.case (Shape.tape (ext g n (N n)) (n+1)) = .limit := by
    rcases Shape.case_of_N n2 (ext_new (g:=g) (n:=n) (k:=N n)) with c|c
    · exact c
    · exfalso
      have k := copied_N h1.good n2 ext_new
      unfold Raw.case kind at c
      rw [if_neg (by rw [Shape.tape_length]; omega),if_neg k] at c
      split at c
      · cases c
      split at c
      · cases c
      · split at c
        · cases c
        · split at c <;> cases c
  obtain ⟨p,q⟩ := Shape.raw_open h1.good ext_new cs
  rw [show n+(n+1-n) = n+1 by omega] at p q
  obtain ⟨i,w⟩ := pairR_in c
  have r := (Shape.law_S ((ext_old le_rfl).trans e)).mp (h1.good n (by omega) (by omega))
  refine ⟨_,⟨q,h1.cone.trans (.call ⟨_,p⟩)⟩,early_call (w.trans h1.cone) cs p,fun i l => by rw [openH,if_pos (by omega),ext_old l],?_⟩
  rw [openH,if_neg (by omega),show n+1-(n+1-n) = n by omega,ext_old le_rfl,e,Shape.Kd.up,Shape.up_lt (by omega),Shape.up_lt (by omega)]

/-- The tapes of the antichain. -/
theorem twin (k : ℕ) : ∃ g n s, 4 ≤ n ∧ InP (k+1) g (n+1) ∧ Early (Shape.tape g (n+1)) ∧ kno g n = (0,k+2) ∧ kno g (n+1) = (0,k+2) ∧ Once g n (k+2) s := by
  obtain ⟨g,t,n,s,H,L,o⟩ := headStair (k+1) k 1 (by omega)
  obtain ⟨h,s',H',L',o',e1,e2,kn⟩ := H.up' L o
  have l := H.len; have t3 := H.three
  have X : NxP (k+1) h n (K n) := NxP.of (H'.cone) (by omega) (by omega) (fun _ _ => rfl) e2
  obtain ⟨f,F1,F2,F3,F4⟩ := NxP.twice (NxP.downS (by omega) t (X.upK (by omega) e1)) e1 (by omega)
  have G' : Shape.Good h (n+1) := H'.cone.good.mono (by omega)
  have kc := fun i (a : 1 ≤ i) (b : i ≤ n) => (Shape.kno_congr G' (fun i _ b => F3 i b) a b).1
  have Lt : lvl h t = k+1 := by
    have := kn; unfold kno at this; rw [e1] at this; simpa using this
  refine ⟨f,n,s',by omega,F1,F2,(kc n (by omega) le_rfl).trans kn,?_,fun i a b j j2 e => ?_⟩
  · unfold kno; rw [F4]; dsimp only
    rw [Shape.lvl_congr G' (fun i _ b => F3 i b) t (by omega) (by omega),Lt]
  · rw [kc i (by omega) b] at e
    exact o' i a (by omega) j j2 e

/-- **An infinite antichain of names below `C`.** -/
theorem names_antichain : ∃ U : ℕ → CNam, (∀ k, (U k).ord < coreBound) ∧
    (∀ i j, i ≠ j → ∀ f : ℕ → ℕ, (∀ a a', 3 ≤ a → a < a' → a' ≤ (CNam.leastT (U i)).length → f a ≠ f a') →
      ¬ ∀ a, 3 ≤ a → a ≤ (CNam.leastT (U i)).length → 3 ≤ f a ∧ f a ≤ (CNam.leastT (U j)).length ∧ kno (kdAt (CNam.leastT (U j))) (f a) = kno (kdAt (CNam.leastT (U i))) a) ∧
    ∀ i j, i ≠ j → ¬ nestC (U i) (U j) := by
  choose g n s n4 H E k1 k2 o using twin
  have nm : ∀ k, ∃ u : CNam, CNam.leastT u = Shape.tape (g k) (n k+1) ∧ u.ord < coreBound := fun k => by
    obtain ⟨u,e,_⟩ := name_of_early (E k)
    obtain ⟨i,w⟩ := pairR_in (k+1)
    obtain ⟨y,ry⟩ := ((rootAt epsilon_jump i).1.reached w).ranked
    obtain ⟨x,lx,rx⟩ := reach_rank (H k).cone ry
    refine ⟨u,e,?_⟩
    have := CNam.leastT_rank u
    rw [e] at this
    rw [hasRankRaw_unique this rx]; exact lx.trans_lt (pair_low ry)
  choose U eU lU using nm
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
  simp only [← eU] at key
  refine ⟨U,lU,key,fun i j ij ⟨f,M⟩ => key i j ij f (fun a a' a3 l b => (M.mono a' (by omega) a l (by omega)).ne) fun a a3 b => ⟨?_,M.le a (by omega) (by omega),M.kind a (by omega) a3⟩⟩
  have := M.mono a (by omega) 2 (by omega) le_rfl; rw [M.two] at this; omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.names_antichain
