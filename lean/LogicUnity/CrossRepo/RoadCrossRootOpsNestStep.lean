import LogicUnity.CrossRepo.RoadCrossRootOpsNestLaw
import LogicUnity.CrossRepo.RoadCrossRootOpsNestMap
/-!
# CROSS-ROOT: the raw steps keep the order of the subtrees

* `NestL W g n`: the first `n` rows satisfy `TameL W`, `SL (dep g) (num W g)` and `WL W`.
* **`NestL.step`**, **`NestL.reach`**: every tape that is reached from such a tape is such a tape, with the same `W`.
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
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach
open Kd
open Nest (Cd Mat SL Lx)
variable {g h : ℕ → Kd} {k k' : Kd} {n m a b c d q r s t y z st en x l j p i W L : ℕ} {P Q : Pat}

/-- The tapes below `pairR b`, with the order of their subtrees. -/
structure NestL (W : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop where
  two : 2 ≤ n
  tame : TameL W g n
  std : SL (dep g) (num W g) n
  wl : WL W g n

theorem lx_of (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) (n2 : 2 ≤ n) (hm : n+1 ≤ m)
    (c : dep h (n+1) < dep g (n+1) ∨ dep h (n+1) = dep g (n+1) ∧ num W h (n+1) < num W g (n+1)) : Lx (dep h) (num W h) m (dep g) (num W g) (n+1) :=
  ⟨n+1,by omega,le_rfl,fun i a b => ⟨dep_old E i (by omega),num_old G E (by omega) (by omega)⟩,.inr ⟨by omega,hm,c⟩⟩

/-! ## Rule 5 at `K b`, `F z`, `S t z` -/

theorem CoreL.goSL (C : CoreL W g (n+1)) (T : SL (dep g) (num W g) (n+1)) (w : WL W g (n+1)) (r0 : 3 ≤ st) (r1 : st < en) (el : en ≤ n+1)
    (lk : link (g (n+1)) = some z) (zl : 3 ≤ z ∧ z < n+1)
    (hk : (∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z)
    (ov : ∀ i, st < i → i ≤ n → st ≤ pt g i) (dn : dep g st ≤ dep g (n+1)) (less : num W g st < num W g (n+1))
    (hr : ∀ r, st < r → r ≤ n → (∀ r', r < r' → r' ≤ n → dep g r ≤ dep g r') → dep g r ≤ dep g (n+1) → num W g st < num W g r)
    (H : Good (glue g st (n+1-st) (n+1) k') (n+(en-st)+1)) :
    SL (dep (glue g st (n+1-st) (n+1) k')) (num W (glue g st (n+1-st) (n+1) k')) (n+(en-st)) ∧ WL W (glue g st (n+1-st) (n+1) k') (n+(en-st)) ∧
      Lx (dep (glue g st (n+1-st) (n+1) k')) (num W (glue g st (n+1-st) (n+1) k')) (n+(en-st)) (dep g) (num W g) (n+1) := by
  have X : Cop g (glue g st (n+1-st) (n+1) k') st en n (n+1-st) :=
    ⟨r0,r1,by omega,by omega,fun i l => glue_old (by omega),fun i a _ => glue_new (by omega) a,fun i a b => ov i a (by omega)⟩
  have sim : Sim (g st) k' := by
    rcases hk with ⟨a,e,f⟩|⟨s,a,e,f⟩
    · exact .inl ⟨_,_,e,f⟩
    · exact .inr (.inl ⟨_,_,_,e,f⟩)
  have kz : link k' = some z := by rcases hk with ⟨a,_,f⟩|⟨s,a,_,f⟩ <;> rw [f] <;> rfl
  have dq : dep (glue g st (n+1-st) (n+1) k') (n+1) = dep g (n+1) := by
    have p1 := pt_link lk
    have p2 : pt (glue g st (n+1-st) (n+1) k') (n+1) = z := pt_link (by rw [glue_at]; exact kz)
    rw [dep_succ (by omega),dep_succ (n:=n+1) (by omega),p1,p2,dep_old X.old z (by omega)]
  have D := dep_ov (g:=g) (st:=st) (m:=n) fun i a b => ⟨ov i a b,pt_lt (C.good i (by omega) (by omega)) (by omega)⟩
  have two : 2 ≤ n := by omega
  have nq := X.num_sh (C.pre (Nat.le_succ n)) (by rw [glue_at]; exact sim) H st le_rfl r1
  rw [show st+(n+1-st) = n+1 by omega] at nq
  rw [← and_assoc]
  refine ⟨?_,lx_of (C.good.mono (by omega)) X.old two (by omega) (.inr ⟨dq,nq.trans_lt less⟩)⟩
  refine NL.cop (C.pre (by omega)) X (T.pre (by omega)) (fun m t z a b => w m t z a (by omega)) H (by rw [glue_at]; exact sim)
    (fun r a b => (D r a b).le) (fun r a b => D r a (by omega)) (by rw [dq]; exact dn) ?_ ?_
  · rw [dq]; exact T.virt (.inr ⟨rfl,less⟩)
  · intro r a b lw e
    rw [dq] at e
    have := hr r a b lw e
    exact ⟨this.le,fun h => by omega⟩

theorem CoreL.head_num (C : CoreL W g n) (a : 3 ≤ en) (b : en ≤ n) (k0 : g en = K st) (nf : ∀ x, g st ≠ F x) : num W g st = lvl g en ∧ num W g st ≤ W+1 := by
  have G := C.good
  have r := ref_K G (by omega) b k0
  have L := (law_K k0).mp (G en (by omega) (by omega))
  rcases nfs_cases L.2.2.1 with ⟨x,q⟩|⟨x,q⟩|⟨s,x,q⟩
  · rw [num_N q,(Lev.one k0 q).lvl G (by omega) b]; omega
  · exact absurd q (nf x)
  · obtain ⟨l,L⟩ := S_lev G (by omega) (by omega) q
    have := ref_S G (by omega) (by omega) q
    refine ⟨?_,C.top (by omega) (by omega) q⟩
    rw [num_S q,L.lvl G (by omega) (by omega),(L.up k0 q).lvl G (by omega) b]

/-- Rows after `st` that end above a row `K st`, or are not deeper than row `n+1`. -/
theorem CoreL.goSL_FS (C : CoreL W g (n+1)) (T : SL (dep g) (num W g) (n+1)) (w : WL W g (n+1)) (en3 : 3 ≤ en) (el : en < n+1) (k0 : g en = K st) (nf : ∀ x, g st ≠ F x)
    (o : ∀ i, en < i → i < n+1 → en ≤ pt g i) (kz : g (n+1) = F en ∧ z = en ∨ g (n+1) = S en z)
    (hk : (∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z)
    (H : Good (glue g st (n+1-st) (n+1) k') (n+(en-st)+1)) :
    SL (dep (glue g st (n+1-st) (n+1) k')) (num W (glue g st (n+1-st) (n+1) k')) (n+(en-st)) ∧ WL W (glue g st (n+1-st) (n+1) k') (n+(en-st)) ∧
      Lx (dep (glue g st (n+1-st) (n+1) k')) (num W (glue g st (n+1-st) (n+1) k')) (n+(en-st)) (dep g) (num W g) (n+1) := by
  have G := C.good
  have r := ref_K G (by omega) (by omega) k0
  have hn := C.head_num en3 (by omega) k0 nf
  have lk : link (g (n+1)) = some z := by
    rcases kz with ⟨e,rfl⟩|e <;> rw [e] <;> rfl
  have zl : en ≤ z ∧ z < n+1 := by
    rcases kz with ⟨e,rfl⟩|e
    · omega
    · have := ref_S G (by omega) le_rfl e; omega
  have ptk := pt_K k0
  have ov : ∀ i, st < i → i ≤ n → st ≤ pt g i := fun i a b => by
    rcases Nat.lt_trichotomy i en with v|rfl|v
    · exact C.refs en st (by omega) (by omega) (by rw [k0]; rfl) i a v
    · omega
    · have := o i v (by omega); omega
  have D := dep_ov (g:=g) (st:=st) (m:=n) fun i a b => ⟨ov i a b,pt_lt (G i (by omega) (by omega)) (by omega)⟩
  have D2 := dep_ov (g:=g) (st:=en) (m:=n) fun i a b => ⟨o i a (by omega),pt_lt (G i (by omega) (by omega)) (by omega)⟩
  have de : dep g en = dep g st+1 := by rw [dep_succ (by omega),ptk]
  have dn : dep g (n+1) = dep g z+1 := by rw [dep_succ (by rw [pt_link lk]; omega),pt_link lk]
  have dz : dep g en ≤ dep g z := by
    rcases zl.1.eq_or_lt with v|v
    · rw [v]
    · exact (D2 z v (by omega)).le
  have num1 : num W g st < num W g (n+1) := by
    rcases kz with ⟨e,_⟩|e
    · rw [num_F e]; omega
    · rw [num_S e]; omega
  refine C.goSL T w r.1 r.2 (by omega) lk (by omega) hk ov (by omega) num1 (fun i a b lw e => ?_) H
  rcases Nat.lt_trichotomy i en with v|rfl|v
  · rw [num_K (C.kids (by omega) (by omega) k0 a v (by have := lw en v (by omega); omega))]; omega
  · rw [num_K k0]; omega
  · refine num1.trans_le ?_
    have lw' : ∀ r', i < r' → r' ≤ n+1 → dep g i ≤ dep g r' := fun r' u v => by
      rcases v.eq_or_lt with rfl|v
      · exact e
      · exact lw r' u (by omega)
    rcases kz with ⟨f,rfl⟩|f
    · exact T.sib i (n+1) (by omega) (by omega) le_rfl (fun r' u v => lw' r' u (by omega)) (by have := D2 i v b; omega)
    · exact w (n+1) en z (by omega) le_rfl f i v (by omega) lw'

theorem CoreL.goSL_K (C : CoreL W g (n+1)) (T : SL (dep g) (num W g) (n+1)) (w : WL W g (n+1)) (e : g (n+1) = K b) (nf : ∀ x, g b ≠ F x)
    (hk : (∃ a, g b = N a ∧ k' = N b) ∨ ∃ s a, g b = S s a ∧ k' = S s b)
    (H : Good (glue g b (n+1-b) (n+1) k') (n+(n+1-b)+1)) :
    SL (dep (glue g b (n+1-b) (n+1) k')) (num W (glue g b (n+1-b) (n+1) k')) (n+(n+1-b)) ∧ WL W (glue g b (n+1-b) (n+1) k') (n+(n+1-b)) ∧
      Lx (dep (glue g b (n+1-b) (n+1) k')) (num W (glue g b (n+1-b) (n+1) k')) (n+(n+1-b)) (dep g) (num W g) (n+1) := by
  have G := C.good
  have r := ref_K G (by omega) le_rfl e
  have hn := C.head_num (by omega) le_rfl e nf
  have dn : dep g (n+1) = dep g b+1 := by rw [dep_succ (by rw [pt_K e]; omega),pt_K e]
  refine C.goSL T w r.1 r.2 le_rfl (by rw [e]; rfl) r hk (fun i a b' => C.refs (n+1) b (by omega) le_rfl (by rw [e]; rfl) i a (by omega)) (by omega)
    (by rw [num_K e]; omega) (fun i a b' _ f => ?_) H
  rw [num_K (C.kids (by omega) le_rfl e a (by omega) (by omega))]; omega

/-! ## Rule 5 at `K n` over `F a`, and at `V` -/

theorem run_top (H : RunL g t p) (a : t < i) (b : i ≤ t+2*p) : (∃ x, g i = K x) ∨ ∃ x, g i = F x := by
  rcases Nat.even_or_odd (i-t) with ⟨u,e⟩|⟨u,e⟩
  · obtain ⟨j,rfl⟩ : ∃ j, u = j+1 := ⟨u-1,by omega⟩
    have := (H j (by omega)).2
    rw [show t+2+2*j = i by omega] at this; exact .inl ⟨_,this⟩
  · have := (H u (by omega)).1
    rw [show t+1+2*u = i by omega] at this; exact .inr ⟨_,this⟩
theorem num_top (H : (∃ x, g i = K x) ∨ ∃ x, g i = F x) : num W g i = W+2 := by
  rcases H with ⟨x,e⟩|⟨x,e⟩
  · exact num_K e
  · exact num_F e

theorem CoreL.goSL_KF (C : CoreL W g (n+1)) (T : SL (dep g) (num W g) (n+1)) (w : WL W g (n+1)) (e : g (n+1) = K n) (f : g n = F a)
    (E : ∀ i ≤ n, h i = g i) (h1 : h (n+1) = S a n) (h2 : h (n+2) = V) (H : Good h (n+2+1)) :
    SL (dep h) (num W h) (n+2) ∧ WL W h (n+2) ∧
      Lx (dep h) (num W h) (n+2) (dep g) (num W g) (n+1) := by
  have G := C.good
  have n3 := (ref_K G (by omega) le_rfl e).1
  have ra := ref_F G (m:=n) (by omega) (by omega) f
  obtain ⟨p,p1,p2⟩ := C.run n a (by omega) le_rfl f e
  obtain ⟨y,ya,nf⟩ := ((law_F f).mp (G n (by omega) (by omega))).2.2.1
  have ry := ref_K G (by omega) (by omega) ya
  have hn := C.head_num (en:=a) ra.1 (by omega) ya nf
  have od := dep_old E
  have on : ∀ i, 1 ≤ i → i ≤ n → num W h i = num W g i := fun i a b => num_old (G.mono (by omega)) E a b
  have lv : lvl h a = lvl g a := by
    obtain ⟨l,L⟩ := key_lev G a (by omega) (by omega) ⟨y,ya,nf⟩
    rw [L.lvl G (by omega) (by omega),(L.old (G.mono (by omega)) E (by omega) (by omega)).lvl H (by omega) (by omega)]
  have n1 : num W h (n+1) = lvl g a+1 := by rw [num_S h1,lv]
  have nm : num W h (n+1) ≤ W+1 := by
    obtain ⟨l,L⟩ := key_lev G a (by omega) (by omega) ⟨y,ya,nf⟩
    have := C.wt a 0 l ra.1 (by omega) L (fun j h => by omega)
    rw [n1,L.lvl G (by omega) (by omega)]; omega
  have d1 : dep h (n+1) = dep g n+1 := by rw [dep_succ (by rw [pt_S h1]; omega),pt_S h1,od n le_rfl]
  have d1' : dep g (n+1) = dep g n+1 := by rw [dep_succ (by rw [pt_K e]; omega),pt_K e]
  have d2 : dep h (n+2) = dep h (n+1)+1 := by rw [dep_succ (by rw [pt_V h2]; omega),pt_V h2]; rfl
  have T1 : SL (dep h) (num W h) (n+1) := T.lower (fun i a b => ⟨od i b,on i (by omega) b⟩) (by omega) (by rw [num_K e]; omega)
  have tops : ∀ i, a ≤ i → i ≤ n → num W g i = W+2 := fun i u v => by
    rcases u.eq_or_lt with rfl|u
    · exact num_K ya
    · rcases v.eq_or_lt with rfl|v
      · exact num_F f
      · exact num_top (run_top p2 u (by omega))
  have da : dep g a = dep g y+1 := by rw [dep_succ (by rw [pt_K ya]; omega),pt_K ya]
  have Dy : ∀ i, y < i → i ≤ n → dep g y < dep g i := fun i u v => by
    rcases Nat.lt_or_ge a i with c|c
    · have := C.deep (by omega) (Nat.le_succ n) (z:=a) (by rw [f]; rfl) i c v; omega
    · exact C.deep (by omega) (by omega) (z:=y) (by rw [ya]; rfl) i u c
  rw [← and_assoc]
  refine ⟨?_,lx_of (G.mono (by omega)) E (by omega) (by omega) (.inr ⟨by omega,by rw [num_K e]; omega⟩)⟩
  constructor
  · refine T1.snoc (by omega) d2 (fun p p3 pn Cp => ?_) (fun p q i p3 pq i1 hi Cp M => ?_)
    · have nq := Cp.num
      rw [on p (by omega) (by omega)] at nq
      have low : ∀ r, p < r → r ≤ n → dep g p ≤ dep g r := fun r u v => by
        have := Cp.low r u (by omega); rwa [od p (by omega),od r v] at this
      rcases Nat.lt_trichotomy p y with v|rfl|v
      · have := Cp.path y v (by omega) fun r u v' => by
          rw [od y (by omega)]
          rcases v'.eq_or_lt with rfl|v'
          · have := Dy n (by omega) le_rfl; omega
          · rw [od r (by omega)]; exact Dy r u (by omega)
        rw [on y (by omega) (by omega)] at this; omega
      · omega
      · have : num W g p = W+2 := by
          rcases Nat.lt_or_ge p a with c|c
          · exact num_K (C.kids (by omega) (by omega) ya v c (by have := low a c (by omega); omega))
          · exact tops p c (by omega)
        omega
    · have c0 : q ≤ n := by omega
      have M1 := M i i1 (by omega)
      rw [hi,d1,od p (by omega),od (p+i) (by omega),od q c0,on (p+i) (by omega) (by omega)] at M1
      have g1 := M1.2.2
      have := T.std p q i p3 pq i1 (by omega) ⟨by rw [← on p (by omega) (by omega),← on q (by omega) c0]; exact Cp.num,fun r u v => by
          have := Cp.low r u v; rwa [od p (by omega),od r (by omega)] at this,by rw [← od p (by omega),← od q c0]; exact Cp.le,fun r u v lw => by
          have := Cp.path r u v fun r' u' v' => by rw [od r (by omega),od r' (by omega)]; exact lw r' u' v'
          rwa [on q (by omega) c0,on r (by omega) (by omega)] at this⟩ (fun j u v => by
          have := M j u (by omega)
          rwa [od p (by omega),od q c0,od (q+j) (by omega),od (p+j) (by omega),on (q+j) (by omega) (by omega),on (p+j) (by omega) (by omega)] at this) (by rw [hi,d1']; exact g1)
      rw [hi,d1',num_K e] at this; omega
  · intro m t z m1 mn em r tr rm lw
    rcases (show m ≤ n ∨ m = n+1 ∨ m = n+2 by omega) with c|rfl|rfl
    · exact (WL.congr (fun m t z a b => w m t z a (by omega)) (G.mono (by omega)) E : WL W h n) m t z m1 c em r tr rm lw
    · rw [h1] at em; cases em
      rw [on r (by omega) (by omega),tops r tr.le (by omega)]; omega
    · rw [h2] at em; cases em

theorem NestL.goSL_V (T : NestL W g (n+1)) (e : g (n+1) = V) (f : g (n-1) = F t) (H : Good (glue g t (n+1-t) (n+1) (K n)) (n+(n-1-t)+1)) :
    SL (dep (glue g t (n+1-t) (n+1) (K n))) (num W (glue g t (n+1-t) (n+1) (K n))) (n+(n-1-t)) ∧ WL W (glue g t (n+1-t) (n+1) (K n)) (n+(n-1-t)) ∧
      Lx (dep (glue g t (n+1-t) (n+1) (K n))) (num W (glue g t (n+1-t) (n+1) (K n))) (n+(n-1-t)) (dep g) (num W g) (n+1) := by
  rcases T.tame with C|⟨m,t0,p,l,mn,C,G,e1,e2,_,mt,rn,lv,w⟩
  · exact absurd e (C.noV _ (by omega) le_rfl)
  obtain rfl : n = m+1 := by omega
  rw [show m+1-1 = m by omega] at f H ⊢
  obtain rfl : t = t0 := by rw [f] at e1; cases e1; rfl
  have G := C.good
  have t3 := ref_F G (by omega) (by omega) f
  obtain ⟨y,ty⟩ := lv.isK
  set h : ℕ → Kd := glue g t (m+1+1-t) (m+1+1) (K (m+1)) with hh
  have h1 : h (m+2) = K (m+1) := glue_at
  have ovt : ∀ i, t < i → i ≤ m+1 → t ≤ pt g i := fun i a b => by
    rcases b.eq_or_lt with rfl|b
    · rw [pt_S e2]; omega
    · rcases (show i ≤ m by omega).eq_or_lt with rfl|b
      · rw [pt_F f]
      · exact C.refs m t (by omega) (by omega) (by rw [f]; rfl) i a b
  have X : Cop g h t m (m+1) (m+1+1-t) := ⟨t3.1,t3.2,by omega,by omega,fun i l => glue_old (by omega),fun i a _ => glue_new (by omega) a,fun i a b => ovt i a (by omega)⟩
  have D := dep_ov (g:=g) (st:=t) (m:=m+1) fun i a b => ⟨ovt i a b,pt_lt (G i (by omega) (by omega)) (by omega)⟩
  have sh := X.dep_sh C
  have od := dep_old X.old
  have on : ∀ i, 1 ≤ i → i ≤ m+1 → num W h i = num W g i := fun i a b => num_old G X.old a b
  have dV : dep g (m+1+1) = dep g (m+1)+1 := by rw [dep_succ (by rw [pt_V e]; omega),pt_V e]; rfl
  have d2 : dep h (m+1+1) = dep g (m+1+1) := by rw [dep_succ (by rw [pt_K h1]; omega),pt_K h1,od _ le_rfl,dV]
  have tops : ∀ i, t ≤ i → i < m → num W g i = W+2 := fun i u v => by
    rcases u.eq_or_lt with rfl|u
    · exact num_K ty
    · exact num_top (run_top rn u (by omega))
  have kt : ∀ i, t < i → i < m → (∃ x, g i = K x) ∨ ∃ x, g i = F x := fun i u v => run_top rn u (by omega)
  have top' : ∀ i, t < i → i < m → (∃ x, h (i+(m+1+1-t)) = K x) ∨ ∃ x, h (i+(m+1+1-t)) = F x := fun i u v => by
    rcases kt i u v with ⟨x,q⟩|⟨x,q⟩
    · exact .inl ⟨_,by rw [X.new i u v,q]; rfl⟩
    · exact .inr ⟨_,by rw [X.new i u v,q]; rfl⟩
  have nS : num W g (m+1) ≤ W+1 := C.top (by omega) le_rfl e2
  obtain ⟨c,hc⟩ : ∃ c, dep g (m+1+1) = dep g t+c := ⟨dep g (m+1+1)-dep g t,by have := D (m+1) (by omega) le_rfl; omega⟩
  rw [← and_assoc]
  refine ⟨?_,lx_of G X.old (by omega) (by omega) (.inr ⟨d2,by rw [num_V e,num_K h1]; omega⟩)⟩
  constructor
  · refine (T.std.pre (Nat.le_succ _)).copy (c:=c) (d:=m+1+1-t) (st:=t) (en:=m) t3.1 t3.2 (by omega) (by omega) (fun i a b => ⟨od i b,on i (by omega) b⟩)
      (fun i a b => ⟨by have := sh i a b; omega,?_⟩) ?_ (fun r a b => (D r a b).le) (fun r a b => D r a (by omega)) ?_ ?_
    · rw [tops i a b]
      rcases a.eq_or_lt with rfl|a
      · rw [show t+(m+1+1-t) = m+2 by omega,num_K h1]
      · exact num_top (top' i a b)
    · rw [← hc]
      exact T.std.virt (.inr ⟨rfl,by rw [num_V e,tops t le_rfl t3.2]; omega⟩)
    · intro p a b lw q
      rcases b.eq_or_lt with rfl|b
      · omega
      · have := lw (m+1) b le_rfl; omega
    · intro p q a b lw e1 a1 a2 q1 _ pa j _
      exfalso
      rw [tops q a1 a2] at q1 pa
      rcases b.eq_or_lt with rfl|b
      · omega
      · have := pa (m+1) b le_rfl (fun r' u v => by omega) (by omega); omega
  · intro m' t' z m1 mn em r tr rm lw
    rcases Nat.lt_or_ge (m+1) m' with c|c
    · exfalso
      rcases Nat.lt_or_ge (m+2) m' with c'|c'
      · obtain ⟨i,rfl⟩ : ∃ i, m' = i+(m+1+1-t) := ⟨m'-(m+1+1-t),by omega⟩
        rcases top' i (by omega) (by omega) with ⟨x,q⟩|⟨x,q⟩ <;> rw [q] at em <;> cases em
      · obtain rfl : m' = m+2 := by omega
        rw [h1] at em; cases em
    · exact (WL.congr (fun m t z a b => T.wl m t z a (by omega)) G X.old : WL W h (m+1)) m' t' z m1 c em r tr rm lw

/-! ## Rule 4 -/

namespace RepL
variable (R : RepL W g a L)
include R
theorem copX (c1 : 1 ≤ c) : Cop (repL g a L) (repL g a L) a (a+L) (a-1+c*L) (c*L) ∧ repL g a L (a-1+c*L+1) = g a := by
  have three := R.three; have one := R.one
  have cl : L ≤ c*L := Nat.le_mul_of_pos_left _ c1
  have nw : ∀ i, a ≤ i → repL g a L (i+c*L) = (repL g a L i).up a (c*L) := fun i l => rep_add one l c
  refine ⟨⟨three,by omega,by omega,by omega,fun _ _ => rfl,fun i x _ => nw i x.le,fun i x y => by
    rw [pt_congr (g:=g) (rep_old y)]; exact R.ov i x y⟩,?_⟩
  rw [show a-1+c*L+1 = a+c*L by omega,nw a le_rfl,R.at_a,R.self_up]
theorem per (i1 : a ≤ i) (i2 : i < a+L) : ∀ c, Good (repL g a L) (a-1+(c+1)*L+1) →
    dep (repL g a L) (i+c*L) = dep (repL g a L) i ∧ num W (repL g a L) (i+c*L) = num W (repL g a L) i := by
  have three := R.three; have one := R.one
  intro c G
  rcases Nat.eq_zero_or_pos c with rfl|c1
  · simp
  have sl : (c+1)*L = c*L+L := by ring
  have C := R.core_all c c1 (G.mono (by omega))
  obtain ⟨X,lst⟩ := R.copX c1
  have G' : Good (repL g a L) (a-1+c*L+(a+L-a)+1) := by rw [show a-1+c*L+(a+L-a) = a-1+(c+1)*L by omega]; exact G
  have q := X.dep_sh C i i1 i2
  have q' := X.num_sh C (.inr (.inr (by rw [lst,R.at_a]))) G' i i1 i2
  refine ⟨?_,q'⟩
  have p1 := pt_lt (C.good a (by omega) (by have : L ≤ c*L := Nat.le_mul_of_pos_left _ c1; omega)) (by omega)
  have p2 : pt (repL g a L) (a-1+c*L+1) = pt (repL g a L) a := by
    have key : ∀ {x}, repL g a L x = g a → g a ≠ V → g a ≠ B → pt (repL g a L) x = pt g a := fun e v b => by
      cases f : g a with
      | B => exact absurd f b
      | V => exact absurd f v
      | R => rw [pt_R f,pt_R (e.trans f)]
      | N z => rw [pt_N f,pt_N (e.trans f)]
      | K z => rw [pt_K f,pt_K (e.trans f)]
      | F z => rw [pt_F f,pt_F (e.trans f)]
      | S t z => rw [pt_S f,pt_S (e.trans f)]
    have v : g a ≠ V := by rw [← R.at_a]; exact R.noV_all (by omega)
    have b : g a ≠ B := fun b => by have := (law_B b).mp (R.core.good a (by omega) (by omega)); omega
    rw [key lst v b,key R.at_a v b]
  have : dep (repL g a L) (a-1+c*L+1) = dep (repL g a L) a := by
    rw [dep_succ (n:=a) p1,dep_succ (n:=a-1+c*L+1) (by omega),p2]
  omega

theorem std_all (T : SL (dep g) (num W g) (a-1+L+1)) (w : WL W g (a-1+L)) (dl : dep g (a-1+L+1) = dep g a+1) (Do : ∀ i, a < i → i ≤ a-1+L → dep g a < dep g i) :
    ∀ c, 1 ≤ c → Good (repL g a L) (a-1+c*L+1) → SL (dep (repL g a L)) (num W (repL g a L)) (a-1+c*L) ∧ WL W (repL g a L) (a-1+c*L) := by
  have three := R.three; have one := R.one
  have E : ∀ i ≤ a-1+L, repL g a L i = g i := fun i l => rep_old (by omega)
  have od := dep_old E
  have on : ∀ i, 1 ≤ i → i ≤ a-1+L → num W (repL g a L) i = num W g i := fun i a b => num_old R.core.good E a b
  intro c c1
  induction c, c1 using Nat.le_induction with
  | base =>
    intro _; rw [Nat.one_mul]
    exact ⟨(T.pre (Nat.le_succ _)).congr fun i a b => ⟨od i b,on i (by omega) b⟩,w.congr R.core.good E⟩
  | succ c c1 ih =>
    intro G
    have cl : L ≤ c*L := Nat.le_mul_of_pos_left _ c1
    have sl : (c+1)*L = c*L+L := by ring
    have G1 : Good (repL g a L) (a-1+c*L+1) := G.mono (by omega)
    have C := R.core_all c c1 G1
    obtain ⟨T1,w1⟩ := ih G1
    obtain ⟨X,lst⟩ := R.copX c1
    have per : ∀ k ≤ c, ∀ i, a ≤ i → i < a+L → dep (repL g a L) (i+k*L) = dep (repL g a L) i ∧ num W (repL g a L) (i+k*L) = num W (repL g a L) i :=
      fun k kc i i1 i2 => R.per i1 i2 k (G.mono (by have := Nat.mul_le_mul_right L (show k+1 ≤ c+1 by omega); omega))
    -- every row from `a` on in the form `i+k*L`
    have split : ∀ r, a ≤ r → r ≤ a-1+(c+1)*L → ∃ i k, k ≤ c ∧ a ≤ i ∧ i < a+L ∧ r = i+k*L := fun r u v => by
      refine ⟨a+(r-a)%L,(r-a)/L,?_,by omega,by have := Nat.mod_lt (r-a) one; omega,by have := Nat.mod_add_div (r-a) L; rw [Nat.mul_comm] at this; omega⟩
      have : (r-a)/L < c+1 := (Nat.div_lt_iff_lt_mul one).mpr (by omega)
      omega
    have Dl : ∀ r, a ≤ r → r ≤ a-1+(c+1)*L → dep (repL g a L) a ≤ dep (repL g a L) r := fun r u v => by
      obtain ⟨i,k,kc,i1,i2,rfl⟩ := split r u v
      rw [(per k kc i i1 i2).1]
      rcases i1.eq_or_lt with rfl|i1
      · exact le_rfl
      · rw [od a (by omega),od i (by omega)]; exact (Do i i1 (by omega)).le
    have la := per c le_rfl a le_rfl (by omega)
    rw [show a+c*L = a-1+c*L+1 by omega] at la
    have l1 := per 1 c1 a le_rfl (by omega)
    rw [show a+1*L = a-1+L+1 by omega,od a (by omega),on a (by omega) (by omega)] at l1
    have := NL.cop C X T1 w1 (by rw [show a-1+c*L+(a+L-a) = a-1+(c+1)*L by omega]; exact G) (.inr (.inr (by rw [lst,R.at_a])))
      (fun r u v => Dl r u.le (by omega)) (fun r u v => by rw [od a (by omega),od r (by omega)]; exact Do r u (by omega)) la.1.ge ?_ ?_
    · rwa [show a-1+c*L+(a+L-a) = a-1+(c+1)*L by omega] at this
    · -- the subtree of a row before `a` that reaches the copy
      intro p q i p3 pq qn hi Cp M gt
      have qa : q < a := by
        by_contra c0
        have := Dl q (by omega) (by omega); omega
      obtain ⟨i0,h0⟩ : ∃ i0, q+i0 = a-1+L+1 := ⟨a-1+L+1-q,by omega⟩
      have ii : i0 ≤ i := by omega
      have Tv := T.virt (x:=dep g a) (y:=num W g a) (.inl (by omega)) p q i0 p3 pq (by omega) h0
        ⟨by rw [← on p (by omega) (by omega),← on q (by omega) (by omega)]; exact Cp.num,fun r u v => by
          have := Cp.low r u v; rwa [od p (by omega),od r (by omega)] at this,by rw [← od p (by omega),← od q (by omega)]; exact Cp.le,fun r u v lw => by
          have := Cp.path r u v fun r' u' v' => by rw [od r (by omega),od r' (by omega)]; exact lw r' u' v'
          rwa [on q (by omega) (by omega),on r (by omega) (by omega)] at this⟩ (fun j u v => by
          have := M j u (by omega)
          rwa [od p (by omega),od q (by omega),od (q+j) (by omega),od (p+j) (by omega),on (q+j) (by omega) (by omega),on (p+j) (by omega) (by omega)] at this)
        (by rw [la.1,od a (by omega),od q (by omega)] at gt; exact gt)
      rw [la.1,od a (by omega),od p (by omega),od q (by omega),on a (by omega) (by omega)]
      rcases ii.eq_or_lt with rfl|ii
      · rw [od (p+i0) (by omega),on (p+i0) (by omega) (by omega)]; exact Tv
      · exfalso
        have := M i0 (by omega) ii
        rw [h0,l1.1,l1.2,od p (by omega),od q (by omega),od (p+i0) (by omega),on (p+i0) (by omega) (by omega)] at this
        omega
    · intro r u v lw e
      obtain ⟨i,k,kc,i1,i2,rfl⟩ := split r u.le (by omega)
      rw [(per k kc i i1 i2).1,la.1] at e
      rcases i1.eq_or_lt with rfl|i1
      swap
      · rw [od a (by omega),od i (by omega)] at e
        have := Do i i1 (by omega); omega
      refine ⟨(per k kc a le_rfl (by omega)).2.ge,fun _ j jl => ?_⟩
      obtain ⟨i,k',kc',i1',i2',e1⟩ := split (a+k*L+j) (by omega) (by omega)
      have kk : k ≤ k' := by
        by_contra c0
        have := Nat.mul_le_mul_right L (show k'+1 ≤ k by omega)
        rw [show (k'+1)*L = k'*L+L by ring] at this; omega
      have e2 : a+j = i+(k'-k)*L := by
        have : k'*L = k*L+(k'-k)*L := by rw [← Nat.add_mul]; congr 1; omega
        omega
      have v1 := per k' kc' i i1' i2'
      have v2 := per (k'-k) (by omega) i i1' i2'
      rw [e1,e2,v1.1,v1.2,v2.1,v2.2]; exact ⟨rfl,rfl⟩
end RepL

/-! ## All steps -/

/-- **A raw step keeps the order of the subtrees.** The cases are those of `TameL.step`. -/
theorem NestL.step (T : NestL W g n) (e : rawStep (tape g n) j = some Q) :
    ∃ h m, Q = tape h m ∧ NestL W h m ∧ Lx (dep h) (num W h) m (dep g) (num W g) n := by
  have G := T.tame.good
  rcases Nat.lt_or_ge n 3 with small|big
  · -- at most two rows
    have c := T.two
    have cp : ∀ i, 1 ≤ i → i ≤ 2 → i ≤ n → g i = B := fun i a b c => by
      have L := G i a (by omega)
      cases k : g i with
      | B => rfl
      | R => have := (law_R k).mp L; omega
      | N a => have := (law_N k).mp L; omega
      | K a => have := (law_K k).mp L; omega
      | F a => have := (law_F k).mp L; omega
      | S a b => have := (law_S k).mp L; omega
      | V => have := (law_V k).mp L; omega
    obtain rfl : n = 2 := by omega
    unfold rawStep at e
    rw [show Raw.case (tape g 2) = .zero by unfold Raw.case; rw [if_pos (by simp)]] at e
    cases e
  obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have n2 : 2 ≤ n := by omega
  have L := G (n+1) (by omega) (by omega)
  have dropped : ∀ {Q}, some (tape g (n+1)).dropLast = some Q → ∃ h m, Q = tape h m ∧ NestL W h m ∧ Lx (dep h) (num W h) m (dep g) (num W g) (n+1) := fun q => by
    obtain rfl := Option.some.inj q
    exact ⟨g,n,tape_dropLast,⟨n2,.inl T.tame.drop,T.std.pre (by omega),fun m t z a b => T.wl m t z a (by omega)⟩,n+1,by omega,le_rfl,fun i _ _ => ⟨rfl,rfl⟩,.inl (by omega)⟩
  have ifz : ∀ {o : Option Pat} {Q}, (if j = 0 then o else none) = some Q → o = some Q := fun q => by
    split at q
    · exact q
    · cases q
  unfold rawStep at e
  by_cases cd : Raw.case (tape g (n+1)) = .del
  · rw [cd] at e; exact dropped (ifz e)
  obtain ⟨ck,cn⟩ := case_last n2 cd
  have two : (tape g n).length ≠ 1 := by simp; omega
  have hd : (∀ a, g (n+1) ≠ N a) → g (n+1) ≠ R → Raw.case (tape g (n+1)) = .M := fun hN hR => by
    have q := head_three' G n2 hN hR
    obtain ⟨s,l',re⟩ : ∃ s l, row g (n+1) = (s,l) := ⟨_,_,rfl⟩
    rw [ck,tape_succ,re,kind_concat two]
    rw [re] at q
    have ne : s.take 3 ≠ [0,1,2] := fun e => by
      cases s with
      | nil => cases e
      | cons x xs =>
        rw [List.take_succ_cons] at e
        have := (List.cons.inj e).1
        simp at *; omega
    rw [if_neg (fun h => ne h.1),if_neg (fun h => ne h.1)]
  have fin : ∀ {h m}, Goes g n h m → Raw.case (tape g (n+1)) = .M → NestL W h m → Lx (dep h) (num W h) m (dep g) (num W g) (n+1) →
      ∃ h m, Q = tape h m ∧ NestL W h m ∧ Lx (dep h) (num W h) m (dep g) (num W g) (n+1) := fun {h m} go c t z => by
    rw [c] at e
    have := ifz e
    rw [go.2.1] at this
    exact ⟨h,m,(Option.some.inj this).symm,t,z⟩
  have core : g (n+1) ≠ V → CoreL W g (n+1) := fun v => by
    rcases T.tame with C|⟨m,_,_,_,q,_,_,_,_,f,_⟩
    · exact C
    · obtain rfl : n = m+1 := by omega
      exact absurd f v
  cases f : g (n+1) with
  | B => have := (law_B f).mp L; omega
  | R =>
    have : Raw.case (tape g (n+1)) = .successor := by
      rw [ck,tape_succ,row_R f,kind_concat two,if_neg (by simp),if_pos (by simp)]
    rw [this] at e; exact dropped (ifz e)
  | N a =>
    have C := core (by rw [f]; exact fun h => by cases h)
    obtain ⟨a3,an,fr⟩ := (law_N f).mp L
    have : Raw.case (tape g (n+1)) = .limit := (case_of_N n2 f).resolve_right cd
    rw [this] at e; dsimp only at e
    rw [tape_succ,row_N f,E_concat] at e
    have R : RepL W g a (n+1-a) := by
      refine ⟨C.pre (by omega),a3,by omega,fun i x y => C.refs (n+1) a (by omega) le_rfl (by rw [f]; rfl) i x (by omega),fun t p q r => ?_,fr.key⟩
      have w := C.next a t (by omega) (by omega) p r
      rcases Nat.lt_or_ge (a+2) (n+1) with c|c
      · have := C.refs (n+1) a (by omega) le_rfl (by rw [f]; rfl) (a+2) (by omega) c
        have := ref_F G (by omega) (by omega) p; omega
      · rw [show a+2 = n+1 by omega,pt_N f] at w
        have := ref_F G (by omega) (by omega) p; omega
    have E : ∀ i ≤ n, repL g a (n+1-a) i = g i := fun i l => rep_old (by omega)
    have ln : a-1+1*(n+1-a) = n := by omega
    have G' : Good (repL g a (n+1-a)) (a-1+1*(n+1-a)+1) := by rw [ln]; exact Good.congr (G.mono (by omega)) fun i l => E i (by omega)
    obtain ⟨r,H⟩ := R.rounds (j+1) le_rfl G'
    rw [ln,tape_old (G.mono (by omega)) E] at r
    have e' : Eiter a (j+1) (tape g n) = some Q := e
    rw [r] at e'
    have ln' : a-1+(n+1-a) = n := by omega
    have S := R.std_all (by rw [ln']; exact T.std) (by rw [ln']; exact fun m t z a b => T.wl m t z a (by omega)) (by
      rw [ln',dep_succ (by rw [pt_N f]; omega),pt_N f]) (fun i u v => C.deep (by omega) le_rfl (z:=a) (by rw [f]; rfl) i u (by omega)) _
      (by rw [Nat.one_mul]; exact Nat.one_le_two_pow) H
    refine ⟨repL g a (n+1-a),a-1+1*2^(j+1)*(n+1-a),(Option.some.inj e').symm,⟨by have := Nat.le_mul_of_pos_left (n+1-a) (show 0 < 1*2^(j+1) by positivity); omega,.inl (R.core_all (1*2^(j+1)) (by rw [Nat.one_mul]; exact Nat.one_le_two_pow) H),S.1,S.2⟩,?_⟩
    have P1 := R.per (i:=a) le_rfl (by omega) 1 (H.mono (by have := Nat.mul_le_mul_right (n+1-a) (show 2 ≤ 1*2^(j+1) by rw [Nat.one_mul]; exact Nat.pow_le_pow_right (n:=2) (by omega) (show 1 ≤ j+1 by omega)); omega))
    rw [show a+1*(n+1-a) = n+1 by omega,dep_old E a (by omega)] at P1
    refine lx_of (G.mono (by omega)) E n2 (by have := Nat.mul_le_mul_right (n+1-a) (show 2 ≤ 1*2^(j+1) by rw [Nat.one_mul]; exact Nat.pow_le_pow_right (n:=2) (by omega) (show 1 ≤ j+1 by omega)); omega) (.inl ?_)
    rw [P1.1,dep_succ (g:=g) (n:=n+1) (by rw [pt_N f]; omega),pt_N f]; omega
  | F z =>
    have C := core (by rw [f]; exact fun h => by cases h)
    obtain ⟨z3,zn,⟨st,e1,nf⟩,o⟩ := (law_F f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have G' : Good g (n+1) := G.mono (by omega)
    have pt1 : pt g z = st := pt_K e1
    have go : ∀ k', ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) → Goes g n (glue g st (n+1-st) (n+1) k') (n+(z-st)) := fun k' hk => by
      refine step_FS_at n2 G' e1 nf o zn z3 zn z3 ⟨by simp [e1],fun b f x => ?_,by simp [e1],
        fun i a b => .inl (o i a b)⟩ (fun u T => T) (row_F f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_
      · rw [e1] at f; cases f; exact nf x
      all_goals first | rfl | simp [pt1]
    obtain ⟨_,_,sf,_⟩ := (law_K e1).mp (G z (by omega) (by omega))
    rcases nfs_cases sf with ⟨a,q⟩|⟨a,q⟩|⟨s,a,q⟩
    · have hk : (∃ a, g st = N a ∧ N z = N z) ∨ ∃ s a, g st = S s a ∧ N z = S s z := .inl ⟨a,q,rfl⟩
      have S := C.goSL_FS T.std T.wl z3 zn e1 nf o (.inl ⟨f,rfl⟩) hk (go _ hk).2.2
      exact fin (go _ hk) cM ⟨by omega,.inl (C.goF f e1 hk (go _ hk).2.2),S.1,S.2.1⟩ S.2.2
    · exact absurd q (nf a)
    · have hk : (∃ a, g st = N a ∧ S s z = N z) ∨ ∃ s' a, g st = S s' a ∧ S s z = S s' z := .inr ⟨s,a,q,rfl⟩
      have S := C.goSL_FS T.std T.wl z3 zn e1 nf o (.inl ⟨f,rfl⟩) hk (go _ hk).2.2
      exact fin (go _ hk) cM ⟨by omega,.inl (C.goF f e1 hk (go _ hk).2.2),S.1,S.2.1⟩ S.2.2
  | S t z =>
    have C := core (by rw [f]; exact fun h => by cases h)
    obtain ⟨t3,tz,zn,⟨st,e1,nf⟩,o,Tp,fr⟩ := (law_S f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have G' : Good g (n+1) := G.mono (by omega)
    have pt1 : pt g t = st := pt_K e1
    have go : ∀ k', ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) → Goes g n (glue g st (n+1-st) (n+1) k') (n+(t-st)) := fun k' hk => by
      refine step_FS_at n2 G' e1 nf o (by omega) t3 zn (by omega) fr (fun u U => Tp.trans U) (row_S f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_ <;>
        first | rfl | simp [pt1]
    obtain ⟨_,_,sf,_⟩ := (law_K e1).mp (G t (by omega) (by omega))
    rcases nfs_cases sf with ⟨a,q⟩|⟨a,q⟩|⟨s,a,q⟩
    · have hk : (∃ a, g st = N a ∧ N z = N z) ∨ ∃ s a, g st = S s a ∧ N z = S s z := .inl ⟨a,q,rfl⟩
      have S := C.goSL_FS T.std T.wl t3 (by omega) e1 nf o (.inr f) hk (go _ hk).2.2
      exact fin (go _ hk) cM ⟨by omega,.inl (C.goS f e1 hk (go _ hk).2.2),S.1,S.2.1⟩ S.2.2
    · exact absurd q (nf a)
    · have hk : (∃ a, g st = N a ∧ S s z = N z) ∨ ∃ s' a, g st = S s' a ∧ S s z = S s' z := .inr ⟨s,a,q,rfl⟩
      have S := C.goSL_FS T.std T.wl t3 (by omega) e1 nf o (.inr f) hk (go _ hk).2.2
      exact fin (go _ hk) cM ⟨by omega,.inl (C.goS f e1 hk (go _ hk).2.2),S.1,S.2.1⟩ S.2.2
  | K b =>
    have C := core (by rw [f]; exact fun h => by cases h)
    obtain ⟨b3,bn,nf,o,ad,_⟩ := (law_K f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    rcases nfs_cases nf with ⟨a,q⟩|⟨a,q⟩|⟨s,a,q⟩
    · have hk : (∃ a, g b = N a ∧ N b = N b) ∨ ∃ s a, g b = S s a ∧ N b = S s b := .inl ⟨a,q,rfl⟩
      have go := step_K_at n2 G f (by simp [q]) hk
      have S := C.goSL_K T.std T.wl f (by simp [q]) hk go.2.2
      exact fin go cM ⟨by omega,.inl (C.goK f hk go.2.2),S.1,S.2.1⟩ S.2.2
    · obtain rfl : b = n := by have := ad a q; omega
      have go := step_KF_at n2 G f q
      have S := C.goSL_KF T.std T.wl f q (fun i l => if_pos (by omega)) (by simp) (by simp) go.2.2
      exact fin go cM ⟨by omega,C.goKF f q go.2.2,S.1,S.2.1⟩ S.2.2
    · have hk : (∃ a, g b = N a ∧ S s b = N b) ∨ ∃ s' a, g b = S s' a ∧ S s b = S s' b := .inr ⟨s,a,q,rfl⟩
      have go := step_K_at n2 G f (by simp [q]) hk
      have S := C.goSL_K T.std T.wl f (by simp [q]) hk go.2.2
      exact fin go cM ⟨by omega,.inl (C.goK f hk go.2.2),S.1,S.2.1⟩ S.2.2
  | V =>
    obtain ⟨n5,t,es,ef⟩ := (law_V f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have ef : g (n-1) = F t := by rw [← ef]; congr 1
    have go := step_V_at n2 G f ef
    have S := T.goSL_V f ef go.2.2
    exact fin go cM ⟨by omega,.inl (T.tame.goV f ef go.2.2),S.1,S.2.1⟩ S.2.2

/-- **All tapes that are reached keep the order of the subtrees,** and they are smaller in the lexicographic order of the rows. -/
theorem NestL.reach (T : NestL W g n) (w : Reaches (tape g n) Q) : ∃ h m, Q = tape h m ∧ NestL W h m ∧
    (h = g ∧ m = n ∨ Lx (dep h) (num W h) m (dep g) (num W g) n) := by
  unfold Reaches at w
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨g,n,rfl,T,.inl ⟨rfl,rfl⟩⟩
  | head s _ ih =>
    obtain ⟨h,m,rfl,T',z⟩ := ih
    obtain ⟨j,e⟩ := s
    obtain ⟨h',m',e',T'',z'⟩ := T'.step e
    refine ⟨h',m',e',T'',.inr ?_⟩
    rcases z with ⟨rfl,rfl⟩|z
    · exact z'
    · exact z'.trans z
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.NestL.reach
