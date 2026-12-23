import LogicUnity.CrossRepo.RoadCrossRootOpsLiftLaw
/-!
# CROSS-ROOT: the raw steps keep the law for the rows `S`

* `LiftL W g n`: `NestL W g n` and `HL W g n`.
* **`LiftL.step`**, **`LiftL.reach`**: every tape that is reached from such a tape is such a tape, with the same `W`.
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
open Nest (Cd Mat SL Lx Rl)
variable {g h : ℕ → Kd} {k k' : Kd} {n m a b c d q r s t y z st en x l j p i W L u₀ : ℕ} {P Q : Pat}

/-- The laws of `NestL` and the law for the rows `S`. -/
structure LiftL (W : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop where
  nest : NestL W g n
  hl : HL W g n

/-- If the new row `n+1` is smaller than the row at its place, then nothing after it has to be compared. -/
theorem hl_strict (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) (y1 : 1 ≤ y) (ym : y < m) (mn : m ≤ n) (hi : m+i = n+1)
    (s : dep h (n+1)+dep g y < dep g (y+i)+dep g m ∨ dep h (n+1)+dep g y = dep g (y+i)+dep g m ∧ num W h (n+1) < num W g (y+i)) :
    ∀ j, i ≤ j → m+j ≤ u₀ → Mat (dep h) (num W h) y m j → dep h m < dep h (m+j) → Rl (dep h) (num W h) y m j := fun j ij _ M gt => by
  have od := dep_old E
  have o1 := od y (by omega); have o2 := od m mn; have o3 := od (y+i) (by omega)
  have o4 := num_old (W:=W) G E (i:=y+i) (by omega) (by omega)
  rcases ij.eq_or_lt with rfl|c
  · unfold Rl; rw [hi]; omega
  · exfalso
    have := M i (by omega) c
    rw [hi] at this; omega

theorem CoreL.goHL (C : CoreL W g (n+1)) (T : HL W g (n+1)) (r0 : 3 ≤ st) (r1 : st < en) (el : en ≤ n+1)
    (lk : link (g (n+1)) = some z) (zl : 3 ≤ z ∧ z < n+1)
    (hk : (∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z)
    (ov : ∀ i, st < i → i ≤ n → st ≤ pt g i) (less : num W g st < num W g (n+1))
    (H : Good (glue g st (n+1-st) (n+1) k') (n+(en-st)+1)) : HL W (glue g st (n+1-st) (n+1) k') (n+(en-st)) := by
  have X : Cop g (glue g st (n+1-st) (n+1) k') st en n (n+1-st) :=
    ⟨r0,r1,by omega,by omega,fun i l => glue_old (by omega),fun i a _ => glue_new (by omega) a,fun i a b => ov i a (by omega)⟩
  have sim : Sim (g st) (glue g st (n+1-st) (n+1) k' (n+1)) := by
    rw [glue_at]
    rcases hk with ⟨a,e,f⟩|⟨s,a,e,f⟩
    · exact .inl ⟨_,_,e,f⟩
    · exact .inr (.inl ⟨_,_,_,e,f⟩)
  have kz : link k' = some z := by rcases hk with ⟨a,_,f⟩|⟨s,a,_,f⟩ <;> rw [f] <;> rfl
  have dq : dep (glue g st (n+1-st) (n+1) k') (n+1) = dep g (n+1) := by
    have p1 := pt_link lk
    have p2 : pt (glue g st (n+1-st) (n+1) k') (n+1) = z := pt_link (by rw [glue_at]; exact kz)
    rw [dep_succ (by omega),dep_succ (n:=n+1) (by omega),p1,p2,dep_old X.old z (by omega)]
  have C' := C.pre (Nat.le_succ n)
  have Mn := X.num_sh C' sim H
  have nq := Mn st le_rfl r1
  rw [show st+(n+1-st) = n+1 by omega] at nq
  refine HL.cop C' X (T.pre (Nat.le_succ n)) Mn (fun m t z a b e => ?_) (fun m t z y i m1 mn em et i1 hi M gt => ?_)
  · obtain ⟨t0,z0,e0,u,v⟩ := X.labels C' sim a b e
    refine ⟨t0,z0,e0,u,fun q => v q ?_⟩
    have r := ref_S C.good (by omega) (by omega) e0
    obtain ⟨y,e,_⟩ := ((law_S e0).mp (C.good m (by omega) (by omega))).2.2.2.1
    exact ⟨y,q ▸ e⟩
  · have r := ref_S C.good m1 (by omega) em
    have r' := ref_K C.good (by omega) (by omega) et
    have V := T m t z y i m1 i1 (by omega) em et (C.noV _ (by omega) (by omega)) M (by rw [hi,← dq]; exact gt)
    unfold Rl at V; rw [hi] at V
    exact hl_strict C'.good X.old (by omega) (by omega) mn hi (by rw [dq,nq]; omega)

theorem CoreL.goHL_FS (C : CoreL W g (n+1)) (T : HL W g (n+1)) (en3 : 3 ≤ en) (el : en < n+1) (k0 : g en = K st) (nf : ∀ x, g st ≠ F x)
    (o : ∀ i, en < i → i < n+1 → en ≤ pt g i) (kz : g (n+1) = F en ∧ z = en ∨ g (n+1) = S en z)
    (hk : (∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z)
    (H : Good (glue g st (n+1-st) (n+1) k') (n+(en-st)+1)) : HL W (glue g st (n+1-st) (n+1) k') (n+(en-st)) := by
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
  have num1 : num W g st < num W g (n+1) := by
    rcases kz with ⟨e,_⟩|e
    · rw [num_F e]; omega
    · rw [num_S e]; omega
  exact C.goHL T r.1 r.2 (by omega) lk (by omega) hk ov num1 H

theorem CoreL.goHL_K (C : CoreL W g (n+1)) (T : HL W g (n+1)) (e : g (n+1) = K b) (nf : ∀ x, g b ≠ F x)
    (hk : (∃ a, g b = N a ∧ k' = N b) ∨ ∃ s a, g b = S s a ∧ k' = S s b)
    (H : Good (glue g b (n+1-b) (n+1) k') (n+(n+1-b)+1)) : HL W (glue g b (n+1-b) (n+1) k') (n+(n+1-b)) := by
  have r := ref_K C.good (by omega) le_rfl e
  have hn := C.head_num (by omega) le_rfl e nf
  exact C.goHL T r.1 r.2 le_rfl (by rw [e]; rfl) r hk (fun i a b' => C.refs (n+1) b (by omega) le_rfl (by rw [e]; rfl) i a (by omega)) (by rw [num_K e]; omega) H

theorem CoreL.goHL_KF (C : CoreL W g (n+1)) (T : HL W g (n+1)) (e : g (n+1) = K n) (f : g n = F a)
    (E : ∀ i ≤ n, h i = g i) (h1 : h (n+1) = S a n) (h2 : h (n+2) = V) (H : Good h (n+2+1)) : HL W h (n+2) := by
  have G := C.good
  have n3 := (ref_K G (by omega) le_rfl e).1
  have ra := ref_F G (m:=n) (by omega) (by omega) f
  obtain ⟨y,ya,nf⟩ := ((law_F f).mp (G n (by omega) (by omega))).2.2.1
  have od := dep_old E
  have on : ∀ i, 1 ≤ i → i ≤ n → num W h i = num W g i := fun i a b => num_old (G.mono (by omega)) E a b
  have nm : num W h (n+1) ≤ W+1 := by
    obtain ⟨l,L⟩ := key_lev G a (by omega) (by omega) ⟨y,ya,nf⟩
    have := C.wt a 0 l ra.1 (by omega) L (fun j h => by omega)
    rw [num_S h1,(L.old (G.mono (by omega)) E (by omega) (by omega)).lvl H (by omega) (by omega)]; omega
  have d1 : dep h (n+1) = dep g n+1 := by rw [dep_succ (by rw [pt_S h1]; omega),pt_S h1,od n le_rfl]
  have d1' : dep g (n+1) = dep g n+1 := by rw [dep_succ (by rw [pt_K e]; omega),pt_K e]
  intro m t z y i m1 i1 mn em et nv M gt
  rcases (show m ≤ n ∨ m = n+1 by omega) with c|rfl
  swap
  · exact absurd h2 nv
  have r := ref_S H m1 (by omega) em
  have r' := ref_K H (by omega) (by omega) et
  rcases Nat.lt_or_ge n (m+i) with c2|c2
  swap
  · exact (HL.congr (T.pre (Nat.le_succ n)) (G.mono (by omega)) E : HL W h n) m t z y i m1 i1 c2 em et nv M gt
  rw [E m c] at em; rw [E t (by omega)] at et
  -- the comparison at row `n+1`
  obtain ⟨i0,h0⟩ : ∃ i0, m+i0 = n+1 := ⟨n+1-m,by omega⟩
  have M0 : Mat (dep g) (num W g) y m i0 := fun j a b => by
    have := M j a (by omega)
    rwa [od y (by omega),od m c,od (m+j) (by omega),od (y+j) (by omega),on (m+j) (by omega) (by omega),on (y+j) (by omega) (by omega)] at this
  have g0 : dep g m < dep g (m+i0) := by
    rw [h0,d1',← d1,← od m c]
    rcases (show i0 ≤ i by omega).eq_or_lt with rfl|c
    · rwa [h0] at gt
    · have := (M i0 (by omega) c).2.2; rwa [h0] at this
  have V := T m t z y i0 m1 (by omega) (by omega) em et (C.noV _ (by omega) (by omega)) M0 g0
  unfold Rl at V; rw [h0,num_K e] at V
  exact hl_strict (G.mono (by omega)) E (by omega) (by omega) c h0 (by omega) i (by omega) mn M gt

theorem NestL.goHL_V (T : NestL W g (n+1)) (TH : HL W g (n+1)) (e : g (n+1) = V) (f : g (n-1) = F t) (H : Good (glue g t (n+1-t) (n+1) (K n)) (n+(n-1-t)+1)) :
    HL W (glue g t (n+1-t) (n+1) (K n)) (n+(n-1-t)) := by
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
  have kt : ∀ i, t < i → i < m → (∃ x, g i = K x) ∨ ∃ x, g i = F x := fun i u v => run_top rn u (by omega)
  have tops : ∀ i, t ≤ i → i < m → num W g i = W+2 := fun i u v => by
    rcases u.eq_or_lt with rfl|u
    · exact num_K ty
    · exact num_top (kt i u v)
  have top' : ∀ i, t ≤ i → i < m → (∃ x, h (i+(m+1+1-t)) = K x) ∨ ∃ x, h (i+(m+1+1-t)) = F x := fun i u v => by
    rcases u.eq_or_lt with rfl|u
    · exact .inl ⟨m+1,by rw [show t+(m+1+1-t) = m+2 by omega,h1]⟩
    rcases kt i u v with ⟨x,q⟩|⟨x,q⟩
    · exact .inl ⟨_,by rw [X.new i u v,q]; rfl⟩
    · exact .inr ⟨_,by rw [X.new i u v,q]; rfl⟩
  have Mn : ∀ i, t ≤ i → i < m → num W h (i+(m+1+1-t)) = num W g i := fun i a b => by rw [tops i a b]; exact num_top (top' i a b)
  refine HL.cop C X (TH.pre (Nat.le_succ _)) Mn (fun q t' z a b q' => ?_) (fun q t' z y' i m1 mn em et i1 hi M gt => ?_)
  · exfalso
    rcases top' q a b with ⟨x,q⟩|⟨x,q⟩ <;> rw [q] at q' <;> cases q'
  have r := ref_S G m1 mn em
  have r' := ref_K G (by omega) (by omega) et
  rcases mn.eq_or_lt with rfl|c
  swap
  · -- the row `V` is larger than every row
    have V := TH q t' z y' i m1 i1 (by omega) em et (C.noV _ (by omega) (by omega)) M (by rw [hi,← d2]; exact gt)
    have le : num W g (y'+i) ≤ W+2 := by
      cases c' : g (y'+i) with
      | S s x => have := C.top (by omega) (by omega) c'; omega
      | V => exact absurd c' (C.noV _ (by omega) (by omega))
      | _ => unfold num; rw [c'] <;> dsimp only <;> omega
    unfold Rl at V; rw [hi,num_V e] at V
    exact hl_strict G X.old (by omega) (by omega) (by omega) hi (by rw [d2]; omega)
  -- the rows after the new head are those after the head `t`
  obtain rfl : t' = t := by rw [e2] at em; cases em; rfl
  clear em r
  obtain rfl : i = 1 := by omega
  obtain rfl : y' = y := by rw [ty] at et; cases et; rfl
  clear M gt
  intro j j1 jn M gt
  have t0 : 1 ≤ t' := by omega
  have ky : ∀ r, y' < r → r < t' → dep g r ≤ dep g y'+1 → g r = K y' := fun r u v => C.kids t0 (by omega) ty u v
  have Dy := C.deep t0 (by omega) (z:=y') (by rw [ty]; rfl)
  have dt : dep g t' = dep g y'+1 := by rw [dep_succ (by rw [pt_K ty]; omega),pt_K ty]
  have fy : g (y'+1) = K y' ∧ dep g (y'+1) = dep g y'+1 := by
    have a : g (y'+1) = K y' := by
      rcases (show y'+1 ≤ t' by omega).eq_or_lt with q|q
      · rw [q]; exact ty
      · refine C.keyK t' y' t0 (by omega) ty _ (by omega) q ?_
        have := C.refs t' y' t0 (by omega) (by rw [ty]; rfl) (y'+1) (by omega) q
        have := pt_lt (G (y'+1) (by omega) (by omega)) (by omega); omega
    exact ⟨a,by rw [dep_succ (by rw [pt_K a]; omega),pt_K a]⟩
  have shj : ∀ j, 1 ≤ j → m+1+j ≤ m+1+(m-t') → dep h (m+1+j)+dep g t' = dep g (t'+(j-1))+dep g (m+1+1) ∧ num W h (m+1+j) = num W g (t'+(j-1)) := fun j a b => by
    rw [show m+1+j = t'+(j-1)+(m+1+1-t') by omega,← d2]
    exact ⟨sh _ (by omega) (by omega),Mn _ (by omega) (by omega)⟩
  have S0 := shj j j1 jn
  have oy := od y' (by omega); have om := od (m+1) le_rfl
  have oj := od (y'+j) (by omega); have nj := on (y'+j) (by omega) (by omega)
  suffices dep g (t'+(j-1))+dep g (y'+1) < dep g (y'+j)+dep g t' ∨ dep g (t'+(j-1))+dep g (y'+1) = dep g (y'+j)+dep g t' ∧ num W g (t'+(j-1)) ≤ num W g (y'+j) by
    unfold Rl; omega
  rcases (show y'+1 ≤ t' by omega).eq_or_lt with q|q
  · right; rw [show y'+j = t'+(j-1) by omega,q]; exact ⟨rfl,le_rfl⟩
  rcases j1.eq_or_lt with rfl|j1
  · right; rw [show t'+(1-1) = t' by omega]; exact ⟨by omega,by rw [num_K ty,num_K fy.1]⟩
  have S := T.std.std (y'+1) t' (j-1) (by omega) q (by omega) (by omega) ⟨by rw [num_K fy.1,num_K ty],fun r u v => by have := Dy r (by omega) (by omega); omega,by omega,
    fun r u v w => by have := w t' v le_rfl; have := Dy r (by omega) (by omega); omega⟩ (fun j' u v => by
      have := M (j'+1) (by omega) (by omega)
      have S1 := shj (j'+1) (by omega) (by omega)
      rw [show j'+1-1 = j' by omega] at S1
      have := od (y'+(j'+1)) (by omega); have := on (y'+(j'+1)) (by omega) (by omega)
      rw [show y'+1+j' = y'+(j'+1) by omega]; exact ⟨by omega,by omega,D _ (by omega) (by omega)⟩) (D _ (by omega) (by omega))
  rwa [show y'+1+(j-1) = y'+j by omega] at S

namespace RepL
variable (R : RepL W g a L)
include R
theorem hl_all (T : HL W g (a-1+L+1)) (nv : g (a-1+L+1) ≠ V) (dl : dep g (a-1+L+1) = dep g a+1) (Do : ∀ i, a < i → i ≤ a-1+L → dep g a < dep g i) :
    ∀ c, 1 ≤ c → Good (repL g a L) (a-1+c*L+1) → HL W (repL g a L) (a-1+c*L) := by
  have three := R.three; have one := R.one
  have E : ∀ i ≤ a-1+L, repL g a L i = g i := fun i l => rep_old (by omega)
  have od := dep_old E
  have on : ∀ i, 1 ≤ i → i ≤ a-1+L → num W (repL g a L) i = num W g i := fun i a b => num_old R.core.good E a b
  intro c c1
  induction c, c1 using Nat.le_induction with
  | base => intro _; rw [Nat.one_mul]; exact (T.pre (Nat.le_succ _)).congr R.core.good E
  | succ c c1 ih =>
    intro G
    have cl : L ≤ c*L := Nat.le_mul_of_pos_left _ c1
    have sl : (c+1)*L = c*L+L := by ring
    have G1 : Good (repL g a L) (a-1+c*L+1) := G.mono (by omega)
    have C := R.core_all c c1 G1
    obtain ⟨X,lst⟩ := R.copX c1
    have per : ∀ k ≤ c, ∀ i, a ≤ i → i < a+L → dep (repL g a L) (i+k*L) = dep (repL g a L) i ∧ num W (repL g a L) (i+k*L) = num W (repL g a L) i :=
      fun k kc i i1 i2 => R.per i1 i2 k (G.mono (by have := Nat.mul_le_mul_right L (show k+1 ≤ c+1 by omega); omega))
    have Dl : ∀ r, a ≤ r → r ≤ a-1+(c+1)*L → dep (repL g a L) a ≤ dep (repL g a L) r := fun r u v => by
      obtain ⟨i,k,kc,i1,i2,rfl⟩ : ∃ i k, k ≤ c ∧ a ≤ i ∧ i < a+L ∧ r = i+k*L := by
        refine ⟨a+(r-a)%L,(r-a)/L,?_,by omega,by have := Nat.mod_lt (r-a) one; omega,by have := Nat.mod_add_div (r-a) L; rw [Nat.mul_comm] at this; omega⟩
        have : (r-a)/L < c+1 := (Nat.div_lt_iff_lt_mul one).mpr (by omega)
        omega
      rw [(per k kc i i1 i2).1]
      rcases i1.eq_or_lt with rfl|i1
      · exact le_rfl
      · rw [od a (by omega),od i (by omega)]; exact (Do i i1 (by omega)).le
    have la := per c le_rfl a le_rfl (by omega)
    rw [show a+c*L = a-1+c*L+1 by omega] at la
    have l1 := per 1 c1 a le_rfl (by omega)
    rw [show a+1*L = a-1+L+1 by omega,od a (by omega)] at l1
    have sim : Sim (repL g a L a) (repL g a L (a-1+c*L+1)) := .inr (.inr (by rw [lst,R.at_a]))
    have G2 : Good (repL g a L) (a-1+c*L+(a+L-a)+1) := by rw [show a-1+c*L+(a+L-a) = a-1+(c+1)*L by omega]; exact G
    have := HL.cop C X (ih G1) (X.num_sh C sim G2) (fun m t z a1 b e => by
      obtain ⟨t0,z0,e0,u,_⟩ := X.labels C sim a1 b e
      exact ⟨t0,z0,e0,u,fun _ => by rw [lst,R.at_a]⟩) (fun m t z y i m1 mn em et i1 hi M gt j ij jn M' gt' => by
        have ma : m < a := by
          by_contra c0
          have := Dl m (by omega) (by omega); omega
        have r := ref_S C.good m1 (by omega) em
        have r' := ref_K C.good (by omega) (by omega) et
        rw [E m (by omega)] at em; rw [E t (by omega)] at et
        obtain ⟨i0,h0⟩ : ∃ i0, m+i0 = a-1+L+1 := ⟨a-1+L+1-m,by omega⟩
        have oy := od y (by omega); have om := od m (by omega); have oi := od (y+i0) (by omega)
        have V := T m t z y i0 m1 (by omega) (by omega) em et (by
            rcases (show m+1 ≤ a-1+L+1 by omega).eq_or_lt with q|q
            · rw [q]; exact nv
            · exact R.core.noV _ (by omega) (by omega)) (fun j' u v => by
          have := M j' u (by omega)
          rwa [oy,om,od (m+j') (by omega),od (y+j') (by omega),on (m+j') (by omega) (by omega),on (y+j') (by omega) (by omega)] at this) (by
          rw [la.1,od a (by omega)] at gt; rw [h0]; omega)
        unfold Rl at V ⊢; rw [h0] at V
        rcases (show i0 ≤ j by omega).eq_or_lt with rfl|c
        · rw [h0]; left; omega
        · exfalso
          have := M' i0 (by omega) c
          rw [h0] at this; omega)
    rwa [show a-1+c*L+(a+L-a) = a-1+(c+1)*L by omega] at this
end RepL

/-- **A raw step keeps the laws.** The cases are those of `NestL.step`. -/
theorem LiftL.step (T' : LiftL W g n) (e : rawStep (tape g n) j = some Q) :
    ∃ h m, Q = tape h m ∧ LiftL W h m ∧ Lx (dep h) (num W h) m (dep g) (num W g) n := by
  obtain ⟨T,TH⟩ := T'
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
  have dropped : ∀ {Q}, some (tape g (n+1)).dropLast = some Q → ∃ h m, Q = tape h m ∧ LiftL W h m ∧ Lx (dep h) (num W h) m (dep g) (num W g) (n+1) := fun q => by
    obtain rfl := Option.some.inj q
    exact ⟨g,n,tape_dropLast,⟨⟨n2,.inl T.tame.drop,T.std.pre (by omega),fun m t z a b => T.wl m t z a (by omega)⟩,TH.pre (by omega)⟩,n+1,by omega,le_rfl,fun i _ _ => ⟨rfl,rfl⟩,.inl (by omega)⟩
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
  have fin : ∀ {h m}, Goes g n h m → Raw.case (tape g (n+1)) = .M → LiftL W h m → Lx (dep h) (num W h) m (dep g) (num W g) (n+1) →
      ∃ h m, Q = tape h m ∧ LiftL W h m ∧ Lx (dep h) (num W h) m (dep g) (num W g) (n+1) := fun {h m} go c t z => by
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
    have SH := R.hl_all (by rw [ln']; exact TH) (by rw [ln']; exact C.noV _ (by omega) le_rfl) (by
      rw [ln',dep_succ (by rw [pt_N f]; omega),pt_N f]) (fun i u v => C.deep (by omega) le_rfl (z:=a) (by rw [f]; rfl) i u (by omega)) _
      (by rw [Nat.one_mul]; exact Nat.one_le_two_pow) H
    refine ⟨repL g a (n+1-a),a-1+1*2^(j+1)*(n+1-a),(Option.some.inj e').symm,⟨⟨by have := Nat.le_mul_of_pos_left (n+1-a) (show 0 < 1*2^(j+1) by positivity); omega,.inl (R.core_all (1*2^(j+1)) (by rw [Nat.one_mul]; exact Nat.one_le_two_pow) H),S.1,S.2⟩,SH⟩,?_⟩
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
      have SH := C.goHL_FS TH z3 zn e1 nf o (.inl ⟨f,rfl⟩) hk (go _ hk).2.2
      exact fin (go _ hk) cM ⟨⟨by omega,.inl (C.goF f e1 hk (go _ hk).2.2),S.1,S.2.1⟩,SH⟩ S.2.2
    · exact absurd q (nf a)
    · have hk : (∃ a, g st = N a ∧ S s z = N z) ∨ ∃ s' a, g st = S s' a ∧ S s z = S s' z := .inr ⟨s,a,q,rfl⟩
      have S := C.goSL_FS T.std T.wl z3 zn e1 nf o (.inl ⟨f,rfl⟩) hk (go _ hk).2.2
      have SH := C.goHL_FS TH z3 zn e1 nf o (.inl ⟨f,rfl⟩) hk (go _ hk).2.2
      exact fin (go _ hk) cM ⟨⟨by omega,.inl (C.goF f e1 hk (go _ hk).2.2),S.1,S.2.1⟩,SH⟩ S.2.2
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
      have SH := C.goHL_FS TH t3 (by omega) e1 nf o (.inr f) hk (go _ hk).2.2
      exact fin (go _ hk) cM ⟨⟨by omega,.inl (C.goS f e1 hk (go _ hk).2.2),S.1,S.2.1⟩,SH⟩ S.2.2
    · exact absurd q (nf a)
    · have hk : (∃ a, g st = N a ∧ S s z = N z) ∨ ∃ s' a, g st = S s' a ∧ S s z = S s' z := .inr ⟨s,a,q,rfl⟩
      have S := C.goSL_FS T.std T.wl t3 (by omega) e1 nf o (.inr f) hk (go _ hk).2.2
      have SH := C.goHL_FS TH t3 (by omega) e1 nf o (.inr f) hk (go _ hk).2.2
      exact fin (go _ hk) cM ⟨⟨by omega,.inl (C.goS f e1 hk (go _ hk).2.2),S.1,S.2.1⟩,SH⟩ S.2.2
  | K b =>
    have C := core (by rw [f]; exact fun h => by cases h)
    obtain ⟨b3,bn,nf,o,ad,_⟩ := (law_K f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    rcases nfs_cases nf with ⟨a,q⟩|⟨a,q⟩|⟨s,a,q⟩
    · have hk : (∃ a, g b = N a ∧ N b = N b) ∨ ∃ s a, g b = S s a ∧ N b = S s b := .inl ⟨a,q,rfl⟩
      have go := step_K_at n2 G f (by simp [q]) hk
      have S := C.goSL_K T.std T.wl f (by simp [q]) hk go.2.2
      have SH := C.goHL_K TH f (by simp [q]) hk go.2.2
      exact fin go cM ⟨⟨by omega,.inl (C.goK f hk go.2.2),S.1,S.2.1⟩,SH⟩ S.2.2
    · obtain rfl : b = n := by have := ad a q; omega
      have go := step_KF_at n2 G f q
      have S := C.goSL_KF T.std T.wl f q (fun i l => if_pos (by omega)) (by simp) (by simp) go.2.2
      have SH := C.goHL_KF TH f q (fun i l => if_pos (by omega)) (by simp) (by simp) go.2.2
      exact fin go cM ⟨⟨by omega,C.goKF f q go.2.2,S.1,S.2.1⟩,SH⟩ S.2.2
    · have hk : (∃ a, g b = N a ∧ S s b = N b) ∨ ∃ s' a, g b = S s' a ∧ S s b = S s' b := .inr ⟨s,a,q,rfl⟩
      have go := step_K_at n2 G f (by simp [q]) hk
      have S := C.goSL_K T.std T.wl f (by simp [q]) hk go.2.2
      have SH := C.goHL_K TH f (by simp [q]) hk go.2.2
      exact fin go cM ⟨⟨by omega,.inl (C.goK f hk go.2.2),S.1,S.2.1⟩,SH⟩ S.2.2
  | V =>
    obtain ⟨n5,t,es,ef⟩ := (law_V f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have ef : g (n-1) = F t := by rw [← ef]; congr 1
    have go := step_V_at n2 G f ef
    have S := T.goSL_V f ef go.2.2
    have SH := T.goHL_V TH f ef go.2.2
    exact fin go cM ⟨⟨by omega,.inl (T.tame.goV f ef go.2.2),S.1,S.2.1⟩,SH⟩ S.2.2

/-- **All tapes that are reached keep the laws,** and they are smaller in the lexicographic order of the rows. -/
theorem LiftL.reach (T : LiftL W g n) (w : Reaches (tape g n) Q) : ∃ h m, Q = tape h m ∧ LiftL W h m ∧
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

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.LiftL.reach
