import LogicUnity.CrossRepo.RoadCrossRootOpsGrowCone

/-!
# CROSS-ROOT: tapes with many heads to choose from

* `pairs_in`: `B B R N3 K4` followed by any number of pairs `F5 K` is in a chain cone.
* `HeadLvl g t n b`: row `t` is a head, and the rows `t+1, …, n` are `b` pairs `F t`, `K`. `HeadLvl.up`: from a level with `b+2` pairs one gets, a few rows later, a head that has row `t` as the next lower one, with `b` pairs.
* **`setup`**: for every `m ≥ 1` a tape with at most `8m²+8` rows in a chain cone has `m` labelled heads, and `S (T m) z` can follow, where `z` is the last row.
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
open Shape (Kd Good Law glue openH Goes)
open Shape.Kd
variable {i j m n p r t y z st a b c d : ℕ} {g h : ℕ → Kd} {k : Kd} {T : ℕ → ℕ}

/-! ## The first level -/

/-- `B B R N3 K4 F5 K6 F5 K8 …`. -/
def pairK (i : ℕ) : Kd := if i ≤ 5 then Shape.rootKd i else if i % 2 = 0 then F 5 else K (i-1)

theorem pairK_F (l : 6 ≤ i) (e : i % 2 = 0) : pairK i = F 5 := by unfold pairK; rw [if_neg (by omega),if_pos e]
theorem pairK_K (l : 6 ≤ i) (e : i % 2 = 1) : pairK i = K (i-1) := by unfold pairK; rw [if_neg (by omega),if_neg (by omega)]

theorem pairK_wide (n : ℕ) : Shape.Wide pairK 6 n := by
  have e6 : pairK 6 = F 5 := pairK_F le_rfl rfl
  refine ⟨by simp [e6],by simp [e6],by simp [e6],fun i a _ => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one i with e|e
  · exact .inr (.inr ((pairK_F (by omega) e).trans e6.symm))
  · left; rw [Shape.pt_K (pairK_K (by omega) e)]; omega

theorem pairK_round (G : Shape.Good pairK (5+2*c+1)) (p : 1 ≤ c) :
    Estep 6 (Shape.tape pairK (5+2*c)) = some (Shape.tape pairK (5+4*c)) ∧ Shape.Good pairK (5+4*c+1) := by
  obtain ⟨e,H⟩ := Shape.open_at G (pairK_wide _) (by omega) (by omega)
  have ln : 5+2*c+(5+2*c+1-6) = 5+4*c := by omega
  rw [ln] at e H
  have E : ∀ i, openH pairK 6 (5+2*c) i = pairK i := fun i => by
    unfold openH
    split
    · rfl
    rcases Nat.mod_two_eq_zero_or_one i with f|f
    · rw [pairK_F (by omega) f,pairK_F (by omega) (by omega),Shape.Kd.up,Shape.up_lt (by omega)]
    · rw [pairK_K (by omega) f,pairK_K (by omega) (by omega),Shape.Kd.up,Shape.up_ge (by omega)]; congr 1; omega
  rw [show openH pairK 6 (5+2*c) = pairK from funext E] at e H
  exact ⟨e,H⟩

theorem pairK_rounds : ∀ (j : ℕ) {c}, Shape.Good pairK (5+2*c+1) → 1 ≤ c →
    Eiter 6 j (Shape.tape pairK (5+2*c)) = some (Shape.tape pairK (5+2*(c*2^j))) ∧ Shape.Good pairK (5+2*(c*2^j)+1)
  | 0,c,G,_ => by simpa [Eiter] using G
  | j+1,c,G,p => by
    obtain ⟨e,H⟩ := pairK_round G p
    have q := pairK_rounds j (c:=2*c) (by rwa [show 5+2*(2*c) = 5+4*c by omega]) (by omega)
    rw [show 2*c*2^j = c*2^(j+1) by ring,show 5+2*(2*c) = 5+4*c by omega] at q
    refine ⟨?_,q.2⟩
    rw [Eiter,e]; exact q.1

theorem pairs_in (n : ℕ) (two : 2 ≤ n) : InC pairK n := by
  have w : Reaches (family epsStep 0) (Shape.tape Shape.rootKd 8) := by
    refine reach_pre (rootAt epsilon_jump 0).1 ?_ (by simp)
    have e : family epsStep 0 = Shape.tape Shape.rootKd (Shape.tape Shape.rootKd 8 ++ (family epsStep 0).drop 8).length := by decide
    rw [show family epsStep 0 = Shape.tape Shape.rootKd 8 ++ (family epsStep 0).drop 8 by decide]
    exact List.prefix_append _ _
  have G8 : Shape.Good Shape.rootKd (7+1+1) := fun _ a _ => Shape.root_law a
  have E : ∀ i ≤ 7, pairK i = Shape.rootKd i := by decide
  have G : Shape.Good pairK (5+2*1+1) := Shape.Good.congr (G8.mono (by omega)) fun i l => E i (by omega)
  obtain ⟨e,H⟩ := pairK_rounds (n+1) G le_rfl
  have cs : Raw.case (Shape.tape Shape.rootKd 8) = .limit := by decide
  have s : rawStep (Shape.tape Shape.rootKd (7+1)) n = some (Shape.tape pairK (5+2*(1*2^(n+1)))) := by
    unfold rawStep; rw [cs]; dsimp only
    rw [Shape.tape_succ,Shape.row_N (g:=Shape.rootKd) (n:=7+1) (a:=6) rfl,E_concat]
    rw [← Shape.tape_old (G8.mono (by omega)) E]; exact e
  refine InC.pre ⟨H,0,w.trans (.call ⟨n,s⟩)⟩ two ?_
  have : n+1 < 2^(n+1) := Nat.lt_two_pow_self
  omega

/-! ## One level more -/

/-- Row `t` is a head, and `b` pairs `F t`, `K` follow, up to row `n`. -/
structure HeadLvl (g : ℕ → Kd) (t n b : ℕ) : Prop where
  cone : InC g n
  len : n = t+2*b
  three : 3 ≤ t
  isK : ∃ y, g t = K y
  isF : ∀ c < b, g (t+1+2*c) = F t
  nxK : ∀ c < b, g (t+2+2*c) = K (t+1+2*c)

/-- Before the last row, `S t z` can follow, where `z` is the last row `F t`. -/
theorem HeadLvl.stop (H : HeadLvl g t n (b+1)) : Nx g (n-1) (S t (n-1)) := by
  have l := H.len; have t3 := H.three
  have e : g (n-1+1) = K (n-1) := by have := H.nxK b (by omega); rwa [show t+2+2*b = n-1+1 by omega,show t+1+2*b = n-1 by omega] at this
  have f : g (n-1) = F t := by have := H.isF b (by omega); rwa [show t+1+2*b = n-1 by omega] at this
  have C := InC.goKF (n:=n-1) (by rw [show n-1+1 = n by omega]; exact H.cone) (by omega) e f
  exact Nx.of C (by omega) (by omega) (fun i l => if_pos (by omega)) (by rw [if_neg (by omega),if_pos rfl])

/-- **One level more.** The new head `t'` is `K (n+1)`, row `n+1` is `S t _`, row `n+2` is `K (n+1)`. -/
theorem HeadLvl.up (H : HeadLvl g t n (b+2)) : ∃ h t' n', HeadLvl h t' n' b ∧ n' ≤ n+4*b+4 ∧ (∀ i < n, h i = g i) ∧
    ∃ y a, h t' = K y ∧ h y = S t a ∧ h (y+1) = K y ∧ y+1 < t' ∧ t < y := by
  have l := H.len; have t3 := H.three
  obtain ⟨n,rfl⟩ : ∃ q, n = q+1 := ⟨n-1,by omega⟩
  have e : g (n+1) = K n := by have := H.nxK (b+1) (by omega); rwa [show t+2+2*(b+1) = n+1 by omega,show t+1+2*(b+1) = n by omega] at this
  have f : g n = F t := by have := H.isF (b+1) (by omega); rwa [show t+1+2*(b+1) = n by omega] at this
  have C1 := InC.goKF H.cone (by omega) e f
  set g1 : ℕ → Kd := fun i => if i < n+1 then g i else if i = n+1 then S t n else V with hg1
  have o1 : ∀ i < n+1, g1 i = g i := fun i l => if_pos l
  have s1 : g1 (n+1) = S t n := by rw [hg1]; dsimp only; rw [if_neg (by omega),if_pos rfl]
  have v1 : g1 (n+1+1) = V := by rw [hg1]; dsimp only; rw [if_neg (by omega),if_neg (by omega)]
  have C2 := InC.goV (n:=n+1) C1 (by omega) v1 (t:=t) (by rw [show n+1-1 = n by omega,o1 n (by omega)]; exact f)
  set g2 : ℕ → Kd := glue g1 t (n+1+1-t) (n+1+1) (K (n+1)) with hg2
  have o2 : ∀ i ≤ n+1, g2 i = g1 i := fun i l => Shape.glue_old (by omega)
  have k2 : g2 (n+2) = K (n+1) := Shape.glue_at
  have nw : ∀ i, t < i → g2 (i+(n+2-t)) = (g1 i).up t (n+2-t) := fun i l => Shape.glue_new (by omega) l
  -- the pairs after the row `n+2`
  have F2 : ∀ c ≤ b, g2 (n+3+2*c) = F (n+2) := fun c l => by
    have := nw (t+1+2*c) (by omega)
    rw [o1 _ (by omega),H.isF c (by omega),Shape.Kd.up,Shape.up_ge le_rfl] at this
    rw [show n+3+2*c = t+1+2*c+(n+2-t) by omega,this]; congr 1; omega
  have K2 : ∀ c ≤ b, g2 (n+4+2*c) = K (n+3+2*c) := fun c l => by
    have := nw (t+2+2*c) (by omega)
    rw [o1 _ (by omega),H.nxK c (by omega),Shape.Kd.up,Shape.up_ge (by omega)] at this
    rw [show n+4+2*c = t+2+2*c+(n+2-t) by omega,this]; congr 1; omega
  have X : Nx g2 (n+2+2*b) (F (n+2)) := Nx.of C2 (by omega) (by omega) (fun _ _ => rfl) (by rw [← F2 b le_rfl]; congr 1; omega)
  have Y := X.downF (by omega)
  have C3 := InC.goN Y (by omega) ext_new
  set g3 : ℕ → Kd := openH (ext g2 (n+2+2*b) (N (n+2))) (n+2) (n+2+2*b) with hg3
  have o3 : ∀ i ≤ n+2+2*b, g3 i = g2 i := fun i l => by rw [hg3,openH,if_pos (by omega),ext_old l]
  have n3 : ∀ i, n+2 ≤ i → i ≤ n+2+2*b → g3 (i+(2*b+1)) = (g2 i).up (n+2) (2*b+1) := fun i l u => by
    rw [hg3,openH,if_neg (by omega),show n+2+2*b+1-(n+2) = 2*b+1 by omega,Nat.add_sub_cancel,ext_old u]
  have kt : g3 (n+3+2*b) = K (n+1) := by
    have := n3 (n+2) le_rfl (by omega)
    rw [k2,Shape.Kd.up,Shape.up_lt (by omega)] at this
    rw [show n+3+2*b = n+2+(2*b+1) by omega,this]
  refine ⟨g3,n+3+2*b,n+3+4*b,⟨?_,by omega,by omega,⟨_,kt⟩,fun c l => ?_,fun c l => ?_⟩,by omega,fun i l => ?_,n+1,n,kt,?_,?_,by omega,by omega⟩
  · rw [show n+3+4*b = n+2+2*b+(n+2+2*b+1-(n+2)) by omega]; exact C3
  · have := n3 (n+3+2*c) (by omega) (by omega)
    rw [F2 c (by omega),Shape.Kd.up,Shape.up_ge le_rfl] at this
    rw [show n+3+2*b+1+2*c = n+3+2*c+(2*b+1) by omega,this]; congr 1; omega
  · have := n3 (n+4+2*c) (by omega) (by omega)
    rw [K2 c (by omega),Shape.Kd.up,Shape.up_ge (by omega)] at this
    rw [show n+3+2*b+2+2*c = n+4+2*c+(2*b+1) by omega,this]; congr 1; omega
  · rw [o3 i (by omega),o2 i (by omega),o1 i (by omega)]
  · rw [o3 _ (by omega),o2 _ (by omega),s1]
  · rw [o3 _ (by omega)]; exact k2

/-! ## All levels -/

theorem levels (b : ℕ) : ∀ m, ∃ g T n, HeadLvl g (T (m+1)) n (2*b+1) ∧ HeadLab g T (m+1) (n-1) ∧ n ≤ 7+4*(b+m)+m*(8*(b+m)+8) := by
  intro m
  induction m generalizing b with
  | zero =>
    have F1 : ∀ c, pairK (5+1+2*c) = F 5 := fun c => pairK_F (by omega) (by omega)
    refine ⟨pairK,fun _ => 5,5+2*(2*b+1),⟨pairs_in _ (by omega),rfl,show 3 ≤ 5 by omega,⟨4,rfl⟩,fun c _ => F1 c,fun c _ => ?_⟩,
      ⟨fun _ _ _ => by omega,⟨4,3,rfl,rfl,by omega⟩,fun i a b => by omega⟩,by omega⟩
    show pairK (5+2+2*c) = K (5+1+2*c)
    rw [pairK_K (by omega) (by omega)]; congr 1; omega
  | succ m ih =>
    obtain ⟨g,T,n,H,L,le⟩ := ih (b+1)
    obtain ⟨h,t',n',H',le',old,y,a0,e1,e2,e3,l1,l2⟩ := HeadLvl.up (b:=2*b+1) (by rw [show 2*b+1+2 = 2*(b+1)+1 by omega]; exact H)
    have ln := H.len; have ln' := H'.len; have t3 := H.three
    have n1 : t' ≤ n'-1 := by omega
    have nn : n ≤ n' := by
      by_contra q
      have := L.le (m+1) (by omega) le_rfl
      have c1 : g t' = K y := by rw [← old _ (by omega)]; exact e1
      have c2 : g y = S (T (m+1)) a0 := by rw [← old _ (by omega)]; exact e2
      rcases Nat.lt_or_ge y (T (m+1)) with q|q
      · omega
      obtain ⟨c,hc⟩ : ∃ c, y = T (m+1)+1+2*c ∨ y = T (m+1)+2+2*c := ⟨(y-T (m+1)-1)/2,by omega⟩
      rcases hc with hc|hc
      · rw [hc,H.isF c (by omega)] at c2; cases c2
      · rw [hc,H.nxK c (by omega)] at c2; cases c2
    let T' : ℕ → ℕ := fun i => if i ≤ m+1 then T i else t'
    have T1 : ∀ i ≤ m+1, T' i = T i := fun i l => if_pos l
    have T2 : T' (m+1+1) = t' := if_neg (by omega)
    refine ⟨h,T',n',T2 ▸ H',⟨fun i a b => ?_,?_,fun i a b => ?_⟩,?_⟩
    · rcases Nat.lt_or_ge (m+1) i with q|q
      · obtain rfl : i = m+1+1 := by omega
        rw [T2]; exact n1
      · rw [T1 i q]; have := L.le i a q; omega
    · obtain ⟨y,x,p,q,r⟩ := L.one
      have := L.le 1 le_rfl (by omega)
      exact ⟨y,x,by rw [T1 1 (by omega),old _ (by omega)]; exact p,by rw [old _ (by omega)]; exact q,by omega⟩
    · rcases Nat.lt_or_ge i (m+1) with q|q
      · obtain ⟨y,x,p1,p2,p3,p4,p5⟩ := L.succ i a q
        have := L.le (i+1) (by omega) (by omega)
        rw [T1 (i+1) (by omega),T1 i (by omega)]
        exact ⟨y,x,by rw [old _ (by omega)]; exact p1,by rw [old _ (by omega)]; exact p2,by rw [old _ (by omega)]; exact p3,p4,p5⟩
      · obtain rfl : i = m+1 := by omega
        rw [T2,T1 _ le_rfl]
        exact ⟨y,a0,e1,e2,e3,l1,l2⟩
    · have e : (m+1)*(8*(b+(m+1))+8) = m*(8*(b+1+m)+8)+(8*(b+1+m)+8) := by ring
      omega

/-- **Tapes with `m` labelled heads**, where `S (T m) z` can follow the last row `z`. -/
theorem setup (m : ℕ) (one : 1 ≤ m) : ∃ g T n, 2 ≤ n ∧ n ≤ 8*m^2+8 ∧ HeadLab g T m n ∧ Nx g n (S (T m) n) := by
  obtain ⟨m,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
  obtain ⟨g,T,n,H,L,le⟩ := levels 0 m
  have := H.len; have := H.three
  refine ⟨g,T,n-1,by omega,?_,L,HeadLvl.stop (b:=0) H⟩
  have : 8*(m+1)^2+8 = 7+4*(0+m)+m*(8*(0+m)+8)+(4*m+9) := by ring
  omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.setup
