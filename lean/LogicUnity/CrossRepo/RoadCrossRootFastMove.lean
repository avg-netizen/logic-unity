import LogicUnity.CrossRepo.RoadCrossRootFastTape
import LogicUnity.CrossRepo.RawCallOrder

/-!
# CROSS-ROOT: the raw step on lawful tapes

`step_lawful`: the raw step takes a lawful tape to a lawful tape.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder
open Kd

variable {g h : ℕ → Kd} {n m a b d q r s t y z st en x l j : ℕ}

theorem ap_low {t : Row} (h1 : r < t.headD 0) (h2 : r ≤ fromEnd t (l+1)) :
    apEntry t l r = some r := by
  unfold apEntry; rw [if_neg (by omega),if_pos h1]

theorem ap_high {t : Row} (h1 : t.headD 0 ≤ st) (e : fromEnd t (l+2) = st)
    (e2 : fromEnd t 2 = st+d) (h2 : st ≤ r) (h3 : r ≤ fromEnd t (l+1)) :
    apEntry t l r = some (r+d) := by
  unfold apEntry; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),e,e2]
  congr 1; omega

theorem ap_mid {t : Row} (h1 : t.headD 0 ≤ r) (h2 : r < fromEnd t (l+2))
    (h3 : r ≤ fromEnd t (l+1)) (h4 : r ∈ t) : apEntry t l r = some (t.getD (t.idxOf r+l) 0) := by
  unfold apEntry; rw [if_neg (by omega),if_neg (by omega),if_pos h2,if_pos h4]

/-- The end of the block is a row `K st`: what all copies except the one by a `K` have in common. -/
theorem key_block (G : Good g n) (p3 : 3 ≤ st) (u : st < en) (v : en < n) (e : g en = K st)
    (nf : ∀ x, g st ≠ F x) (o : Over g en n) :
    Over g st n ∧ (st+1 < en → g (st+1) ≠ V) := by
  obtain ⟨_,_,_,o',_,w⟩ := (law_K e).mp (G en (by omega) v)
  refine ⟨fun i a b => ?_,w⟩
  rcases Nat.lt_trichotomy i en with c|rfl|c
  · exact o' i a c
  · rw [pt_K e]
  · have := o i c b; omega

theorem nfs_cases {k : Kd} (h : Nfs k) : (∃ a, k = N a) ∨ (∃ z, k = F z) ∨ ∃ t z, k = S t z := by
  cases k <;> simp_all [Nfs]

theorem nfs_ge (G : Good g n) (h : Nfs (g b)) (p : 1 ≤ b) (l : b < n) : 3 ≤ pt g b := by
  have L := G b p l
  rcases nfs_cases h with ⟨a,e⟩|⟨z,e⟩|⟨t,z,e⟩
  · rw [pt_N e]; exact ((law_N e).mp L).1
  · rw [pt_F e]; exact ((law_F e).mp L).1
  · rw [pt_S e]; have := (law_S e).mp L; omega

/-- First rows `N x` and `S t0 x`, sent to `N z` and `S t0 z`. -/
theorem first_NS {k : Kd} {f : ℕ → Option ℕ} (G : Good g n) (p3 : 3 ≤ st) (l : st < n)
    (sh : st+d = n) (hk : (∃ a, g st = N a ∧ k = N z) ∨ ∃ t a, g st = S t a ∧ k = S t z)
    (zn : z < n) (fr : Free g z n) (z3 : 3 ≤ z)
    (tp : ∀ t, Top g st t → Top g z t) (ov : ∀ t, t < st → Over g t st → t ≤ pt g st → Over g t n)
    (low : ∀ e < pt g st, f e = some e) (one : f (pt g st) = some z)
    (h1 : f st = some n) (h2 : f (st+1) = some (n+1)) :
    Heads g (glue g st d n k) st en n ∧
    optMap f (row g st).1 = some (row (glue g st d n k) n).1 ∧
      (row (glue g st d n k) n).2 = (row g st).2 := by
  have L := G st (by omega) l
  have E : ∀ i < n, glue g st d n k i = g i := fun i c => glue_old c
  have A : glue g st d n k n = k := glue_at
  have fr' := fr.congr G E le_rfl zn z3
  have tp' : ∀ t, t < st → Top g st t → Top (glue g st d n k) n t := fun t _ T => by
    refine .step (r := z) ?_ ((tp t T).congr G E zn z3)
    rw [A]; rcases hk with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> rfl
  rcases hk with ⟨a,e,rfl⟩|⟨t,a,e,rfl⟩
  · have := (law_N e).mp L
    rw [pt_N e] at low one
    refine ⟨⟨(law_N A).mpr ⟨z3,zn,fr'⟩,fun _ => by rw [A]; trivial,
      (fun ⟨y,k,_⟩ => by rw [e] at k; cases k),tp',by simp [A],by simp [A],by simp [A]⟩,?_⟩
    rw [row_N e,row_N A]
    exact ⟨optMap_cons (low 0 (by omega)) (optMap_cons (low 1 (by omega)) (optMap_cons
      (low 2 (by omega)) (optMap_cons one (optMap_two h1 h2)))),rfl⟩
  · obtain ⟨x1,x2,x3,x4,x5,x6,x7⟩ := (law_S e).mp L
    have T : Top g st t := .step (by rw [e]; rfl) x6
    have Tz := tp t T
    have tz := Tz.lt G zn z3
    have o := ov t (by omega) x5 (by rw [pt_S e]; omega)
    rw [pt_S e] at low one
    have Lt := G t (by omega) (by omega)
    have p1 := pt_lt Lt (by omega)
    have p2 : 3 ≤ pt g t := by
      obtain ⟨y,k,_⟩ := x4; rw [pt_K k]; exact ((law_K k).mp Lt).1
    have p3 := pt_lt (G (pt g t) (by omega) (by omega)) (by omega)
    refine ⟨⟨(law_S A).mpr ⟨x1,tz,zn,x4.congr G E (by omega) (by omega),o.congr E le_rfl,
      Tz.congr G E zn z3,fr'⟩,fun _ => by rw [A]; trivial,
      (fun ⟨y,k,_⟩ => by rw [e] at k; cases k),tp',by simp [A],by simp [A],by simp [A]⟩,?_⟩
    rw [row_S e,row_S A,pt_congr (E t (by omega)),pt_congr (E (pt g t) (by omega))]
    exact ⟨optMap_cons (low _ (by omega)) (optMap_cons (low _ (by omega)) (optMap_cons
      (low _ x2) (optMap_cons one (optMap_two h1 h2)))),rfl⟩

/-- The transient step at a row `F z` or `S t z`: the block ends at a row `K st`, and row `st`
gets the reference `z` for its own. -/
theorem step_FS {t : Row} (n2 : 2 ≤ n) (G : Good g (n+1)) (Kn : Key g en) (o : Over g en (n+1))
    (v : en < n+1) (p : 3 ≤ en) (zn : z < n+1) (z3 : 3 ≤ z) (fr : Free g z (n+1))
    (tp : ∀ u, Top g en u → Top g z u)
    (e : row g (n+1) = (t,l)) (len : l+2 ≤ t.length) (hh : t.headD 0 = pt g (pt g en))
    (e1 : fromEnd t (l+2) = pt g en) (e2 : fromEnd t (l+1) = en) (e3 : fromEnd t 2 = n+1)
    (at1 : pt g (pt g en) ∈ t) (at2 : t.getD (t.idxOf (pt g (pt g en))+l) 0 = z) :
    ∃ Q, copied (tape g (n+1)) = some Q ∧ TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by
  obtain ⟨st,k,nf⟩ := Kn
  obtain ⟨s3,se,sn,_⟩ := (law_K k).mp (G en (by omega) v)
  rw [pt_K k] at hh e1 at1 at2
  have x3 := nfs_ge G sn (by omega) (by omega)
  have xs := pt_lt (G st (by omega) (by omega)) (by omega)
  obtain ⟨o',nv⟩ := key_block G s3 se v k nf o
  have sh : st+(n+1-st) = n+1 := by omega
  have low : ∀ e < pt g st, apEntry t l e = some e := fun e c =>
    ap_low (by omega) (by omega)
  have one : apEntry t l (pt g st) = some z := by
    rw [ap_mid (by omega) (by omega) (by omega) at1,at2]
  have high : ∀ e, st ≤ e → e ≤ en → apEntry t l e = some (e+(n+1-st)) := fun e a b =>
    ap_high (by omega) e1 (by omega) a (by omega)
  have ns : (∃ a, g st = N a) ∨ ∃ t a, g st = S t a := by
    rcases nfs_cases sn with h|⟨z,h⟩|h
    · exact .inl h
    · exact (nf z h).elim
    · exact .inr h
  obtain ⟨k',hk⟩ : ∃ k, (∃ a, g st = N a ∧ k = N z) ∨ ∃ t a, g st = S t a ∧ k = S t z := by
    rcases ns with ⟨a,h⟩|⟨t,a,h⟩
    · exact ⟨_,.inl ⟨a,h,rfl⟩⟩
    · exact ⟨_,.inr ⟨t,a,h,rfl⟩⟩
  have nk : ∀ y, g st ≠ K y := by rcases ns with ⟨a,h⟩|⟨t,a,h⟩ <;> simp [h]
  have H := first_NS (en := en) (k := k') G s3 (by omega) sh hk zn fr z3
    (fun u T => tp u (.step (by rw [k]; rfl) T)) (fun u a b c i i1 i2 => by
      rcases Nat.lt_trichotomy i st with y|rfl|y
      · exact b i i1 y
      · exact c
      · have := o' i y i2; omega) low one
    (by rw [high st le_rfl se.le]; congr 1) (by rw [high (st+1) (by omega) se]; congr 1; omega)
  have lk : pt (glue g st (n+1-st) (n+1) k') (n+1) = z := by
    refine pt_link ?_
    rw [glue_at]; rcases hk with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> rfl
  refine copy_step n2 G e len e1 e2 se
    ⟨s3,by omega,v.le,sh,fun i c => glue_old c,fun i a _ => glue_new sh a,o',fun _ => nf,nv,
      H.1.law,fun _ => H.1⟩
    ⟨x3,low,high,by rw [one,lk],fun y e => (nk y e).elim,fun u _ T => ?_⟩ H.2
  cases T with
  | here f => exact (nf _ f).elim
  | step f T =>
    rw [pt_link f]
    exact T.lt G (by have := pt_link f; omega) (by have := pt_link f; omega)

theorem step_F (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = F z) :
    ∃ Q, copied (tape g (n+1)) = some Q ∧ TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by
  obtain ⟨z3,zn,kz,o⟩ := (law_F e).mp (G (n+1) (by omega) (by omega))
  have G' : Good g (n+1) := G.mono (by omega)
  have p1 := pt_lt (G' z (by omega) zn) (by omega)
  obtain ⟨y,k,nf⟩ := id kz
  have k3 := (law_K k).mp (G' z (by omega) zn)
  have p2 := pt_lt (G' (pt g z) (by rw [pt_K k]; omega) (by omega)) (by rw [pt_K k]; omega)
  refine step_FS n2 G' kz o zn z3 zn z3 ⟨by simp [k],fun b f x => ?_,by simp [k],
    fun i a b => .inl (o i a b)⟩ (fun u T => T) (row_F e) (by simp) rfl rfl rfl rfl (by simp)
      (by simp)
  rw [k] at f; cases f; exact nf x

theorem step_S (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = S t z) :
    ∃ Q, copied (tape g (n+1)) = some Q ∧ TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by
  obtain ⟨t3,tz,zn,kt,o,T,fr⟩ := (law_S e).mp (G (n+1) (by omega) (by omega))
  have G' : Good g (n+1) := G.mono (by omega)
  exact step_FS n2 G' kt o (by omega) t3 zn (by omega) fr (fun u U => T.trans U) (row_S e)
    (by simp) rfl rfl rfl rfl (by simp) (by simp)

theorem step_V (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = V) :
    ∃ Q, copied (tape g (n+1)) = some Q ∧ TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by
  obtain ⟨n5,t,es,ef⟩ := (law_V e).mp (G (n+1) (by omega) (by omega))
  rw [show n+1-1 = n by omega] at es
  have G' : Good g (n+1) := G.mono (by omega)
  obtain ⟨t3,tz,⟨y,k,nf⟩,o⟩ := (law_F ef).mp (G' _ (by omega) (by omega))
  obtain ⟨y3,yt,yn,_⟩ := (law_K k).mp (G' t (by omega) (by omega))
  have x3 := nfs_ge G' yn (by omega) (by omega)
  have xy := pt_lt (G' y (by omega) (by omega)) (by omega)
  have sh : t+(n+1-t) = n+1 := by omega
  have er := row_V e
  rw [pt_F ef,pt_K k,show n+1-1 = n by omega] at er
  generalize zz : n+1-2 = z at *
  have zn : z+1 = n := by omega
  subst zn
  have A : glue g t (z+1+1-t) (z+1+1) (K (z+1)) (z+1+1) = K (z+1) := glue_at
  have E : ∀ i < z+1+1, glue g t (z+1+1-t) (z+1+1) (K (z+1)) i = g i := fun i c => glue_old c
  have pz : pt (glue g t (z+1+1-t) (z+1+1) (K (z+1))) (z+1) = z := by
    rw [pt_congr (E _ (by omega)),pt_S es]
  have o' : Over g t (z+1+1) := fun i a b => by
    rcases Nat.lt_trichotomy i z with c|rfl|c
    · exact o i a c
    · rw [pt_F ef]
    · rw [show i = z+1 by omega,pt_S es]; omega
  have low : ∀ e < pt g y, apEntry [pt g y,y,t,z,z+1,z+1+1,z+1+1+1] 3 e = some e := fun e c =>
    ap_low c (by show e ≤ z; omega)
  have high : ∀ e, t ≤ e → e ≤ z →
      apEntry [pt g y,y,t,z,z+1,z+1+1,z+1+1+1] 3 e = some (e+(z+1+1-t)) := fun e a b =>
    ap_high (st := t) (by show pt g y ≤ t; omega) rfl (by show z+1+1 = _; omega) a b
  have one : apEntry [pt g y,y,t,z,z+1,z+1+1,z+1+1+1] 3 y = some (z+1) := by
    rw [ap_mid (by show pt g y ≤ y; omega) (by show y < t; omega) (by show y ≤ z; omega) (by simp)]
    simp [List.idxOf_cons,xy.ne]
  have two : apEntry [pt g y,y,t,z,z+1,z+1+1,z+1+1+1] 3 (pt g y) = some z := by
    rw [ap_mid (by show pt g y ≤ pt g y; omega) (by show pt g y < t; omega)
      (by show pt g y ≤ z; omega) (by simp)]
    simp
  have L : Law (glue g t (z+1+1-t) (z+1+1) (K (z+1))) (z+1+1) := by
    refine (law_K A).mpr ⟨by omega,by omega,by rw [E _ (by omega),es]; trivial,
      fun i a b => by omega,fun z' f => ?_,fun c => by omega⟩
    rw [E _ (by omega),es] at f
  have H : Heads g (glue g t (z+1+1-t) (z+1+1) (K (z+1))) t z (z+1+1) := by
    refine ⟨L,fun f => by rw [k] at f; exact f.elim,fun _ => ⟨z+1,A,fun x => ?_⟩,fun u c T => ?_,
      by simp [A],by simp [A],fun b _ => ⟨y,k⟩⟩
    · rw [E _ (by omega),es]; simp
    · refine .step (r := z+1) (by rw [A]; rfl) (.step (r := z)
        (by rw [E _ (by omega),es]; rfl) (.step (r := t) (by rw [E _ (by omega),ef]; rfl) ?_))
      exact T.congr G' E (by omega) t3
  refine copy_step (st := t) (en := z) (d := z+1+1-t) (x := pt g y) (k := K (z+1)) n2 G' er
    (by simp) rfl rfl tz
    ⟨t3,by omega,by omega,sh,E,fun i a _ => glue_new sh a,o',fun _ x => by simp [k],
      fun _ f => ?_,L,fun _ => H⟩
    ⟨x3,low,high,?_,fun _ _ => ?_,fun u _ T => ?_⟩ ?_
  · obtain ⟨_,t',f1,_⟩ := (law_V f).mp (G' (t+1) (by omega) (by omega))
    rw [Nat.add_sub_cancel,k] at f1; cases f1
  · rw [pt_K k,one,pt_K A]
  · rw [pt_K k,two,pt_K A,pz]
  · cases T with
    | here f => rw [k] at f; cases f
    | step f T =>
      rw [k] at f; cases f
      cases T with
      | here f => exact (nf _ f).elim
      | step f T =>
        rw [pt_link f]
        exact T.lt G' (by have := pt_link f; omega) (by have := pt_link f; omega)
  · rw [row_K k,row_K A,pz]
    exact ⟨optMap_cons two (optMap_cons one (optMap_two (by rw [high t le_rfl tz.le,sh])
      (by rw [high (t+1) (by omega) tz]; congr 1; omega))),rfl⟩

/-! ## The row `K` -/

theorem comp_one (p : Pat) (i c : ℕ) {s : Row} (e : p[i-1]? = some (s,l)) (len : p.length = i) :
    comp p i [c] = p.take (i-1) ++ [(s.take l ++ [c] ++ (s.drop l).dropLast ++ [i+1],l+1),
      (s.take l ++ [c] ++ (s.drop l).dropLast ++ [i+1,i+2],l+1)] := by
  unfold comp
  simp only [List.insertionSort_cons,List.insertionSort_nil,List.orderedInsert_nil,
    List.length_singleton,e,one_ne_zero,if_false,List.range_one,List.map_cons,List.map_nil]
  rw [show p.drop i = [] from List.drop_eq_nil_of_le (by omega)]
  simp [List.range']

/-- `K b` over a row `F a`: the copy is one row, and its completion gives two. -/
theorem step_KF (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = K b) (f : g b = F a) :
    (∃ Q, copied (tape g (n+1)) = some Q) ∧
      ∃ Q, TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by
  obtain ⟨b3,bn,_,_,ad,_⟩ := (law_K e).mp (G (n+1) (by omega) (by omega))
  have := ad a f
  obtain rfl : b = n := by omega
  have G' : Good g (b+1) := G.mono (by omega)
  obtain ⟨a3,ab,⟨y,k,nf⟩,o⟩ := (law_F f).mp (G' b (by omega) bn)
  obtain ⟨y3,ya,yn,_⟩ := (law_K k).mp (G' a (by omega) (by omega))
  have x3 := nfs_ge G' yn (by omega) (by omega)
  have xy := pt_lt (G' y (by omega) (by omega)) (by omega)
  have er : row g (b+1) = ([a,b,b+1,b+1+1],1) := by rw [row_K e,pt_F f]
  have rb : row g b = ([pt g y,y,a,b,b+1],2) := by rw [row_F f,pt_K k]
  -- the copy
  have c : copied (tape g (b+1)) = some (tape g b ++ [([pt g y,y,b,b+1,b+2],2)]) := by
    rw [tape_succ,er,copied_concat (by rw [tape_length]; omega)]
    unfold copiedWith
    rw [if_neg (by simp [fromEnd]; omega),show fromEnd [a,b,b+1,b+1+1] (1+2) = b from rfl,
      show fromEnd [a,b,b+1,b+1+1] (1+1) = b+1 from rfl,← er,← tape_succ,
      block_eq (by omega) le_rfl,show b+1-b = 1 by omega,tape_dropLast]
    have E : ap (row g b).1 [a,b,b+1,b+1+1] 1 = some [pt g y,y,b,b+1,b+2] := by
      unfold ap
      rw [if_neg (by simp [fromEnd]; omega),rb]
      have lo : ∀ e < a, apEntry [a,b,b+1,b+1+1] 1 e = some e := fun e c =>
        ap_low c (by show e ≤ b+1; omega)
      have hi : ∀ e, b ≤ e → e ≤ b+1 → apEntry [a,b,b+1,b+1+1] 1 e = some (e+1) := fun e u v =>
        ap_high (st := b) (by show a ≤ b; omega) rfl rfl u v
      refine optMap_cons (lo _ (by omega)) (optMap_cons (lo _ ya) (optMap_cons ?_
        (optMap_two (hi b le_rfl (by omega)) (hi (b+1) (by omega) le_rfl))))
      rw [ap_mid (by show a ≤ a; omega) (by show a < b; omega) (by show a ≤ b+1; omega) (by simp)]
      simp
    simp only [List.range_one,List.map_cons,List.map_nil,Nat.add_zero,optMap]
    rw [E,rb]; rfl
  refine ⟨⟨_,c⟩,?_⟩
  -- the result
  let h : ℕ → Kd := fun i => if i < b+1 then g i else if i = b+1 then S a b else V
  have E : ∀ i < b+1, h i = g i := fun i c => if_pos c
  have h1 : h (b+1) = S a b := by simp [h]
  have h2 : h (b+2) = V := by simp [h]
  have Gh : Good h (b+1) := G'.congr E
  have L1 : Law h (b+1) := (law_S h1).mpr ⟨a3,ab,by omega,
    Key.congr (t := a) G' E ⟨y,k,nf⟩ (by omega) (by omega),fun i u v => by
      rw [pt_congr (E i v)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp v with w|rfl
      · exact o i u w
      · rw [pt_F f],
    .here (by rw [E b (by omega),f]),by rw [E b (by omega),f]; simp,
      by rw [E b (by omega),f]; simp,by rw [E b (by omega),f]; simp,fun i u v => by omega⟩
  have L2 : Law h (b+2) := (law_V h2).mpr ⟨by omega,a,by simpa using h1,by
    rw [show b+2-2 = b by omega,E b (by omega),f]⟩
  have H : Good h (b+2+1) := (Gh.snoc L1).snoc L2
  refine ⟨tape h (b+2),?_,_,_,rfl,H⟩
  have old : tape h b = tape g b := tape_old G' fun i l => E i (by omega)
  have r1 : row h (b+1) = ([pt g y,y,a,b,b+1,b+1+1],3) := by
    rw [row_S h1,pt_congr (E a (by omega)),pt_K k,pt_congr (E y (by omega))]
  have r2 : row h (b+2) = ([pt g y,y,a,b,b+1,b+2,b+2+1],3) := by
    rw [row_V h2,show b+2-2 = b by omega,show b+2-1 = b+1 by omega,pt_congr (E b (by omega)),pt_F f,
      pt_congr (E a (by omega)),pt_K k,pt_congr (E y (by omega))]
  -- the first completion
  have fc : fullcomp (tape g b ++ [([pt g y,y,b,b+1,b+2],2)]) (b+1) = tape h (b+2) := by
    have g1 : (tape g b ++ [([pt g y,y,b,b+1,b+2],2)])[b+1-1]? =
        some ([pt g y,y,b,b+1,b+2],2) := by
      rw [List.getElem?_append_right (by simp)]; simp
    have gd : ∀ x, 1 ≤ x → x ≤ b →
        fromEnd ((tape g b ++ [([pt g y,y,b,b+1,b+2],2)]).getD (x-1) ([],0)).1 3 = pt g x := by
      intro x u v
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp; omega),tape_get (by omega),
        show x-1+1 = x by omega]
      exact row_end (G' x u (by omega)) u
    have ch : ((chainXs (tape g b ++ [([pt g y,y,b,b+1,b+2],2)]) y b b).drop 1).dropLast = [a] := by
      obtain ⟨w,rfl⟩ : ∃ w, b = w+3 := ⟨b-3,by omega⟩
      have q1 := gd (w+3) (by omega) le_rfl
      have q2 := gd a (by omega) (by omega)
      rw [pt_F f] at q1; rw [pt_K k] at q2
      rw [chainXs,if_pos (by omega),q1,chainXs,if_pos ya,q2,chainXs,if_neg (lt_irrefl _)]
      rfl
    unfold fullcomp
    rw [g1]
    show comp _ _ ((chainXs _ y b b).drop 1).dropLast = _
    rw [ch,comp_one _ _ _ g1 (by simp),show b+2 = (b+1)+1 from rfl,tape_succ,tape_succ,old,
      r1,show b+1+1 = b+2 from rfl,r2]
    simp
  unfold TrackA.Raw.M
  rw [c,Option.map_some]
  congr 1
  rw [List.length_append,tape_length,List.length_singleton,List.range_succ,List.reverse_append,
    List.reverse_singleton,List.singleton_append,List.filter_cons,if_pos ?_,List.foldl_cons,fc]
  · refine fold_id H _ fun j m => ?_
    rw [List.mem_filter,List.mem_reverse,List.mem_range] at m
    obtain ⟨m1,m2⟩ := m
    refine ⟨by omega,?_⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using m1),tape_get m1] at m2
    rw [row_congr (G'.mono (by omega)) (fun i l => E i (by omega)) (G' (j+1) (by omega) (by omega))
      (by omega)]
    exact m2
  · rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
    simp [suitable]

theorem step_K (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = K b) :
    (∃ Q, copied (tape g (n+1)) = some Q) ∧
      ∃ Q, TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by
  obtain ⟨b3,bn,nf,o,_,nv⟩ := (law_K e).mp (G (n+1) (by omega) (by omega))
  have G' : Good g (n+1) := G.mono (by omega)
  by_cases hF : ∃ a, g b = F a
  · obtain ⟨a,f⟩ := hF; exact step_KF n2 G e f
  have hF : ∀ a, g b ≠ F a := fun a f => hF ⟨a,f⟩
  have x3 := nfs_ge G' nf (by omega) bn
  have xs := pt_lt (G' b (by omega) bn) (by omega)
  have sh : b+(n+1-b) = n+1 := by omega
  have ns : (∃ a, g b = N a) ∨ ∃ t a, g b = S t a := by
    rcases nfs_cases nf with h|⟨z,h⟩|h
    · exact .inl h
    · exact (hF z h).elim
    · exact .inr h
  obtain ⟨k',hk⟩ : ∃ k, (∃ a, g b = N a ∧ k = N b) ∨ ∃ t a, g b = S t a ∧ k = S t b := by
    rcases ns with ⟨a,h⟩|⟨t,a,h⟩
    · exact ⟨_,.inl ⟨a,h,rfl⟩⟩
    · exact ⟨_,.inr ⟨t,a,h,rfl⟩⟩
  have nk : ∀ y, g b ≠ K y := by rcases ns with ⟨a,h⟩|⟨t,a,h⟩ <;> simp [h]
  have low : ∀ e < pt g b, apEntry [pt g b,b,n+1,n+1+1] 1 e = some e := fun e c =>
    ap_low c (by show e ≤ n+1; omega)
  have one : apEntry [pt g b,b,n+1,n+1+1] 1 (pt g b) = some b := by
    rw [ap_mid (by show pt g b ≤ pt g b; omega) (by show pt g b < b; omega)
      (by show pt g b ≤ n+1; omega) (by simp)]
    simp
  have high : ∀ e, b ≤ e → e ≤ n+1 →
      apEntry [pt g b,b,n+1,n+1+1] 1 e = some (e+(n+1-b)) := fun e u v =>
    ap_high (st := b) (by show pt g b ≤ b; omega) rfl (by show n+1 = _; omega) u v
  have H := first_NS (en := n+1) (k := k') G' b3 bn sh hk bn
    ⟨by rcases ns with ⟨a,h⟩|⟨t,a,h⟩ <;> simp [h],fun y f => (nk y f).elim,fun _ _ _ => nv,
      fun i u v => .inl (o i u v)⟩ b3 (fun u T => T) (fun u a c d i i1 i2 => by
      rcases Nat.lt_trichotomy i b with y|rfl|y
      · exact c i i1 y
      · exact d
      · have := o i y i2; omega) low one
    (by rw [high b le_rfl bn.le]; congr 1) (by rw [high (b+1) (by omega) bn]; congr 1; omega)
  have lk : pt (glue g b (n+1-b) (n+1) k') (n+1) = b := by
    refine pt_link ?_
    rw [glue_at]; rcases hk with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> rfl
  obtain ⟨Q,q1,q2,q3⟩ := copy_step (st := b) (en := n+1) (d := n+1-b) (k := k') (x := pt g b) n2 G'
    (row_K e) (by simp) rfl rfl bn
    ⟨b3,bn,le_rfl,sh,fun i c => glue_old c,fun i a _ => glue_new sh a,o,fun _ => hF,nv,
      H.1.law,fun _ => H.1⟩
    ⟨x3,low,high,by rw [one,lk],fun y e => (nk y e).elim,fun u _ T => by
      cases T with
      | here f => exact (hF _ f).elim
      | step f T =>
        rw [pt_link f]
        exact T.lt G' (by have := pt_link f; omega) (by have := pt_link f; omega)⟩ H.2
  exact ⟨⟨Q,q1⟩,Q,q2,q3⟩

/-! ## Openings -/

theorem sh_up : sh a d r = up a d r := rfl

theorem up_pt (G : Good g n) (C : Round g h a n d) (l : q < n) (p : 3 ≤ q) :
    up a d (pt g q) = pt h (up a d q) := by
  by_cases c : a ≤ q
  · rw [up_ge c,round_pt G C c l]
  · have := pt_lt (G q (by omega) l) (by omega)
    rw [up_lt (by omega),up_lt (by omega),pt_congr (C.old q l)]

/-- A row of the opened block is the shifted row. -/
theorem open_row (G : Good g n) (C : Round g h a n d) (l : a ≤ m) (u : m < n) :
    shRow a d (row g m) = row h (m+d) := by
  have p := C.three; have la := C.lt
  have L := G m (by omega) u
  have E := C.new m l u
  have u0 : up a d 0 = 0 := up_lt (by omega)
  have u1 : up a d 1 = 1 := up_lt (by omega)
  have u2 : up a d 2 = 2 := up_lt (by omega)
  have um : up a d m = m+d := up_ge l
  have um' : up a d (m+1) = m+d+1 := by rw [up_ge (by omega)]; omega
  have lt : ∀ i, 1 ≤ i → i < n → pt g i < i := fun i a b => pt_lt (G i a b) a
  have key : ∀ t, 3 ≤ t → t < n → Key g t → 3 ≤ pt g t ∧ 3 ≤ pt g (pt g t) := by
    rintro t a b ⟨y,k,_⟩
    obtain ⟨y1,y2,y3,_⟩ := (law_K k).mp (G t (by omega) b)
    rw [pt_K k]
    exact ⟨y1,nfs_ge G y3 (by omega) (by omega)⟩
  unfold shRow
  cases e : g m with
  | B => have := (law_B e).mp L; omega
  | R =>
    rw [row_R e,row_R (by rw [E,e]; rfl)]
    simp only [List.map_cons,List.map_nil,sh_up,u0,u1,u2,um,um']
  | N x =>
    rw [row_N e,row_N (a := up a d x) (by rw [E,e]; rfl)]
    simp only [List.map_cons,List.map_nil,sh_up,u0,u1,u2,um,um']
  | K x =>
    obtain ⟨x1,x2,_⟩ := (law_K e).mp L
    rw [row_K e,row_K (b := up a d x) (by rw [E,e]; rfl)]
    simp only [List.map_cons,List.map_nil,sh_up,um,um',up_pt G C (show x < n by omega) x1]
  | F x =>
    obtain ⟨x1,x2,x3,_⟩ := (law_F e).mp L
    have := lt x (by omega) (by omega)
    have k := key x x1 (by omega) x3
    rw [row_F e,row_F (z := up a d x) (by rw [E,e]; rfl)]
    simp only [List.map_cons,List.map_nil,sh_up,um,um',up_pt G C (show x < n by omega) x1,
      up_pt G C (show pt g x < n by omega) k.1]
  | S t x =>
    obtain ⟨x1,x2,x3,x4,_⟩ := (law_S e).mp L
    have := lt t (by omega) (by omega)
    have k := key t x1 (by omega) x4
    rw [row_S e,row_S (t := up a d t) (z := up a d x) (by rw [E,e]; rfl)]
    simp only [List.map_cons,List.map_nil,sh_up,um,um',up_pt G C (show t < n by omega) x1,
      up_pt G C (show pt g t < n by omega) k.1]
  | V =>
    obtain ⟨v1,t,v2,v3⟩ := (law_V e).mp L
    have ne : m ≠ a := by rintro rfl; exact C.wide.notV e
    have ne' : m ≠ a+1 := by
      rintro rfl; exact C.wide.gap t (a+1-2) (by simpa using v2) u e
    obtain ⟨x1,x2,x4,_⟩ := (law_F v3).mp (G _ (by omega) (by omega))
    have := lt t (by omega) (by omega)
    have k := key t x1 (by omega) x4
    have w0 : up a d (m-2) = m+d-2 := by rw [up_ge (by omega)]; omega
    have w1 : up a d (m-1) = m+d-1 := by rw [up_ge (by omega)]; omega
    have w2 := up_pt G C (show m-2 < n by omega) (by omega)
    rw [w0,pt_F v3] at w2
    rw [row_V e,row_V (by rw [E,e]; rfl),pt_F v3]
    simp only [List.map_cons,List.map_nil,sh_up,um,um',w0,w1,← w2,
      up_pt G C (show t < n by omega) x1,up_pt G C (show pt g t < n by omega) k.1]

theorem row_le (G : Good g n) (l : 1 ≤ m) (u : m < n) : ∀ y ∈ (row g m).1, y ≤ m+1 := by
  have L := G m l u
  have lt : ∀ i, 1 ≤ i → i < n → pt g i < i := fun i a b => pt_lt (G i a b) a
  have key : ∀ t, 3 ≤ t → t < n → Key g t → 3 ≤ pt g t := by
    rintro t a b ⟨y,k,_⟩
    rw [pt_K k]; exact ((law_K k).mp (G t (by omega) b)).1
  cases e : g m with
  | B => unfold row; rw [e]; dsimp only; split <;> simp <;> omega
  | R => have := (law_R e).mp L; rw [row_R e]; simp; omega
  | N x => have := (law_N e).mp L; rw [row_N e]; simp; omega
  | K x =>
    have := (law_K e).mp L; have := lt x (by omega) (by omega)
    rw [row_K e]; simp; omega
  | F x =>
    obtain ⟨x1,x2,x3,_⟩ := (law_F e).mp L
    have := lt x (by omega) (by omega); have := key x x1 (by omega) x3
    have := lt (pt g x) (by omega) (by omega)
    rw [row_F e]; simp; omega
  | S t x =>
    obtain ⟨x1,x2,x3,x4,_⟩ := (law_S e).mp L
    have := lt t (by omega) (by omega); have := key t x1 (by omega) x4
    have := lt (pt g t) (by omega) (by omega)
    rw [row_S e]; simp; omega
  | V =>
    obtain ⟨v1,t,v2,v3⟩ := (law_V e).mp L
    obtain ⟨x1,x2,x4,_⟩ := (law_F v3).mp (G _ (by omega) (by omega))
    have := lt t (by omega) (by omega); have := key t x1 (by omega) x4
    have := lt (pt g t) (by omega) (by omega)
    rw [row_V e,pt_F v3]; simp; omega

/-- One round of an opening. -/
theorem round_step (G : Good g (n+1)) (W : Wide g a (n+1)) (p : 3 ≤ a) (l : a < n+1) :
    ∃ h m, Estep a (tape g n) = some (tape h m) ∧ Good h (m+1) ∧ Wide h a (m+1) ∧ a < m+1 := by
  let h : ℕ → Kd := fun i => if i < n+1 then g i else (g (i-(n+1-a))).up a (n+1-a)
  have C : Round g h a (n+1) (n+1-a) := ⟨p,l,by omega,fun i c => if_pos c,fun i u v => by
    show (if _ then _ else _) = _
    rw [if_neg (by omega),Nat.add_sub_cancel],W⟩
  refine ⟨h,n+(n+1-a),?_,by simpa [Nat.add_right_comm] using open_good G C,
    by simpa [Nat.add_right_comm] using round_wide G C,by omega⟩
  have split : tape g n = tape g (a-1) ++ (List.range (n+1-a)).map fun i => row g (a+i) := by
    conv_lhs => rw [show n = (a-1)+(n+1-a) by omega]
    unfold tape
    rw [List.range_add,List.map_append,List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]; rw [show a-1+i+1 = a+i by omega]
  unfold Estep
  rw [tape_length]
  conv_lhs => rw [split]
  rw [copied_snoc (blk' := (List.range (n+1-a)).map fun i => row h (a+i+(n+1-a)))
    (by rw [tape_length]; omega) (by simp; omega) (by omega),← split]
  · congr 1
    rw [← tape_old G (fun i l => C.old i (by omega))]
    unfold tape
    rw [List.range_add,List.map_append,List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]; rw [show a+i+(n+1-a) = n+i+1 by omega]
  · refine optMap_map _ _ _ _ fun i m => ?_
    have := List.mem_range.mp m
    show Option.map _ _ = _
    have e : n+1 = a+(n+1-a) := by omega
    have := ap_shift (a := a) (d := n+1-a) (by omega) (s := (row g (a+i)).1) fun x m => by
      have := row_le G (by omega) (by omega) x m; omega
    rw [← e] at this
    rw [this,Option.map_some,← open_row G C (by omega) (by omega)]
    rfl

theorem rounds : ∀ (k : ℕ) {g : ℕ → Kd} {n : ℕ}, Good g (n+1) → Wide g a (n+1) → 3 ≤ a →
    a < n+1 → ∀ {Q}, Eiter a k (tape g n) = some Q → Lawful Q
  | 0,_,_,G,_,_,_,_,e => by obtain rfl := Option.some.inj e; exact ⟨_,_,rfl,G⟩
  | k+1,_,_,G,W,p,l,_,e => by
    obtain ⟨h,m,e1,G',W',l'⟩ := round_step G W p l
    rw [Eiter,e1,Option.bind_some] at e
    exact rounds k G' W' p l' e

/-! ## The raw step -/

theorem Lawful.take {P : Pat} (h : Lawful P) (k : ℕ) : Lawful (P.take k) := by
  obtain ⟨g,n,rfl,G⟩ := h
  rcases Nat.le_total k n with l|l
  · exact ⟨g,k,tape_take l,G.mono (by omega)⟩
  · exact ⟨g,n,List.take_of_length_le (by simpa using l),G⟩

/-- **The raw step takes a lawful tape to a lawful tape.** -/
theorem step_lawful {P Q : Pat} (H : Lawful P) (two : 2 ≤ P.length) (e : rawStep P j = some Q) :
    Lawful Q := by
  have dl : Lawful P.dropLast := by rw [List.dropLast_eq_take]; exact H.take _
  obtain ⟨g,n,rfl,G⟩ := H
  rw [tape_length] at two
  have L := G n (by omega) (by omega)
  -- a deleting or successor step
  have drop : (if j = 0 then some (tape g n).dropLast else none) = some Q → Lawful Q := fun e => by
    split at e
    · obtain rfl := Option.some.inj e; exact dl
    · cases e
  rcases two.eq_or_lt with rfl|n3
  · have : Raw.case (tape g 2) = .zero := by unfold Raw.case; rw [if_pos (by simp)]
    unfold rawStep at e; rw [this] at e; cases e
  obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have len : (tape g (n+1)).length ≠ 2 := by simp; omega
  have kd : ∀ {s l}, row g (n+1) = (s,l) → Raw.kind (tape g (n+1)) =
      if s.take 3 = [0,1,2] ∧ s.length = 6 ∧ l = 3 then .limit
      else if s.take 3 = [0,1,2] ∧ s.length = 5 then .successor else .M := fun {s l} e => by
    rw [tape_succ,e,kind_concat (by simp; omega)]
  have ge : ∀ b, 3 ≤ b → b < n+1 → Nfs (g b) → 3 ≤ pt g b := fun b u v w =>
    nfs_ge (G.mono (by omega)) w (by omega) v
  -- the transient rows
  have tr : (∃ Q, copied (tape g (n+1)) = some Q) → (∀ s l, row g (n+1) = (s,l) → 3 ≤ s.headD 0) →
      (∃ Q, TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q) → Lawful Q := fun ⟨C,c⟩ hd ⟨Q',m,w⟩ => by
    have : Raw.case (tape g (n+1)) = .M := by
      obtain ⟨s,l',re⟩ : ∃ s l, row g (n+1) = (s,l) := ⟨_,_,rfl⟩
      unfold Raw.case
      rw [if_neg len,if_neg (by simp [c]),kd re]
      have := hd _ _ re
      have ne : s.take 3 ≠ [0,1,2] := fun e => by
        cases s with
        | nil => cases e
        | cons x xs =>
          rw [List.take_succ_cons] at e
          have := (List.cons.inj e).1
          simp at *; omega
      rw [if_neg (fun h => ne h.1),if_neg (fun h => ne h.1)]
    unfold rawStep at e; rw [this] at e; dsimp only at e
    split at e
    · rw [m] at e; obtain rfl := Option.some.inj e; exact w
    · cases e
  have keyhd : ∀ t, 3 ≤ t → t < n+1 → Key g t → 3 ≤ pt g (pt g t) := by
    rintro t a b ⟨y,k,_⟩
    obtain ⟨y1,y2,y3,_⟩ := (law_K k).mp (G t (by omega) (by omega))
    rw [pt_K k]; exact ge y y1 (by omega) y3
  cases k : g (n+1) with
  | B => have := (law_B k).mp L; omega
  | R =>
    unfold rawStep Raw.case at e
    rw [if_neg len] at e
    by_cases c : copied (tape g (n+1)) = none
    · rw [if_pos c] at e; exact drop e
    · rw [if_neg c,kd (row_R k),if_neg (by simp),if_pos (by simp)] at e; exact drop e
  | N a =>
    unfold rawStep Raw.case at e
    rw [if_neg len] at e
    by_cases c : copied (tape g (n+1)) = none
    · rw [if_pos c] at e; exact drop e
    · rw [if_neg c,kd (row_N k),if_pos (by simp)] at e
      obtain ⟨a3,an,fr⟩ := (law_N k).mp L
      dsimp only at e
      rw [tape_succ,row_N k,E_concat] at e
      exact rounds _ (G.mono (by omega)) fr.wide a3 an e
  | K b =>
    obtain ⟨x1,x2⟩ := step_K (by omega) G k
    obtain ⟨b3,bn,nf,_⟩ := (law_K k).mp L
    exact tr x1 (fun s l e => by rw [row_K k] at e; cases e; exact ge b b3 bn nf) x2
  | F z =>
    obtain ⟨Q',x1,x2,x3⟩ := step_F (by omega) G k
    obtain ⟨z3,zn,kz,_⟩ := (law_F k).mp L
    exact tr ⟨_,x1⟩ (fun s l e => by rw [row_F k] at e; cases e; exact keyhd z z3 zn kz) ⟨_,x2,x3⟩
  | S t z =>
    obtain ⟨Q',x1,x2,x3⟩ := step_S (by omega) G k
    obtain ⟨t3,tz,zn,kt,_⟩ := (law_S k).mp L
    exact tr ⟨_,x1⟩ (fun s l e => by
      rw [row_S k] at e; cases e; exact keyhd t t3 (by omega) kt) ⟨_,x2,x3⟩
  | V =>
    obtain ⟨Q',x1,x2,x3⟩ := step_V (by omega) G k
    obtain ⟨v1,t,_,v3⟩ := (law_V k).mp L
    obtain ⟨t3,tz,kt,_⟩ := (law_F v3).mp (G _ (by omega) (by omega))
    exact tr ⟨_,x1⟩ (fun s l e => by
      rw [row_V k,pt_F v3] at e; cases e; exact keyhd t t3 (by omega) kt) ⟨_,x2,x3⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
