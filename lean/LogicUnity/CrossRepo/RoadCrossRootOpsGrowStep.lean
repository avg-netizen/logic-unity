import LogicUnity.CrossRepo.RoadCrossRootFastCone

/-!
# CROSS-ROOT: the raw steps on lawful tapes, with their results

The theorems of `RoadCrossRootFastMove` say that a step gives some lawful tape. Here the result is written down; the proofs are those of that module.
* `Goes g n h m`: rule 5 takes the first `n+1` rows of `g` to the first `m` rows of `h`. `step_FS_at`, `step_V_at`, `step_KF_at`, `step_K_at`: the four kinds of transient rows.
* `openH`, `open_at`: one round of rule 4.
* `raw_of_goes`, `raw_open`: these are the raw steps.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder
open Kd

variable {g h : ℕ → Kd} {k' : Kd} {n m a b d q r s t y z st en x l j : ℕ}

/-- Rule 5 takes the first `n+1` rows of `g` to the first `m` rows of `h`. -/
def Goes (g : ℕ → Kd) (n : ℕ) (h : ℕ → Kd) (m : ℕ) : Prop :=
  (∃ Q, copied (tape g (n+1)) = some Q) ∧ TrackA.Raw.M (tape g (n+1)) = some (tape h m) ∧ Good h (m+1)

theorem copy_step_at {t : Row} {k : Kd} (n2 : 2 ≤ n) (G : Good g (n+1))
    (e : row g (n+1) = (t,l)) (len : l+2 ≤ t.length)
    (e1 : fromEnd t (l+2) = st) (e2 : fromEnd t (l+1) = en) (se : st < en)
    (C : Copy g (glue g st d (n+1) k) st en (n+1) d)
    (A : Moves g (glue g st d (n+1) k) (apEntry t l) x st en (n+1) d)
    (first : optMap (apEntry t l) (row g st).1 = some (row (glue g st d (n+1) k) (n+1)).1 ∧
      (row (glue g st d (n+1) k) (n+1)).2 = (row g st).2) :
    Goes g n (glue g st d (n+1) k) (n+(en-st)) := by
  have p3 := C.three; have pn := C.en_le; have sh := C.shift
  have H := copy_good G C
  have c := copied_tape (h := glue g st d (n+1) k) n2 e len e1 e2 (by omega) se.le pn sh
    (fun i a b => row_congr (G.mono (by omega)) (fun j l => C.old j (by omega))
      (G i a (by omega)) a) (fun i a b => by
        rcases a.eq_or_lt with rfl|a
        · rw [sh]; exact first
        · exact move_row G C A a b)
  have H' : Good (glue g st d (n+1) k) (n+(en-st)+1) := H.mono (by omega)
  exact ⟨⟨_,c⟩,M_eq H' c,H'⟩

theorem step_FS_at {t : Row} (n2 : 2 ≤ n) (G : Good g (n+1)) (k : g en = K st) (nf : ∀ x, g st ≠ F x) (o : Over g en (n+1))
    (v : en < n+1) (p : 3 ≤ en) (zn : z < n+1) (z3 : 3 ≤ z) (fr : Free g z (n+1))
    (tp : ∀ u, Top g en u → Top g z u)
    (e : row g (n+1) = (t,l)) (len : l+2 ≤ t.length) (hh : t.headD 0 = pt g (pt g en))
    (e1 : fromEnd t (l+2) = pt g en) (e2 : fromEnd t (l+1) = en) (e3 : fromEnd t 2 = n+1)
    (hk : (∃ a, g st = N a ∧ k' = N z) ∨ ∃ t a, g st = S t a ∧ k' = S t z)
    (at1 : pt g (pt g en) ∈ t) (at2 : t.getD (t.idxOf (pt g (pt g en))+l) 0 = z) :
    Goes g n (glue g st (n+1-st) (n+1) k') (n+(en-st)) := by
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
  refine copy_step_at n2 G e len e1 e2 se
    ⟨s3,by omega,v.le,sh,fun i c => glue_old c,fun i a _ => glue_new sh a,o',fun _ => nf,nv,
      H.1.law,fun _ => H.1⟩
    ⟨x3,low,high,by rw [one,lk],fun y e => (nk y e).elim,fun u _ T => ?_⟩ H.2
  cases T with
  | here f => exact (nf _ f).elim
  | step f T =>
    rw [pt_link f]
    exact T.lt G (by have := pt_link f; omega) (by have := pt_link f; omega)

theorem step_V_at (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = V) (e' : g (n-1) = F t) :
    Goes g n (glue g t (n+1-t) (n+1) (K n)) (n+(n-1-t)) := by
  obtain ⟨n5,t0,es,ef⟩ := (law_V e).mp (G (n+1) (by omega) (by omega))
  obtain rfl : t = t0 := by
    rw [show n+1-2 = n-1 by omega,e'] at ef; cases ef; rfl
  rw [show n+1-1 = n by omega] at es
  have G' : Good g (n+1) := G.mono (by omega)
  obtain ⟨t3,tz,⟨y,k,nf⟩,o⟩ := (law_F ef).mp (G' _ (by omega) (by omega))
  obtain ⟨y3,yt,yn,_⟩ := (law_K k).mp (G' t (by omega) (by omega))
  have x3 := nfs_ge G' yn (by omega) (by omega)
  have xy := pt_lt (G' y (by omega) (by omega)) (by omega)
  have sh : t+(n+1-t) = n+1 := by omega
  have er := row_V e
  rw [pt_F ef,pt_K k,show n+1-1 = n by omega] at er
  clear e'
  generalize zz : n+1-2 = z at *
  have zn : z+1 = n := by omega
  subst zn
  rw [Nat.add_sub_cancel]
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
  refine copy_step_at (st := t) (en := z) (d := z+1+1-t) (x := pt g y) (k := K (z+1)) n2 G' er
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

theorem step_KF_at (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = K b) (f : g b = F a) :
    Goes g n (fun i => if i < n+1 then g i else if i = n+1 then S a n else V) (n+2) := by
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
  refine ⟨⟨_,c⟩,?_,H⟩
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

theorem step_K_at (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = K b) (hF : ∀ a, g b ≠ F a)
    (hk : (∃ a, g b = N a ∧ k' = N b) ∨ ∃ t a, g b = S t a ∧ k' = S t b) :
    Goes g n (glue g b (n+1-b) (n+1) k') (n+(n+1-b)) := by
  obtain ⟨b3,bn,nf,o,_,nv⟩ := (law_K e).mp (G (n+1) (by omega) (by omega))
  have G' : Good g (n+1) := G.mono (by omega)
  have x3 := nfs_ge G' nf (by omega) bn
  have xs := pt_lt (G' b (by omega) bn) (by omega)
  have sh : b+(n+1-b) = n+1 := by omega
  have ns : (∃ a, g b = N a) ∨ ∃ t a, g b = S t a := by
    rcases nfs_cases nf with h|⟨z,h⟩|h
    · exact .inl h
    · exact (hF z h).elim
    · exact .inr h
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
  exact copy_step_at (st := b) (en := n+1) (d := n+1-b) (k := k') (x := pt g b) n2 G'
    (row_K e) (by simp) rfl rfl bn
    ⟨b3,bn,le_rfl,sh,fun i c => glue_old c,fun i a _ => glue_new sh a,o,fun _ => hF,nv,
      H.1.law,fun _ => H.1⟩
    ⟨x3,low,high,by rw [one,lk],fun y e => (nk y e).elim,fun u _ T => by
      cases T with
      | here f => exact (hF _ f).elim
      | step f T =>
        rw [pt_link f]
        exact T.lt G' (by have := pt_link f; omega) (by have := pt_link f; omega)⟩ H.2

/-! ## Rule 4, one round -/

/-- The shapes after one round of the opening of a row `N a` in place `n+1`. -/
def openH (g : ℕ → Kd) (a n i : ℕ) : Kd := if i < n+1 then g i else (g (i-(n+1-a))).up a (n+1-a)

theorem open_at (G : Good g (n+1)) (W : Wide g a (n+1)) (p : 3 ≤ a) (l : a < n+1) :
    Estep a (tape g n) = some (tape (openH g a n) (n+(n+1-a))) ∧ Good (openH g a n) (n+(n+1-a)+1) := by
  let h : ℕ → Kd := openH g a n
  have C : Round g h a (n+1) (n+1-a) := ⟨p,l,by omega,fun i c => if_pos c,fun i u v => by
    show (if _ then _ else _) = _
    rw [if_neg (by omega),Nat.add_sub_cancel],W⟩
  refine ⟨?_,by simpa [Nat.add_right_comm] using open_good G C⟩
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


/-! ## The raw step -/

theorem raw_of_goes (n2 : 2 ≤ n) (hd : 3 ≤ (row g (n+1)).1.headD 0) (H : Goes g n h m) : rawStep (tape g (n+1)) 0 = some (tape h m) := by
  obtain ⟨⟨C,c⟩,e,_⟩ := H
  have : Raw.case (tape g (n+1)) = .M := by
    obtain ⟨s,l',re⟩ : ∃ s l, row g (n+1) = (s,l) := ⟨_,_,rfl⟩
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
  unfold rawStep; rw [this]; exact e

theorem raw_open (G : Good g (n+1+1)) (e : g (n+1) = N a) (cs : Raw.case (tape g (n+1)) = .limit) :
    rawStep (tape g (n+1)) 0 = some (tape (openH g a n) (n+(n+1-a))) ∧ Good (openH g a n) (n+(n+1-a)+1) := by
  obtain ⟨a3,an,fr⟩ := (law_N e).mp (G (n+1) (by omega) (by omega))
  obtain ⟨p,q⟩ := open_at (G.mono (by omega)) fr.wide a3 an
  refine ⟨?_,q⟩
  unfold rawStep; rw [cs]; dsimp only
  rw [tape_succ,row_N e,E_concat]
  show (Estep a (tape g n)).bind (Eiter a 0) = _
  rw [p]; rfl

/-- A row `N a` makes a limit tape or a tape on which rule 2 applies. -/
theorem case_of_N (n2 : 2 ≤ n) (e : g (n+1) = N a) : Raw.case (tape g (n+1)) = .limit ∨ Raw.case (tape g (n+1)) = .del := by
  unfold Raw.case
  rw [if_neg (by simp; omega)]
  split
  · exact .inr rfl
  · rw [tape_succ,row_N e,kind_concat (by simp; omega),if_pos (by simp)]; exact .inl rfl
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
