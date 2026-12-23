import LogicUnity.CrossRepo.RoadCrossRootOpsCountFive
import LogicUnity.CrossRepo.RoadCrossRootFastMove
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder
open Kd

variable {g h : ℕ → Kd} {n m a b d q r s t y z st en x l j : ℕ}

/-! ## The step by rule 5 on lawful tapes, with its result

`step_F`, `step_S`, `step_V`, `step_K`, `step_KF` of `FastMove` say that the result is lawful. Here the same proofs also give the shapes of the result. -/

/-- The result of the step at row `n+1`: the rows `st .. en-1` are copied behind row `n`; `h` has the shapes of the result. -/
def Out (g h : ℕ → Kd) (st en n : ℕ) : Prop :=
  Copy g h st en (n+1) (n+1-st) ∧ TrackA.Raw.M (tape g (n+1)) = some (tape h (n+(en-st))) ∧ Good h (n+(en-st)+1)

theorem copy_out {t : Row} {k : Kd} (n2 : 2 ≤ n) (G : Good g (n+1))
    (e : row g (n+1) = (t,l)) (len : l+2 ≤ t.length)
    (e1 : fromEnd t (l+2) = st) (e2 : fromEnd t (l+1) = en) (se : st < en)
    (C : Copy g (glue g st d (n+1) k) st en (n+1) d)
    (A : Moves g (glue g st d (n+1) k) (apEntry t l) x st en (n+1) d)
    (first : optMap (apEntry t l) (row g st).1 = some (row (glue g st d (n+1) k) (n+1)).1 ∧
      (row (glue g st d (n+1) k) (n+1)).2 = (row g st).2) :
    (∃ Q, copied (tape g (n+1)) = some Q) ∧ TrackA.Raw.M (tape g (n+1)) = some (tape (glue g st d (n+1) k) (n+(en-st))) ∧
      Good (glue g st d (n+1) k) (n+(en-st)+1) := by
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

theorem out_FS {t : Row} (n2 : 2 ≤ n) (G : Good g (n+1)) (Kn : Key g en) (o : Over g en (n+1))
    (v : en < n+1) (p : 3 ≤ en) (zn : z < n+1) (z3 : 3 ≤ z) (fr : Free g z (n+1))
    (tp : ∀ u, Top g en u → Top g z u)
    (e : row g (n+1) = (t,l)) (len : l+2 ≤ t.length) (hh : t.headD 0 = pt g (pt g en))
    (e1 : fromEnd t (l+2) = pt g en) (e2 : fromEnd t (l+1) = en) (e3 : fromEnd t 2 = n+1)
    (at1 : pt g (pt g en) ∈ t) (at2 : t.getD (t.idxOf (pt g (pt g en))+l) 0 = z) :
    ∃ st k', g en = K st ∧ (∀ x, g st ≠ F x) ∧ 4 ≤ st ∧ st < en ∧ ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ t a, g st = S t a ∧ k' = S t z) ∧
      (∃ Q, copied (tape g (n+1)) = some Q) ∧ Out g (glue g st (n+1-st) (n+1) k') st en n := by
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
  have C : Copy g (glue g st (n+1-st) (n+1) k') st en (n+1) (n+1-st) :=
    ⟨s3,by omega,v.le,sh,fun i c => glue_old c,fun i a _ => glue_new sh a,o',fun _ => nf,nv,
      H.1.law,fun _ => H.1⟩
  have R := copy_out n2 G e len e1 e2 se C
    ⟨x3,low,high,by rw [one,lk],fun y e => (nk y e).elim,fun u _ T => ?_⟩ H.2
  cases T with
  | here f => exact (nf _ f).elim
  | step f T =>
    rw [pt_link f]
    exact T.lt G (by have := pt_link f; omega) (by have := pt_link f; omega)
  exact ⟨st,k',k,nf,by omega,se,hk,R.1,C,R.2⟩

theorem out_F (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = F z) :
    ∃ st k', g z = K st ∧ (∀ x, g st ≠ F x) ∧ 4 ≤ st ∧ st < z ∧ ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ t a, g st = S t a ∧ k' = S t z) ∧
      (∃ Q, copied (tape g (n+1)) = some Q) ∧ Out g (glue g st (n+1-st) (n+1) k') st z n := by
  obtain ⟨z3,zn,kz,o⟩ := (law_F e).mp (G (n+1) (by omega) (by omega))
  have G' : Good g (n+1) := G.mono (by omega)
  have p1 := pt_lt (G' z (by omega) zn) (by omega)
  obtain ⟨y,k,nf⟩ := id kz
  have k3 := (law_K k).mp (G' z (by omega) zn)
  have p2 := pt_lt (G' (pt g z) (by rw [pt_K k]; omega) (by omega)) (by rw [pt_K k]; omega)
  refine out_FS n2 G' kz o zn z3 zn z3 ⟨by simp [k],fun b f x => ?_,by simp [k],
    fun i a b => .inl (o i a b)⟩ (fun u T => T) (row_F e) (by simp) rfl rfl rfl rfl (by simp)
      (by simp)
  rw [k] at f; cases f; exact nf x

theorem out_S (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = S t z) :
    ∃ st k', g t = K st ∧ (∀ x, g st ≠ F x) ∧ 4 ≤ st ∧ st < t ∧ ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ t a, g st = S t a ∧ k' = S t z) ∧
      (∃ Q, copied (tape g (n+1)) = some Q) ∧ Out g (glue g st (n+1-st) (n+1) k') st t n := by
  obtain ⟨t3,tz,zn,kt,o,T,fr⟩ := (law_S e).mp (G (n+1) (by omega) (by omega))
  have G' : Good g (n+1) := G.mono (by omega)
  exact out_FS n2 G' kt o (by omega) t3 zn (by omega) fr (fun u U => T.trans U) (row_S e)
    (by simp) rfl rfl rfl rfl (by simp) (by simp)

theorem out_V (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = V) :
    ∃ t y, g n = S t (n-1) ∧ g (n-1) = F t ∧ g t = K y ∧ (∀ x, g y ≠ F x) ∧ 5 ≤ t ∧ t < n-1 ∧ y < t ∧
      (∃ Q, copied (tape g (n+1)) = some Q) ∧ Out g (glue g t (n+1-t) (n+1) (K n)) t (n-1) n := by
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
  have C : Copy g (glue g t (z+1+1-t) (z+1+1) (K (z+1))) t z (z+1+1) (z+1+1-t) :=
    ⟨t3,by omega,by omega,sh,E,fun i a _ => glue_new sh a,o',fun _ x => by simp [k],
      fun _ f => by
      obtain ⟨_,t',f1,_⟩ := (law_V f).mp (G' (t+1) (by omega) (by omega))
      rw [Nat.add_sub_cancel,k] at f1; cases f1,L,fun _ => H⟩
  refine ⟨t,y,es,ef,k,nf,by omega,tz,yt,?_⟩
  refine (fun R => ⟨R.1,C,R.2⟩) (copy_out (st := t) (en := z) (d := z+1+1-t) (x := pt g y) (k := K (z+1)) n2 G' er
    (by simp) rfl rfl tz C
    ⟨x3,low,high,?_,fun _ _ => ?_,fun u _ T => ?_⟩ ?_)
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

theorem out_KF (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = K b) (f : g b = F a) :
    b = n ∧ 5 ≤ a ∧ a < n ∧ (∃ Q, copied (tape g (n+1)) = some Q) ∧ ∃ h, (∀ i < n+1, h i = g i) ∧ h (n+1) = S a n ∧ h (n+2) = V ∧
      TrackA.Raw.M (tape g (n+1)) = some (tape h (n+2)) ∧ Good h (n+2+1) := by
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
  refine ⟨rfl,by omega,ab,⟨_,c⟩,?_⟩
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
  refine ⟨h,E,h1,h2,?_,H⟩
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

theorem out_K (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = K b) (hF : ∀ a, g b ≠ F a) :
    ∃ k', 4 ≤ b ∧ b < n+1 ∧ ((∃ a, g b = N a ∧ k' = N b) ∨ ∃ t a, g b = S t a ∧ k' = S t b) ∧
      (∃ Q, copied (tape g (n+1)) = some Q) ∧ Out g (glue g b (n+1-b) (n+1) k') b (n+1) n := by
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
  have C : Copy g (glue g b (n+1-b) (n+1) k') b (n+1) (n+1) (n+1-b) :=
    ⟨b3,bn,le_rfl,sh,fun i c => glue_old c,fun i a _ => glue_new sh a,o,fun _ => hF,nv,
      H.1.law,fun _ => H.1⟩
  have R := copy_out (st := b) (en := n+1) (d := n+1-b) (k := k') (x := pt g b) n2 G'
    (row_K e) (by simp) rfl rfl bn C
    ⟨x3,low,high,by rw [one,lk],fun y e => (nk y e).elim,fun u _ T => by
      cases T with
      | here f => exact (hF _ f).elim
      | step f T =>
        rw [pt_link f]
        exact T.lt G' (by have := pt_link f; omega) (by have := pt_link f; omega)⟩ H.2
  exact ⟨k',by omega,bn,hk,R.1,C,R.2⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
