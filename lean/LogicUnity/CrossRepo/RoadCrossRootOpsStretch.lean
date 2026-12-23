import LogicUnity.CrossRepo.RoadCrossRootFastCone
import LogicUnity.CrossRepo.RoadCrossRootOpsUpper

/-!
# CROSS-ROOT: how long rules 2 and 5 can go on in the chain cones

The tapes of a chain cone are sequences of seven shapes (`cone_lawful`). This module follows one step of rule 5 on the shapes and bounds a stretch of such steps.

* `Did`: the result of the step as shapes: the last row is replaced by a copy of the block of rows `st, …, en-1`. `did_F`, `did_S`, `did_V`, `did_K`, `did_KF`: the block for each shape. The proofs follow `step_F`, …, `step_K` of `RoadCrossRootFastMove`, which give only that the result is lawful.
* `cost w g m`: a sum along the references of row `m`, where a step that copies `s` rows has the price `w s`. **`cost_copy`**: copying a block does not raise it, except by `w 1` at a row `V`. **`step_cost`**: price of the step + cost after ≤ cost before.
* `cost_one`: `2 cost ≤ 3 m` for price 1. `cost_len`: `cost ≤ m²` for price `s`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder
open Kd

variable {g h : ℕ → Kd} {n m a b d q r s t y z st en x l i j N₀ : ℕ} {w : ℕ → ℕ}

/-! ## One step of rule 5 on the shapes -/

/-- The step on `tape g (n+1)` copies the rows `st, …, en-1` behind row `n`, the first of them as shape `k`. -/
structure Did (g : ℕ → Kd) (n st en : ℕ) (k : Kd) : Prop where
  copy : Copy g (glue g st (n+1-st) (n+1) k) st en (n+1) (n+1-st)
  run : TrackA.Raw.M (tape g (n+1)) = some (tape (glue g st (n+1-st) (n+1) k) (n+(en-st)))
  good : Good (glue g st (n+1-st) (n+1) k) (n+(en-st)+1)

theorem copy_did {t : Row} {k : Kd} (n2 : 2 ≤ n) (G : Good g (n+1))
    (e : row g (n+1) = (t,l)) (len : l+2 ≤ t.length)
    (e1 : fromEnd t (l+2) = st) (e2 : fromEnd t (l+1) = en) (se : st < en)
    (C : Copy g (glue g st (n+1-st) (n+1) k) st en (n+1) (n+1-st))
    (A : Moves g (glue g st (n+1-st) (n+1) k) (apEntry t l) x st en (n+1) (n+1-st))
    (first : optMap (apEntry t l) (row g st).1 = some (row (glue g st (n+1-st) (n+1) k) (n+1)).1 ∧
      (row (glue g st (n+1-st) (n+1) k) (n+1)).2 = (row g st).2) : Did g n st en k := by
  have p3 := C.three; have pn := C.en_le; have sh := C.shift
  have H := copy_good G C
  have c := copied_tape (h := glue g st (n+1-st) (n+1) k) n2 e len e1 e2 (by omega) se.le pn sh
    (fun i a b => row_congr (G.mono (by omega)) (fun j l => C.old j (by omega))
      (G i a (by omega)) a) (fun i a b => by
        rcases a.eq_or_lt with rfl|a
        · rw [sh]; exact first
        · exact move_row G C A a b)
  have H' : Good (glue g st (n+1-st) (n+1) k) (n+(en-st)+1) := H.mono (by omega)
  exact ⟨C,M_eq H' c,H'⟩

/-- The transient step at a row `F z` or `S t z`: the block ends at a row `K st`, and row `st`
gets the reference `z` for its own. -/
theorem did_FS {t : Row} (n2 : 2 ≤ n) (G : Good g (n+1)) (Kn : Key g en) (o : Over g en (n+1))
    (v : en < n+1) (p : 3 ≤ en) (zn : z < n+1) (z3 : 3 ≤ z) (fr : Free g z (n+1))
    (tp : ∀ u, Top g en u → Top g z u)
    (e : row g (n+1) = (t,l)) (len : l+2 ≤ t.length) (hh : t.headD 0 = pt g (pt g en))
    (e1 : fromEnd t (l+2) = pt g en) (e2 : fromEnd t (l+1) = en) (e3 : fromEnd t 2 = n+1)
    (at1 : pt g (pt g en) ∈ t) (at2 : t.getD (t.idxOf (pt g (pt g en))+l) 0 = z) :
    ∃ st k', pt g en = st ∧ ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ t a, g st = S t a ∧ k' = S t z) ∧ Did g n st en k' := by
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
  refine ⟨st,k',pt_K k,hk,copy_did n2 G e len e1 e2 se
    ⟨s3,by omega,v.le,sh,fun i c => glue_old c,fun i a _ => glue_new sh a,o',fun _ => nf,nv,
      H.1.law,fun _ => H.1⟩
    ⟨x3,low,high,by rw [one,lk],fun y e => (nk y e).elim,fun u _ T => ?_⟩ H.2⟩
  cases T with
  | here f => exact (nf _ f).elim
  | step f T =>
    rw [pt_link f]
    exact T.lt G (by have := pt_link f; omega) (by have := pt_link f; omega)

theorem did_F (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = F z) :
    ∃ st k', pt g z = st ∧ ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ t a, g st = S t a ∧ k' = S t z) ∧ Did g n st z k' := by
  obtain ⟨z3,zn,kz,o⟩ := (law_F e).mp (G (n+1) (by omega) (by omega))
  have G' : Good g (n+1) := G.mono (by omega)
  have p1 := pt_lt (G' z (by omega) zn) (by omega)
  obtain ⟨y,k,nf⟩ := id kz
  have k3 := (law_K k).mp (G' z (by omega) zn)
  have p2 := pt_lt (G' (pt g z) (by rw [pt_K k]; omega) (by omega)) (by rw [pt_K k]; omega)
  refine did_FS n2 G' kz o zn z3 zn z3 ⟨by simp [k],fun b f x => ?_,by simp [k],
    fun i a b => .inl (o i a b)⟩ (fun u T => T) (row_F e) (by simp) rfl rfl rfl rfl (by simp)
      (by simp)
  rw [k] at f; cases f; exact nf x

theorem did_S (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = S t z) :
    ∃ st k', pt g t = st ∧ ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ t a, g st = S t a ∧ k' = S t z) ∧ Did g n st t k' := by
  obtain ⟨t3,tz,zn,kt,o,T,fr⟩ := (law_S e).mp (G (n+1) (by omega) (by omega))
  have G' : Good g (n+1) := G.mono (by omega)
  exact did_FS n2 G' kt o (by omega) t3 zn (by omega) fr (fun u U => T.trans U) (row_S e)
    (by simp) rfl rfl rfl rfl (by simp) (by simp)

theorem did_V (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = V) :
    ∃ t, g n = S t (n-1) ∧ g (n-1) = F t ∧ Did g n t (n-1) (K n) := by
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
  rw [show n+1-2 = n-1 by omega] at *
  generalize zz : n-1 = z at *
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
    simp [xy.ne]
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
  refine ⟨t,es,ef,copy_did (st := t) (en := z) (x := pt g y) (k := K (z+1)) n2 G' er
    (by simp) rfl rfl tz
    ⟨t3,by omega,by omega,sh,E,fun i a _ => glue_new sh a,o',fun _ x => by simp [k],
      fun _ f => ?_,L,fun _ => H⟩
    ⟨x3,low,high,?_,fun _ _ => ?_,fun u _ T => ?_⟩ ?_⟩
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

/-- `K b` over a row `F a`: the copy is one row, and its completion gives two. -/
theorem did_KF (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = K b) (f : g b = F a) :
    b = n ∧ ∃ h : ℕ → Kd, (∀ i < b+1, h i = g i) ∧ h (b+1) = S a b ∧ h (b+2) = V ∧ Good h (b+2+1) ∧
      TrackA.Raw.M (tape g (n+1)) = some (tape h (b+2)) := by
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
  refine ⟨rfl,?_⟩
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
  refine ⟨h,E,h1,h2,H,?_⟩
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

theorem did_K (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = K b) (hF : ∀ a, g b ≠ F a) :
    ∃ k', ((∃ a, g b = N a ∧ k' = N b) ∨ ∃ t a, g b = S t a ∧ k' = S t b) ∧ Did g n b (n+1) k' := by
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
  exact ⟨k',hk,copy_did (st := b) (en := n+1) (k := k') (x := pt g b) n2 G'
    (row_K e) (by simp) rfl rfl bn
    ⟨b3,bn,le_rfl,sh,fun i c => glue_old c,fun i a _ => glue_new sh a,o,fun _ => hF,nv,
      H.1.law,fun _ => H.1⟩
    ⟨x3,low,high,by rw [one,lk],fun y e => (nk y e).elim,fun u _ T => by
      cases T with
      | here f => exact (hF _ f).elim
      | step f T =>
        rw [pt_link f]
        exact T.lt G' (by have := pt_link f; omega) (by have := pt_link f; omega)⟩ H.2⟩

/-! ## The cost along the references -/

/-- Price of the steps at row `m` until a copy of row `q` is last, and `q`. -/
def nx (w : ℕ → ℕ) (g : ℕ → Kd) (m : ℕ) : Option (ℕ × ℕ) :=
  match g m with
  | K b => match g b with
    | F t => some (w 2+w (m-1-t)+w 1,m-2)
    | _ => some (w (m-b),m-1)
  | F z => some (w (z-pt g z),z-1)
  | S t _ => some (w (t-pt g t),t-1)
  | V => match g (m-2) with
    | F t => some (w (m-2-t)+w 1,m-3)
    | _ => none
  | _ => none
/-- The sum of the prices along the way. -/
def cost (w : ℕ → ℕ) (g : ℕ → Kd) (m : ℕ) : ℕ :=
  match nx w g m with
  | none => 0
  | some (c,q) => if q < m then c + cost w g q else 0
termination_by m

theorem cost_some {c : ℕ} (e : nx w g m = some (c,q)) (l : q < m) : cost w g m = c + cost w g q := by
  rw [cost,e]; exact if_pos l
theorem cost_none (e : nx w g m = none) : cost w g m = 0 := by rw [cost,e]
theorem cost_K (e : g m = K b) (f : ∀ t, g b ≠ F t) (l : 0 < m) : cost w g m = w (m-b) + cost w g (m-1) := by
  refine cost_some ?_ (by omega)
  unfold nx; rw [e]; dsimp only
  cases k : g b <;> first | rfl | exact absurd k (f _)
theorem cost_KF (e : g m = K b) (f : g b = F t) (l : 2 ≤ m) : cost w g m = w 2+w (m-1-t)+w 1 + cost w g (m-2) :=
  cost_some (by simp only [nx,e,f]) (by omega)
theorem cost_F (e : g m = F z) (p : 1 ≤ z) (l : z < m) : cost w g m = w (z-pt g z) + cost w g (z-1) :=
  cost_some (by simp only [nx,e]) (by omega)
theorem cost_S (e : g m = S t z) (p : 1 ≤ t) (l : t < m) : cost w g m = w (t-pt g t) + cost w g (t-1) :=
  cost_some (by simp only [nx,e]) (by omega)
theorem cost_V (e : g m = V) (f : g (m-2) = F t) (l : 3 ≤ m) : cost w g m = w (m-2-t)+w 1 + cost w g (m-3) :=
  cost_some (by simp only [nx,e,f]) (by omega)
theorem cost_N (e : g m = N a) : cost w g m = 0 := cost_none (by simp only [nx,e])
theorem cost_R (e : g m = R) : cost w g m = 0 := cost_none (by simp only [nx,e])
theorem cost_B (e : g m = B) : cost w g m = 0 := cost_none (by simp only [nx,e])

/-- The cost of a row depends on the rows up to it. -/
theorem cost_congr (G : Good g n) (E : ∀ i < n, h i = g i) : ∀ m, 1 ≤ m → m < n → cost w h m = cost w g m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p l
    have L := G m p l
    have em := E m l
    cases k : g m with
    | B => rw [cost_B k,cost_B (em.trans k)]
    | R => rw [cost_R k,cost_R (em.trans k)]
    | N a => rw [cost_N k,cost_N (em.trans k)]
    | K b =>
      obtain ⟨b3,bm,nf,_⟩ := (law_K k).mp L
      by_cases f : ∃ t, g b = F t
      · obtain ⟨t,f⟩ := f
        rw [cost_KF k f (by omega),cost_KF (em.trans k) ((E b (by omega)).trans f) (by omega),ih (m-2) (by omega) (by omega) (by omega)]
      · have f : ∀ t, g b ≠ F t := fun t e => f ⟨t,e⟩
        rw [cost_K k f (by omega),cost_K (em.trans k) (by rw [E b (by omega)]; exact f) (by omega),ih (m-1) (by omega) (by omega) (by omega)]
    | F z =>
      obtain ⟨z3,zm,_⟩ := (law_F k).mp L
      rw [cost_F k (by omega) zm,cost_F (em.trans k) (by omega) zm,pt_congr (E z (by omega)),ih (z-1) (by omega) (by omega) (by omega)]
    | S t z =>
      obtain ⟨t3,tz,zm,_⟩ := (law_S k).mp L
      rw [cost_S k (by omega) (by omega),cost_S (em.trans k) (by omega) (by omega),pt_congr (E t (by omega)),ih (t-1) (by omega) (by omega) (by omega)]
    | V =>
      obtain ⟨m5,t,_,f⟩ := (law_V k).mp L
      rw [cost_V k f (by omega),cost_V (em.trans k) ((E _ (by omega)).trans f) (by omega),ih (m-3) (by omega) (by omega) (by omega)]

/-- **A copied row costs at most `δ` more than the original**, if this holds for the first row of the block and for a reference to it. -/
theorem cost_copy {δ : ℕ} (G : Good g n) (C : Copy g h st en n d) (one : cost w h n ≤ cost w g st + δ)
    (key : ∀ y, g st = K y → w (n-pt h n) + cost w h (n-1) ≤ w (st-pt g st) + cost w g (st-1) + δ) :
    ∀ i, st ≤ i → i < en → cost w h (i+d) ≤ cost w g i + δ := by
  have st3 := C.three
  have sh := C.shift
  have en' := C.en_le
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro lo hi
    rcases lo.eq_or_lt with rfl|lo
    · rw [sh]; exact one
    have L := G i (by omega) (by omega)
    have hh := C.new i lo hi
    have ab := C.above i lo (by omega)
    have H := C.heads (by omega)
    have nF := C.noF (by omega)
    have nV := C.noV (by omega)
    -- rows after `st` keep their kind
    have isF : ∀ {b t}, st ≤ b → b < i → g b = F t → st < b ∧ t < b ∧ st ≤ t ∧ h (b+d) = F (t+d) := by
      intro b t l1 l2 e
      have l : st < b := lt_of_le_of_ne l1 fun x => nF t (by rw [x]; exact e)
      have q := C.above b l (by omega)
      rw [pt_F e] at q
      exact ⟨l,((law_F e).mp (G b (by omega) (by omega))).2.1,q,by rw [C.new b l (by omega),e]; simp only [Kd.up]; rw [up_ge q]⟩
    cases k : g i with
    | B => rw [cost_B (by rw [hh,k]; rfl)]; exact Nat.zero_le _
    | R => rw [cost_R (by rw [hh,k]; rfl)]; exact Nat.zero_le _
    | N a => rw [cost_N (a:=up st d a) (by rw [hh,k]; rfl)]; exact Nat.zero_le _
    | K b =>
      obtain ⟨b3,bi,nf,_,ad,_⟩ := (law_K k).mp L
      rw [pt_K k] at ab
      have hk : h (i+d) = K (b+d) := by rw [hh,k]; simp only [Kd.up]; rw [up_ge ab]
      by_cases f : ∃ t, g b = F t
      · obtain ⟨t,f⟩ := f
        obtain ⟨l1,l2,l3,hf⟩ := isF ab bi f
        have ib := ad t f
        rw [cost_KF k f (by omega),cost_KF hk hf (by omega),show i+d-1-(t+d) = i-1-t by omega,show i+d-2 = i-2+d by omega]
        have := ih (i-2) (by omega) (by omega) (by omega)
        omega
      · have f : ∀ t, g b ≠ F t := fun t e => f ⟨t,e⟩
        have hf : ∀ t, h (b+d) ≠ F t := by
          rcases ab.eq_or_lt with rfl|l
          · rw [sh]; exact H.notF
          · intro t e
            rw [C.new b l (by omega)] at e
            cases gb : g b <;> rw [gb] at e <;> first | exact f _ gb | cases e
        rw [cost_K k f (by omega),cost_K hk hf (by omega),show i+d-(b+d) = i-b by omega,show i+d-1 = i-1+d by omega]
        have := ih (i-1) (by omega) (by omega) (by omega)
        omega
    | F z =>
      obtain ⟨z3,zi,_⟩ := (law_F k).mp L
      rw [pt_F k] at ab
      have hk : h (i+d) = F (z+d) := by rw [hh,k]; simp only [Kd.up]; rw [up_ge ab]
      rw [cost_F k (by omega) zi,cost_F hk (by omega) (by omega)]
      rcases ab.eq_or_lt with rfl|l
      · obtain ⟨y,kz,_⟩ := ((law_F k).mp L).2.2.1
        have := key y kz
        rw [sh]; omega
      · have p := copy_pt G C l (by omega)
        have := C.above z l (by omega)
        rw [p,show z+d-(pt g z+d) = z-pt g z by omega,show z+d-1 = z-1+d by omega]
        have := ih (z-1) (by omega) (by omega) (by omega)
        omega
    | S t z =>
      obtain ⟨t3,tz,zi,kt,_⟩ := (law_S k).mp L
      rw [cost_S k (by omega) (by omega)]
      have hk : h (i+d) = S (up st d t) (up st d z) := by rw [hh,k]; rfl
      rcases Nat.lt_trichotomy t st with l|rfl|l
      · rw [up_lt l] at hk
        rw [cost_S hk (by omega) (by omega),pt_congr (C.old t (by omega)),cost_congr G (fun i c => C.old i c) (t-1) (by omega) (by omega)]
        omega
      · rw [up_ge le_rfl] at hk
        rw [cost_S hk (by omega) (by omega)]
        obtain ⟨y,kz,_⟩ := kt
        have := key y kz
        rw [sh]; omega
      · rw [up_ge l.le] at hk
        have p := copy_pt G C l (by omega)
        have := C.above t l (by omega)
        rw [cost_S hk (by omega) (by omega),p,show t+d-(pt g t+d) = t-pt g t by omega,show t+d-1 = t-1+d by omega]
        have := ih (t-1) (by omega) (by omega) (by omega)
        omega
    | V =>
      obtain ⟨i5,t,e1,f⟩ := (law_V k).mp L
      have a1 : i ≠ st+1 := by rintro rfl; exact nV k
      obtain ⟨l1,l2,l3,hf⟩ := isF (b:=i-2) (by omega) (by omega) f
      rw [cost_V k f (by omega),cost_V (t:=t+d) (by rw [hh,k]; rfl) (by rw [← hf]; congr 1; omega) (by omega),
        show i+d-2-(t+d) = i-2-t by omega,show i+d-3 = i-3+d by omega]
      have := ih (i-3) (by omega) (by omega) (by omega)
      omega

/-- The first row of a copied block, if it is a row `N` or `S`. -/
theorem first_cost {k' : Kd} (G : Good g n) (C : Copy g h st en n d) (A : h n = k')
    (hk : (∃ a, g st = N a ∧ k' = N z) ∨ ∃ t a, g st = S t a ∧ k' = S t z) : ∀ i, st ≤ i → i < en → cost w h (i+d) ≤ cost w g i + 0 := by
  have st3 := C.three
  have l := C.lt
  refine cost_copy G C ?_ fun y e => ?_
  · rcases hk with ⟨a,e,rfl⟩|⟨t,a,e,rfl⟩
    · rw [cost_N A]; exact Nat.zero_le _
    · obtain ⟨t3,ta,as,_⟩ := (law_S e).mp (G st (by omega) l)
      rw [cost_S A (by omega) (by omega),cost_S e (by omega) (by omega),pt_congr (C.old t (by omega)),
        cost_congr G (fun i c => C.old i c) (t-1) (by omega) (by omega)]
      omega
  · rcases hk with ⟨a,e',_⟩|⟨t,a,e',_⟩ <;> · rw [e'] at e; cases e

/-- A row on which rule 5 works. -/
def Rule5 : Kd → Prop
  | K _ => True | F _ => True | S _ _ => True | V => True | _ => False

/-- **One step of rule 5**: it copies `s` rows, and its price and the cost after it are at most the cost before it. -/
theorem step_cost (n2 : 2 ≤ n) (G : Good g (n+1+1)) (mv : Rule5 (g (n+1))) :
    ∃ (h : ℕ → Kd) (m s : ℕ), TrackA.Raw.M (tape g (n+1)) = some (tape h m) ∧ Good h (m+1) ∧ m+1 = n+1+s ∧ 1 ≤ s ∧
      ∀ w : ℕ → ℕ, w s + cost w h m ≤ cost w g (n+1) := by
  have G' : Good g (n+1) := G.mono (by omega)
  have fin : ∀ {st en : ℕ} {k' : Kd}, Did g n st en k' → st < en → ∀ {w : ℕ → ℕ} {δ : ℕ},
      (∀ i, st ≤ i → i < en → cost w (glue g st (n+1-st) (n+1) k') (i+(n+1-st)) ≤ cost w g i + δ) →
      cost w (glue g st (n+1-st) (n+1) k') (n+(en-st)) ≤ cost w g (en-1) + δ := by
    intro st en k' D l w δ H
    have := D.copy.lt
    have := H (en-1) (by omega) (by omega)
    rwa [show en-1+(n+1-st) = n+(en-st) by omega] at this
  cases k : g (n+1) with
  | B => rw [k] at mv; exact mv.elim
  | R => rw [k] at mv; exact mv.elim
  | N a => rw [k] at mv; exact mv.elim
  | K b =>
    obtain ⟨b3,bn,_⟩ := (law_K k).mp (G (n+1) (by omega) (by omega))
    by_cases f : ∃ a, g b = F a
    · obtain ⟨a,f⟩ := f
      obtain ⟨rfl,h,E,h1,h2,Gh,run⟩ := did_KF n2 G k f
      refine ⟨h,b+2,2,run,Gh,by omega,by omega,fun w => ?_⟩
      rw [cost_KF k f (by omega),cost_V h2 (t:=a) (by rw [show b+2-2 = b by omega,E b (by omega),f]) (by omega),
        show b+2-3 = b-1 by omega,show b+1-2 = b-1 by omega,cost_congr G' E (b-1) (by omega) (by omega),show b+2-2-a = b+1-1-a by omega]
      omega
    · have f : ∀ a, g b ≠ F a := fun a e => f ⟨a,e⟩
      obtain ⟨k',hk,D⟩ := did_K n2 G k f
      refine ⟨_,_,n+1-b,D.run,D.good,by omega,by omega,fun w => ?_⟩
      have := fin D bn (first_cost (w:=w) G' D.copy glue_at hk)
      rw [cost_K k f (by omega)]
      rw [show n+1-1 = n by omega] at *
      omega
  | F z =>
    obtain ⟨z3,zn,_⟩ := (law_F k).mp (G (n+1) (by omega) (by omega))
    obtain ⟨st,k',e,hk,D⟩ := did_F n2 G k
    have l := pt_lt (G z (by omega) (by omega)) (by omega)
    subst e
    refine ⟨_,_,z-pt g z,D.run,D.good,by omega,by omega,fun w => ?_⟩
    have := fin D l (first_cost (w:=w) G' D.copy glue_at hk)
    rw [cost_F k (by omega) zn]; omega
  | S t z =>
    obtain ⟨t3,tz,zn,_⟩ := (law_S k).mp (G (n+1) (by omega) (by omega))
    obtain ⟨st,k',e,hk,D⟩ := did_S n2 G k
    have l := pt_lt (G t (by omega) (by omega)) (by omega)
    subst e
    refine ⟨_,_,t-pt g t,D.run,D.good,by omega,by omega,fun w => ?_⟩
    have := fin D l (first_cost (w:=w) G' D.copy glue_at hk)
    rw [cost_S k (by omega) (by omega)]; omega
  | V =>
    obtain ⟨n5,_⟩ := (law_V k).mp (G (n+1) (by omega) (by omega))
    obtain ⟨t,es,ef,D⟩ := did_V n2 G k
    obtain ⟨t3,tn,⟨y,ky,ny⟩,_⟩ := (law_F ef).mp (G (n-1) (by omega) (by omega))
    have ty := pt_lt (G t (by omega) (by omega)) (by omega)
    refine ⟨_,_,n-1-t,D.run,D.good,by omega,by omega,fun w => ?_⟩
    have old := D.copy.old
    have A : glue g t (n+1-t) (n+1) (K n) (n+1) = K n := glue_at
    have hn : glue g t (n+1-t) (n+1) (K n) n = S t (n-1) := (old n (by omega)).trans es
    have cn : cost w (glue g t (n+1-t) (n+1) (K n)) n = w (t-pt g t) + cost w g (t-1) := by
      rw [cost_S hn (by omega) (by omega),pt_congr (old t (by omega)),cost_congr G' old (t-1) (by omega) (by omega)]
    have ct : cost w g t = w (t-pt g t) + cost w g (t-1) := by rw [cost_K ky ny (by omega),pt_K ky]
    have := fin D tn (cost_copy (w:=w) (δ:=w 1) G' D.copy
      (by rw [cost_K A (by rw [hn]; simp) (by omega),show n+1-n = 1 by omega,show n+1-1 = n by omega,cn,ct]; omega)
      (fun y' _ => by rw [pt_K A,show n+1-n = 1 by omega,show n+1-1 = n by omega,cn]; omega))
    rw [cost_V k (by rw [show n+1-2 = n-1 by omega]; exact ef) (by omega),show n+1-2-t = n-1-t by omega,show n+1-3 = n-1-1 by omega]
    omega

/-- Price 1 for each step: at most `3m/2`. -/
theorem cost_one (G : Good g n) : ∀ m, 1 ≤ m → m < n → 2*cost (fun _ => 1) g m ≤ 3*m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p l
    have L := G m p l
    cases k : g m with
    | B => rw [cost_B k]; omega
    | R => rw [cost_R k]; omega
    | N a => rw [cost_N k]; omega
    | K b =>
      obtain ⟨b3,bm,_⟩ := (law_K k).mp L
      by_cases f : ∃ t, g b = F t
      · obtain ⟨t,f⟩ := f
        have := ih (m-2) (by omega) (by omega) (by omega)
        rw [cost_KF k f (by omega)]; omega
      · have := ih (m-1) (by omega) (by omega) (by omega)
        rw [cost_K k (fun t e => f ⟨t,e⟩) (by omega)]; omega
    | F z =>
      obtain ⟨z3,zm,_⟩ := (law_F k).mp L
      have := ih (z-1) (by omega) (by omega) (by omega)
      rw [cost_F k (by omega) zm]; omega
    | S t z =>
      obtain ⟨t3,tz,zm,_⟩ := (law_S k).mp L
      have := ih (t-1) (by omega) (by omega) (by omega)
      rw [cost_S k (by omega) (by omega)]; omega
    | V =>
      obtain ⟨m5,t,_,f⟩ := (law_V k).mp L
      have := ih (m-3) (by omega) (by omega) (by omega)
      rw [cost_V k f (by omega)]; omega

/-- The number of copied rows as price: at most `m²`. -/
theorem cost_len (G : Good g n) : ∀ m, 1 ≤ m → m < n → cost (fun s => s) g m ≤ m*m := by
  have sq : ∀ {i m c : ℕ}, i < m → c ≤ i*i → c+m ≤ m*m := fun {i m c} l h => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt l
    nlinarith
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p l
    have L := G m p l
    cases k : g m with
    | B => rw [cost_B k]; exact Nat.zero_le _
    | R => rw [cost_R k]; exact Nat.zero_le _
    | N a => rw [cost_N k]; exact Nat.zero_le _
    | K b =>
      obtain ⟨b3,bm,_⟩ := (law_K k).mp L
      by_cases f : ∃ t, g b = F t
      · obtain ⟨t,f⟩ := f
        have t3 := ((law_F f).mp (G b (by omega) (by omega))).1
        have := sq (m:=m) (by omega) (ih (m-2) (by omega) (by omega) (by omega))
        rw [cost_KF k f (by omega)]; omega
      · have := sq (m:=m) (by omega) (ih (m-1) (by omega) (by omega) (by omega))
        rw [cost_K k (fun t e => f ⟨t,e⟩) (by omega)]; omega
    | F z =>
      obtain ⟨z3,zm,_⟩ := (law_F k).mp L
      have := sq (m:=m) (by omega) (ih (z-1) (by omega) (by omega) (by omega))
      rw [cost_F k (by omega) zm]; omega
    | S t z =>
      obtain ⟨t3,tz,zm,_⟩ := (law_S k).mp L
      have := sq (m:=m) (by omega) (ih (t-1) (by omega) (by omega) (by omega))
      rw [cost_S k (by omega) (by omega)]; omega
    | V =>
      obtain ⟨m5,t,_,f⟩ := (law_V k).mp L
      have := sq (m:=m) (by omega) (ih (m-3) (by omega) (by omega) (by omega))
      rw [cost_V k f (by omega)]; omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
