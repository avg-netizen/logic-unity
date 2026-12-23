import LogicUnity.CrossRepo.RoadCrossRootFastCone

/-!
# CROSS-ROOT: no copying step gives a tape that ends with the pointer to row 3

* **`copy_last`**: the result of a transient step (rule 5) on a tape of a chain cone does not end with the row `(0,1,2,3,·,·)/3`.
* `step_KFV`, `step_KN`: the two cases of a step at a row `K b`, with what the lawful-tape theorems do not say: over a row `F` the result ends with a row `V`, else it is the copy.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder
open Kd

variable {g h : ℕ → Kd} {n m a b c d t z en l : ℕ}

/-- `K b` over a row `F a`: the result ends with a row `V` (the proof of `step_KF`). -/
theorem step_KFV (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = K b) (f : g b = F a) :
    ∃ h, TrackA.Raw.M (tape g (n+1)) = some (tape h (n+1+1)) ∧ h (n+1+1) = V := by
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
  refine ⟨h,?_,h2⟩
  show TrackA.Raw.M (tape g (b+1)) = some (tape h (b+2))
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

/-- `K b` over any other row: the result is the copy (the proof of `step_K`). -/
theorem step_KN (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : g (n+1) = K b) (hF : ∀ a, g b ≠ F a) :
    ∃ Q, copied (tape g (n+1)) = some Q ∧ TrackA.Raw.M (tape g (n+1)) = some Q := by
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
  exact ⟨Q,q1,q2⟩

/-! ## The last row of a copy -/

theorem optMap_at {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, optMap f l = some r → ∀ {i : ℕ} {x : α}, l[i]? = some x → ∃ y, r[i]? = some y ∧ f x = some y
  | [], r, h, i, x, e => by simp at e
  | a::l, r, h, i, x, e => by
    unfold optMap at h
    split at h
    · rename_i y ys e1 e2
      obtain rfl := Option.some.inj h
      cases i with
      | zero => obtain rfl := Option.some.inj e; exact ⟨y,rfl,e1⟩
      | succ i => exact optMap_at e2 (i:=i) (by simpa using e)
    · cases h
theorem optMap_size {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, optMap f l = some r → r.length = l.length
  | [], r, h => by obtain rfl := Option.some.inj h; rfl
  | x::l, r, h => by
    unfold optMap at h
    split at h
    · rename_i y ys _ e2
      obtain rfl := Option.some.inj h
      rw [List.length_cons,List.length_cons,optMap_size e2]
    · cases h

/-- A row with six entries and step 3 has its reference in the fourth place. -/
theorem six_row (e6 : (row g m).1.length = 6) (e3 : (row g m).2 = 3) (L : Law g m) : (row g m).1[3]? = some (pt g m) := by
  cases k : g m with
  | B => have := (law_B k).mp L; unfold row at e3; rw [k] at e3; dsimp only at e3; split at e3 <;> simp at e3
  | R => rw [row_R k] at e3; cases e3
  | N a => rw [row_N k,pt_N k]; rfl
  | K a => rw [row_K k] at e3; cases e3
  | F a => rw [row_F k] at e3; cases e3
  | S a b => rw [row_S k,pt_S k]; rfl
  | V => rw [row_V k] at e6; cases e6

theorem copy_last_of {t : Row} {Q : Pat} (n2 : 2 ≤ n) (G : Good g (n+1+1)) (e : row g (n+1) = (t,l)) (e2 : fromEnd t (l+1) = en) (e1 : fromEnd t (l+2) = b)
    (e3 : fromEnd t 2 = n+1) (b3 : 3 ≤ b) (be : b < en) (u : en ≤ n+1) (hd : t.headD 0 ≤ pt g (en-1)) (hs : ∀ i, 1 ≤ i → t.getD i 0 ≠ 3) (l1 : 1 ≤ l)
    (cp : copied (tape g (n+1)) = some Q) : Q.getLast? ≠ some ([0,1,2,3,c,d],3) := by
  intro q
  rw [tape_succ,e,copied_concat (by rw [tape_length]; omega)] at cp
  unfold copiedWith at cp
  split at cp
  · cases cp
  rw [e1,e2,← e,← tape_succ,block_eq (by omega) u] at cp
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp cp
  have len := optMap_size hr
  rw [List.length_map,List.length_range] at len
  have ne : r ≠ [] := fun z => by rw [z] at len; simp at len; omega
  rw [List.getLast?_append_of_ne_nil _ ne,List.getLast?_eq_getElem?,len] at q
  have src : ((List.range (en-b)).map fun i => row g (b+i))[en-b-1]? = some (row g (en-1)) := by
    rw [List.getElem?_map,List.getElem?_range (by omega),Option.map_some,show b+(en-b-1) = en-1 by omega]
  obtain ⟨y,hy,f⟩ := optMap_at hr src
  obtain rfl := Option.some.inj (hy.symm.trans q)
  obtain ⟨w,hw,ew⟩ := Option.map_eq_some_iff.mp f
  obtain ⟨rfl,e3'⟩ := Prod.mk.inj ew
  unfold ap at hw
  split at hw
  · cases hw
  have six := (optMap_size hw).symm
  obtain ⟨y,hy,f⟩ := optMap_at hw (six_row six e3' (G _ (by omega) (by omega)))
  obtain rfl : (3:ℕ) = y := Option.some.inj hy
  unfold apEntry at f
  split at f
  · cases f
  split at f
  · omega
  split at f
  · split at f
    · exact hs _ (by omega) (Option.some.inj f)
    · cases f
  · have := Option.some.inj f; rw [e3] at this; omega

/-- **The result of a transient step does not end with the pointer to row 3.** -/
theorem copy_last {Q : Pat} (n2 : 2 ≤ n) (G : Good g (n+1+1)) (tr : Raw.case (tape g (n+1)) = .M) (e : TrackA.Raw.M (tape g (n+1)) = some Q) :
    Q.getLast? ≠ some ([0,1,2,3,c,d],3) := by
  have L := G (n+1) (by omega) (by omega)
  have G' : Good g (n+1) := G.mono (by omega)
  have ge : ∀ b, 3 ≤ b → b < n+1 → Nfs (g b) → 3 ≤ pt g b := fun b u v w => nfs_ge G' w (by omega) v
  have lt : ∀ b, 3 ≤ b → b < n+1 → pt g b < b := fun b u v => pt_lt (G' b (by omega) v) (by omega)
  have key : ∀ t, 3 ≤ t → t < n+1 → Key g t → Over g t (n+1) → 3 ≤ pt g (pt g t) ∧ pt g (pt g t) < pt g t ∧ pt g t < t ∧ pt g (pt g t) ≤ pt g (t-1) := by
    rintro t a b ⟨y,k,_⟩ o
    obtain ⟨y1,y2,y3,o',_⟩ := (law_K k).mp (G t (by omega) (by omega))
    rw [pt_K k]
    refine ⟨ge y y1 (by omega) y3,lt y y1 (by omega),y2,?_⟩
    rcases (show y ≤ t-1 by omega).eq_or_lt with h|h
    · rw [← h]
    · exact (lt y y1 (by omega)).le.trans (o' _ h (by omega))
  have last : (tape g (n+1)).getLast? = some (row g (n+1)) := by rw [tape_succ,List.getLast?_concat]
  have knd : Raw.kind (tape g (n+1)) = .M := by
    unfold Raw.case at tr
    split at tr
    · cases tr
    split at tr
    · cases tr
    · exact tr
  unfold kind at knd
  rw [if_neg (by rw [tape_length]; omega),last] at knd
  cases k : g (n+1) with
  | B => have := (law_B k).mp L; omega
  | R => rw [row_R k] at knd; simp at knd
  | N a => rw [row_N k] at knd; simp at knd
  | K b =>
    obtain ⟨b3,bn,nf,o,_⟩ := (law_K k).mp L
    by_cases hF : ∃ a, g b = F a
    · obtain ⟨a,f⟩ := hF
      obtain ⟨h,m,v⟩ := step_KFV (by omega) G k f
      obtain rfl := Option.some.inj (m.symm.trans e)
      rw [tape_succ,List.getLast?_concat,row_V v]
      intro q; simp at q
    · obtain ⟨Q',c1,c2⟩ := step_KN (by omega) G k fun a f => hF ⟨a,f⟩
      obtain rfl := Option.some.inj (c2.symm.trans e)
      have h1 := ge b b3 bn nf
      have h2 := lt b b3 bn
      refine copy_last_of (b:=b) (en:=n+1) n2 G (row_K k) rfl rfl rfl (by omega) bn le_rfl ?_ ?_ le_rfl c1
      · show pt g b ≤ pt g (n+1-1)
        rcases (show b ≤ n by omega).eq_or_lt with h|h
        · rw [Nat.add_sub_cancel,h]
        · exact h2.le.trans (o _ h (by omega))
      · rintro (_|_|_|_|i) hi <;> simp <;> omega
  | F z =>
    obtain ⟨Q',c1,c2,_⟩ := step_F (by omega) G k
    obtain rfl := Option.some.inj (c2.symm.trans e)
    obtain ⟨z3,zn,kz,o⟩ := (law_F k).mp L
    obtain ⟨h1,h2,h3,h4⟩ := key z z3 zn kz o
    refine copy_last_of (b:=pt g z) (en:=z) n2 G (row_F k) rfl rfl rfl (by omega) h3 zn.le h4 ?_ (by omega) c1
    rintro (_|_|_|_|_|i) hi <;> simp <;> omega
  | S t z =>
    obtain ⟨Q',c1,c2,_⟩ := step_S (by omega) G k
    obtain rfl := Option.some.inj (c2.symm.trans e)
    obtain ⟨t3,tz,zn,kt,o,_⟩ := (law_S k).mp L
    obtain ⟨h1,h2,h3,h4⟩ := key t t3 (by omega) kt o
    refine copy_last_of (b:=pt g t) (en:=t) n2 G (row_S k) rfl rfl rfl (by omega) h3 (by omega) h4 ?_ (by omega) c1
    rintro (_|_|_|_|_|_|i) hi <;> simp <;> omega
  | V =>
    obtain ⟨Q',c1,c2,_⟩ := step_V (by omega) G k
    obtain rfl := Option.some.inj (c2.symm.trans e)
    obtain ⟨v1,t,_,v3⟩ := (law_V k).mp L
    obtain ⟨t3,tz,kt,o⟩ := (law_F v3).mp (G _ (by omega) (by omega))
    have p1 : pt g (n+1-2) = t := pt_F v3
    obtain ⟨y,ky,_⟩ := id kt
    obtain ⟨y1,y2,y3,o',_⟩ := (law_K ky).mp (G t (by omega) (by omega))
    have p2 : pt g t = y := pt_K ky
    have h1 := ge y y1 (by omega) y3
    have h2 := lt y y1 (by omega)
    refine copy_last_of (b:=pt g (n+1-2)) (en:=n+1-2) n2 G (row_V k) rfl rfl rfl (by omega) (by omega) (by omega) ?_ ?_ (by omega) c1
    · show pt g (pt g (pt g (n+1-2))) ≤ pt g (n+1-2-1)
      rw [p1,p2]
      rcases (show t ≤ n+1-2-1 by omega).eq_or_lt with h|h
      · rw [← h,p2]; exact h2.le
      · have := o _ h (by omega); omega
    · have v4 : 4 ≤ n+1-2 := by omega
      show ∀ i, 1 ≤ i → [pt g (pt g (pt g (n+1-2))),pt g (pt g (n+1-2)),pt g (n+1-2),n+1-2,n+1-1,n+1,n+1+1].getD i 0 ≠ 3
      rw [p1,p2,Nat.add_sub_cancel]
      generalize n+1-2 = z at v4
      rintro (_|_|_|_|_|_|_|i) hi <;> simp <;> omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.copy_last
