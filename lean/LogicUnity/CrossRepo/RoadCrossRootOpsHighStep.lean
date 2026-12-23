import LogicUnity.CrossRepo.RoadCrossRootOpsHighLaw
import LogicUnity.CrossRepo.RoadCrossRootOpsNestEmb
/-!
# CROSS-ROOT: the steps keep the law of the jumped rows

* `Lw g n`: `Good` and `JL` for the rows up to `n`.
* **`Lw.step`**, **`Lw.reach`**; `root_lw`: the chain bases. **`cone_lw`**: every tape of a chain cone is `tape g n` with `Lw g n`. No bound for the rank.
* `Dn h m g n`: the order of the tapes by rows: at the first difference the depth is smaller, or equal with a smaller kind and level. **`Lw.reach`**: every tape that is reached comes before.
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
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
variable {g h : ℕ → Kd} {k k' : Kd} {n m a b c d p q r s t y z x l i j u v st en : ℕ} {P Q : Pat}

/-- **The laws of all tapes of the chain cones.** -/
structure Lw (g : ℕ → Kd) (n : ℕ) : Prop where
  good : Good g (n+1)
  jl : JL g n
theorem Lw.pre (T : Lw g n) (l : m ≤ n) : Lw g m := ⟨T.good.mono (by omega),T.jl.pre l⟩

/-- A round of rule 4, with the law. -/
theorem round_lw (T : Lw g n) (W : Wide g a (n+1)) (Wj : JW g a n) (p : 3 ≤ a) (l : a < n+1) :
    ∃ h m, Estep a (tape g n) = some (tape h m) ∧ Lw h m ∧ Wide h a (m+1) ∧ JW h a m ∧ a < m+1 ∧ (∀ i ≤ n, h i = g i) ∧ n < m ∧ h (n+1) = g a := by
  have G := T.good
  let h : ℕ → Kd := fun i => if i < n+1 then g i else (g (i-(n+1-a))).up a (n+1-a)
  have C : Round g h a (n+1) (n+1-a) := ⟨p,l,by omega,fun i c => if_pos c,fun i u v => by
    show (if _ then _ else _) = _
    rw [if_neg (by omega),Nat.add_sub_cancel],W⟩
  have JJ := T.jl.round G C Wj
  refine ⟨h,n+(n+1-a),?_,⟨by simpa [Nat.add_right_comm] using open_good G C,JJ.1⟩,
    by simpa [Nat.add_right_comm] using round_wide G C,JJ.2,by omega,fun i l => C.old i (by omega),by omega,by
      have := round_same G C (m:=a) rfl le_rfl l
      rwa [show a+(n+1-a) = n+1 by omega] at this⟩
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
theorem rounds_lw : ∀ (k : ℕ) {g : ℕ → Kd} {n : ℕ}, Lw g n → Wide g a (n+1) → JW g a n → 3 ≤ a →
    a < n+1 → ∀ {Q}, Eiter a k (tape g n) = some Q → ∃ h m, Q = tape h m ∧ Lw h m ∧ (∀ i ≤ n, h i = g i) ∧ (m = n ∨ n < m ∧ h (n+1) = g a)
  | 0,_,_,G,_,_,_,_,_,e => by obtain rfl := Option.some.inj e; exact ⟨_,_,rfl,G,fun _ _ => rfl,.inl rfl⟩
  | k+1,_,_,G,W,Wj,p,l,_,e => by
    obtain ⟨h,m,e1,G',W',Wj',l',o,nm,w⟩ := round_lw G W Wj p l
    rw [Eiter,e1,Option.bind_some] at e
    obtain ⟨h',m',e2,G2,o2,H⟩ := rounds_lw k G' W' Wj' p l' e
    refine ⟨h',m',e2,G2,fun i l => (o2 i (by omega)).trans (o i l),.inr ⟨by omega,(o2 _ (by omega)).trans w⟩⟩

/-- The copy at a row `F z`, `S t z` or `K b`. -/
theorem Lw.glue (T : Lw g (n+1)) (s3 : 3 ≤ st) (se : st < en) (el : en ≤ n+1) (o : ∀ i, st < i → i < en → st ≤ pt g i)
    (H : Good (glue g st (n+1-st) (n+1) k') (n+(en-st)+1))
    (hf : ∀ a, thru k' = some a → 1 ≤ a ∧ a ≤ n ∧ ∀ r, a < r → r ≤ n → a ≤ pt g r ∨ Jp g a r)
    (hk : ∀ y, g st = K y → ∃ y, k' = K y) : Lw (glue g st (n+1-st) (n+1) k') (n+(en-st)) :=
  ⟨H,(T.jl.pre (by omega)).cop (T.good.mono (by omega))
    ⟨s3,se,by omega,by omega,fun i l => glue_old (by omega),fun i a _ => glue_new (by omega) a,o⟩
    (fun a e => hf a (by rwa [glue_at] at e)) fun y e => by rw [glue_at]; exact hk y e⟩

/-- The first `m` rows of `h` come before the first `n` rows of `g`: at the first difference `k`, row `k` of `h` is missing, or it has smaller depth, or the same depth and a smaller kind and level. -/
def Dn (h : ℕ → Kd) (m : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop :=
  ∃ k, 3 ≤ k ∧ k ≤ n ∧ (∀ i < k, h i = g i) ∧ (m < k ∨ k ≤ m ∧ (dep h k < dep g k ∨ dep h k = dep g k ∧ ¬ kle (kno g k) (kno h k)))
theorem Dn.trans {g h f : ℕ → Kd} (G : Good g (n+1)) (G' : Good h (m+1)) (A : Dn f l h m) (B : Dn h m g n) : Dn f l g n := by
  obtain ⟨k,k3,km,E,H⟩ := A
  obtain ⟨k',k3',kn,E',H'⟩ := B
  rcases Nat.lt_trichotomy k k' with c|rfl|c
  · refine ⟨k,k3,by omega,fun i l => (E i l).trans (E' i (by omega)),H.imp_right fun ⟨a,b⟩ => ⟨a,?_⟩⟩
    have o : ∀ i ≤ k, h i = g i := fun i l => E' i (by omega)
    rwa [dep_old o k le_rfl,(kno_congr (G.mono (show k+1 ≤ n+1 by omega)) (fun i _ l => o i l) (by omega) le_rfl).1] at b
  · refine ⟨k,k3,kn,fun i l => (E i l).trans (E' i l),?_⟩
    rcases H with H|⟨a,H⟩
    · exact .inl H
    rcases H' with H'|⟨a',H'⟩
    · omega
    refine .inr ⟨a,?_⟩
    unfold kle at *; omega
  · refine ⟨k',k3',kn,fun i l => (E i (by omega)).trans (E' i l),?_⟩
    rcases H' with H'|⟨a',H'⟩
    · omega
    have o : ∀ i ≤ k', f i = h i := fun i l => E i (by omega)
    refine (Nat.lt_or_ge l k').imp_right fun a => ⟨a,?_⟩
    rwa [dep_old o k' le_rfl,(kno_congr (G'.mono (show k'+1 ≤ m+1 by omega)) (fun i _ l => o i l) (by omega) le_rfl).1]
/-- The new row stands lower than row `n+1`. -/
theorem Dn.last {h g : ℕ → Kd} (n2 : 2 ≤ n) (E : ∀ i ≤ n, h i = g i) (p : pt h (n+1) = pt g (n+1)) (l : pt g (n+1) < n+1) (v : ¬ kle (kno g (n+1)) (kno h (n+1))) : Dn h m g (n+1) := by
  refine ⟨n+1,by omega,le_rfl,fun i l => E i (by omega),?_⟩
  rcases Nat.lt_or_ge m (n+1) with c|c
  · exact .inl c
  · exact .inr ⟨c,.inr ⟨by rw [dep_succ (p.trans_lt l),dep_succ l,p,dep_old E _ (by omega)],v⟩⟩
theorem kno_N (e : g i = N a) : kno g i = (0,1) := by unfold kno; rw [e]
theorem kno_K (e : g i = K a) : kno g i = (1,0) := by unfold kno; rw [e]
theorem kno_F (e : g i = F a) : kno g i = (1,0) := by unfold kno; rw [e]
theorem kno_V (e : g i = V) : kno g i = (2,0) := by unfold kno; rw [e]
theorem kno_S (e : g i = S t a) : kno g i = (0,lvl g t+1) := by unfold kno; rw [e]
/-- A row `K` or `F` becomes a row `N` or `S`. -/
theorem Dn.top {h g : ℕ → Kd} (n2 : 2 ≤ n) (E : ∀ i ≤ n, h i = g i) (H : h (n+1) = N z ∨ ∃ s, h (n+1) = S s z) (p : pt g (n+1) = z) (l : z < n+1) (t : (kno g (n+1)).1 = 1) : Dn h m g (n+1) := by
  rcases H with H|⟨s,H⟩
  · exact .last n2 E ((pt_N H).trans p.symm) (by omega) (by rw [kno_N H]; unfold kle; omega)
  · exact .last n2 E ((pt_S H).trans p.symm) (by omega) (by rw [kno_S H]; unfold kle; omega)
/-- **All steps keep the laws**, and the result comes before. -/
theorem Lw.step (T : Lw g n) (two' : 2 ≤ n) (e : rawStep (tape g n) j = some Q) : ∃ h m, Q = tape h m ∧ Lw h m ∧ Dn h m g n := by
  have G := T.good
  rcases Nat.lt_or_ge n 3 with small|big
  · obtain rfl : n = 2 := by omega
    unfold rawStep at e
    rw [show Raw.case (tape g 2) = .zero by unfold Raw.case; rw [if_pos (by simp)]] at e
    cases e
  obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have n2 : 2 ≤ n := by omega
  have L := G (n+1) (by omega) (by omega)
  have dropped : ∀ {Q}, some (tape g (n+1)).dropLast = some Q → ∃ h m, Q = tape h m ∧ Lw h m ∧ Dn h m g (n+1) := fun q => by
    obtain rfl := Option.some.inj q
    exact ⟨g,n,tape_dropLast,T.pre (by omega),n+1,by omega,le_rfl,fun _ _ => rfl,.inl (by omega)⟩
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
  have fin : ∀ {h m}, Goes g n h m → Raw.case (tape g (n+1)) = .M → Lw h m → Dn h m g (n+1) → ∃ h m, Q = tape h m ∧ Lw h m ∧ Dn h m g (n+1) := fun {h m} go c t d => by
    rw [c] at e
    have := ifz e
    rw [go.2.1] at this
    exact ⟨h,m,(Option.some.inj this).symm,t,d⟩
  have kn : ∀ {k' : Kd} (st z : ℕ), ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) → ∀ y, g st = K y → ∃ y, k' = K y := by
    intro k' st z hk y f
    rcases hk with ⟨a,q,_⟩|⟨s,a,q,_⟩
    · rw [q] at f; cases f
    · rw [q] at f; cases f
  cases f : g (n+1) with
  | B => have := (law_B f).mp L; omega
  | R =>
    have : Raw.case (tape g (n+1)) = .successor := by
      rw [ck,tape_succ,row_R f,kind_concat two,if_neg (by simp),if_pos (by simp)]
    rw [this] at e; exact dropped (ifz e)
  | N a =>
    obtain ⟨a3,an,fr⟩ := (law_N f).mp L
    have : Raw.case (tape g (n+1)) = .limit := (case_of_N n2 f).resolve_right cd
    rw [this] at e; dsimp only at e
    rw [tape_succ,row_N f,E_concat] at e
    obtain ⟨h,m,e2,T',o,H⟩ := rounds_lw _ (T.pre (by omega)) fr.wide (fun r x y => by
      rcases T.jl (n+1) a (by omega) le_rfl (by rw [f]; rfl) r x (by omega) with w|w
      · exact .inl w
      · exact .inr (.inl w)) a3 an e
    refine ⟨h,m,e2,T',n+1,by omega,le_rfl,fun i l => o i (by omega),?_⟩
    rcases H with rfl|⟨nm,w⟩
    · exact .inl (by omega)
    · have la := pt_lt (G a (by omega) (by omega)) (by omega)
      have p : pt h (n+1) = pt g a := by
        cases c : g a with
        | B => have := (law_B c).mp (G a (by omega) (by omega)); omega
        | V => exact absurd c fr.notV
        | R => rw [pt_R c,pt_R (w.trans c)]
        | N _ => rw [pt_N c,pt_N (w.trans c)]
        | K _ => rw [pt_K c,pt_K (w.trans c)]
        | F _ => rw [pt_F c,pt_F (w.trans c)]
        | S _ _ => rw [pt_S c,pt_S (w.trans c)]
      refine .inr ⟨by omega,.inl ?_⟩
      rw [dep_succ (g:=g) (n:=n+1) (by rw [pt_N f]; omega),pt_N f,dep_succ (g:=g) (n:=a) la,dep_succ (g:=h) (by omega),p,dep_old o _ (by omega)]
      omega
  | F z =>
    obtain ⟨z3,zn,⟨st,e1,nf⟩,o⟩ := (law_F f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have G' : Good g (n+1) := G.mono (by omega)
    have pt1 : pt g z = st := pt_K e1
    obtain ⟨s3,sz,sf,os,_⟩ := (law_K e1).mp (G z (by omega) (by omega))
    have key : ∀ k', ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) → ∃ h m, Q = tape h m ∧ Lw h m ∧ Dn h m g (n+1) := fun k' hk => by
      have go : Goes g n (Shape.glue g st (n+1-st) (n+1) k') (n+(z-st)) := by
        refine step_FS_at n2 G' e1 nf o zn z3 zn z3 ⟨by simp [e1],fun b f x => ?_,by simp [e1],
          fun i a b => .inl (o i a b)⟩ (fun u T => T) (row_F f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_
        · rw [e1] at f; cases f; exact nf x
        all_goals first | rfl | simp [pt1]
      refine fin go cM (T.glue s3 sz (by omega) os go.2.2 (fun a e => ?_) (kn st z hk))
        (.top n2 (fun i l => glue_old (by omega)) (by rw [glue_at]; exact hk.imp (fun ⟨_,_,q⟩ => q) fun ⟨s,_,_,q⟩ => ⟨s,q⟩) (pt_F f) (by omega) (by rw [kno_F f]))
      obtain rfl : z = a := by rcases hk with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> exact Option.some.inj e
      exact ⟨by omega,by omega,fun r x y => .inl (o r x (by omega))⟩
    rcases nfs_cases sf with ⟨a,q⟩|⟨a,q⟩|⟨s,a,q⟩
    · exact key _ (.inl ⟨a,q,rfl⟩)
    · exact absurd q (nf a)
    · exact key _ (.inr ⟨s,a,q,rfl⟩)
  | S t z =>
    obtain ⟨t3,tz,zn,⟨st,e1,nf⟩,o,Tp,fr⟩ := (law_S f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have G' : Good g (n+1) := G.mono (by omega)
    have pt1 : pt g t = st := pt_K e1
    obtain ⟨s3,sz,sf,os,_⟩ := (law_K e1).mp (G t (by omega) (by omega))
    have key : ∀ k', ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) → ∃ h m, Q = tape h m ∧ Lw h m ∧ Dn h m g (n+1) := fun k' hk => by
      have go : Goes g n (Shape.glue g st (n+1-st) (n+1) k') (n+(t-st)) := by
        refine step_FS_at n2 G' e1 nf o (by omega) t3 zn (by omega) fr (fun u U => Tp.trans U) (row_S f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_ <;>
          first | rfl | simp [pt1]
      refine fin go cM (T.glue s3 sz (by omega) os go.2.2 (fun a e => ?_) (kn st z hk)) ?_
      swap
      · have o : ∀ i ≤ n, Shape.glue g st (n+1-st) (n+1) k' i = g i := fun i l => glue_old (by omega)
        have w : Shape.glue g st (n+1-st) (n+1) k' (n+1) = k' := glue_at
        rcases hk with ⟨a,q,q'⟩|⟨s,a,q,q'⟩
        · refine .last n2 o ((pt_N (w.trans q')).trans (pt_S f).symm) (by rw [pt_S f]; omega) ?_
          have : lvl g t = 1 := by rw [lvl,e1]; dsimp only; rw [q]
          rw [kno_N (w.trans q'),kno_S f,this]; unfold kle; dsimp only; omega
        · refine .last n2 o ((pt_S (w.trans q')).trans (pt_S f).symm) (by rw [pt_S f]; omega) ?_
          have ss := (law_S q).mp (G st (by omega) (by omega))
          have : lvl g t = lvl g s+1 := by rw [lvl,e1]; dsimp only; rw [q]; dsimp only; rw [dif_pos (by omega)]
          rw [kno_S (w.trans q'),kno_S f,this,lvl_congr (n:=n) G' (fun i _ l => o i l) s (by omega) (by omega)]; unfold kle; dsimp only; omega
      obtain rfl : z = a := by rcases hk with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> exact Option.some.inj e
      exact ⟨by omega,by omega,fun r x y => T.jl (n+1) z (by omega) le_rfl (by rw [f]; rfl) r x (by omega)⟩
    rcases nfs_cases sf with ⟨a,q⟩|⟨a,q⟩|⟨s,a,q⟩
    · exact key _ (.inl ⟨a,q,rfl⟩)
    · exact absurd q (nf a)
    · exact key _ (.inr ⟨s,a,q,rfl⟩)
  | K b =>
    obtain ⟨b3,bn,nf,o,ad,_⟩ := (law_K f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have key : ∀ k', (∀ a, g b ≠ F a) → ((∃ a, g b = N a ∧ k' = N b) ∨ ∃ s a, g b = S s a ∧ k' = S s b) → ∃ h m, Q = tape h m ∧ Lw h m ∧ Dn h m g (n+1) := fun k' nF hk => by
      have go := step_K_at n2 G f nF hk
      refine fin go cM (T.glue b3 bn le_rfl o go.2.2 (fun a e => ?_) (kn b b hk))
        (.top n2 (fun i l => glue_old (by omega)) (by rw [glue_at]; exact hk.imp (fun ⟨_,_,q⟩ => q) fun ⟨s,_,_,q⟩ => ⟨s,q⟩) (pt_K f) (by omega) (by rw [kno_K f]))
      obtain rfl : b = a := by rcases hk with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> exact Option.some.inj e
      exact ⟨by omega,by omega,fun r x y => .inl (o r x (by omega))⟩
    rcases nfs_cases nf with ⟨a,q⟩|⟨a,q⟩|⟨s,a,q⟩
    · exact key _ (by simp [q]) (.inl ⟨a,q,rfl⟩)
    · obtain rfl : b = n := by have := ad a q; omega
      have go := step_KF_at n2 G f q
      refine fin go cM ⟨go.2.2,fun i a' i1 il e r x y => ?_⟩
        (.top n2 (fun i l => if_pos (by omega)) (.inr ⟨a,by simp⟩) (pt_K f) (by omega) (by rw [kno_K f]))
      rcases Nat.lt_or_ge i (b+1) with c|c
      · exact JL.congr (h:=fun i => if i < b+1 then g i else if i = b+1 then S a b else V) (T.jl.pre (Nat.le_succ b)) (G.mono (by omega)) (fun i l => if_pos (by omega)) i a' i1 (by omega) e r x y
      · rcases c.eq_or_lt with rfl|c
        · simp [thru] at e; omega
        · obtain rfl : i = b+2 := by omega
          simp [thru] at e
    · exact key _ (by simp [q]) (.inr ⟨s,a,q,rfl⟩)
  | V =>
    obtain ⟨n5,t,es,ef⟩ := (law_V f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have ef : g (n-1) = F t := by rw [← ef]; congr 1
    have go := step_V_at n2 G f ef
    obtain ⟨t3,tn,_,o⟩ := (law_F ef).mp (G (n-1) (by omega) (by omega))
    exact fin go cM (T.glue t3 tn (by omega) o go.2.2 (fun a e => by cases e) fun _ _ => ⟨_,rfl⟩)
      (.last n2 (fun i l => glue_old (by omega)) ((pt_K glue_at).trans (pt_V f).symm) (by rw [pt_V f]; omega) (by rw [kno_V f,kno_K glue_at]; unfold kle; dsimp only; omega))

/-- The chain bases. -/
theorem root_lw (n : ℕ) : Lw rootKd n := by
  refine ⟨fun _ a _ => root_law a,fun i a i1 il e r x y => ?_⟩
  have hh : ∀ k a, a ≤ k → 11 ≤ a → a % 2 = 1 → Hh rootKd 9 a := by
    intro k
    induction k with
    | zero => intro a b c; omega
    | succ k ih =>
      intro a b c d
      by_cases w : a % 6 = 5
      · exact .F (rk_F (by omega) w)
      · exact .S (rk_S (by omega) d w) (ih (a-2) (by omega) (by omega) (by omega))
  rcases Nat.lt_or_ge i 10 with c|c
  · have : ∀ i < 10, ∀ r < i, ∀ a < r, thru (rootKd i) = some a → a ≤ pt rootKd r := by decide
    exact .inl (this i c r y a x e)
  by_cases w : i % 2 = 0
  · rw [rk_even c w] at e; cases e
    exact .inl (rk_pt (by omega))
  by_cases w' : i % 6 = 5
  · rw [rk_F c w'] at e; cases e
  · rw [rk_S c (by omega) w'] at e; cases e
    obtain rfl : r = i-1 := by omega
    exact .inr ⟨9,4,rk_even (by omega) (by omega),rfl,hh _ _ le_rfl (by omega) (by omega)⟩
theorem reach_lw {P Q : Pat} (r : BOPath.Root P) (H : ∃ g n, P = tape g n ∧ Lw g n) (w : Reaches P Q) : ∃ g n, Q = tape g n ∧ Lw g n := by
  refine Relation.ReflTransGen.head_induction_on w H fun {a c} e u ih => ?_
  obtain ⟨j,e⟩ := e
  obtain ⟨g,n,rfl,T⟩ := ih
  have := (r.reached u).valid.base_len
  rw [tape_length] at this
  obtain ⟨h,m,e,T',_⟩ := T.step this e
  exact ⟨h,m,e,T'⟩
/-- **Every tape of a chain cone satisfies the laws.** -/
theorem cone_lw (w : Reaches (family epsStep i) Q) : ∃ g n, Q = tape g n ∧ Lw g n := by
  refine reach_lw (rootAt epsilon_jump i).1 ?_ w
  rw [← famF_eq]; exact ⟨_,_,famF_tape i,root_lw _⟩
/-- **The order of a cone**: a tape that is reached comes before, or is the same. -/
theorem Lw.reach (T : Lw g n) (r : BOPath.Root (tape g n)) (w : Reaches (tape g n) Q) : ∃ h m, Q = tape h m ∧ Lw h m ∧ (h = g ∧ m = n ∨ Dn h m g n) := by
  refine Relation.ReflTransGen.head_induction_on w ⟨g,n,rfl,T,.inl ⟨rfl,rfl⟩⟩ fun {a c} e u ih => ?_
  obtain ⟨j,e⟩ := e
  obtain ⟨h,m,rfl,T',H⟩ := ih
  have := (r.reached u).valid.base_len
  rw [tape_length] at this
  obtain ⟨h',m',e,T2,D⟩ := T'.step this e
  refine ⟨h',m',e,T2,.inr ?_⟩
  rcases H with ⟨rfl,rfl⟩|H
  · exact D
  · exact D.trans T.good T'.good H
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.cone_lw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.Lw.reach
