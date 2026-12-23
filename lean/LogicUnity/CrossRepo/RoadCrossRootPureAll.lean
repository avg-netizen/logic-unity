import LogicUnity.CrossRepo.RoadCrossRootPureFam

/-!
# CROSS-ROOT: `hi` is needed with every number

`famT N`: an open row over the seed with `N+2` closings and a row to the last start. `hi_each`: every described tree with its rows has a
`hi` with number `N` in its last word. `hi_numbers`: no set of numbers except all of them is enough.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
open BOGainMultiplication (stub)
variable {D H : Desc} {c d : Cnf} {k k' : SKey} {e : Wd} {s : Sp} {T U V S S' : Pat} {j m n p i N : ℕ}

/-- The kernel compares both sides. -/
local elab "krfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  match t.eq? with
  | some (_,a,_) => g.assign (← Lean.Meta.mkEqRefl a); Lean.Elab.Tactic.replaceMainGoal []
  | none => throwError "not an equation"

/-! ## The trees -/

/-- `N+1` lower steps and the last step. -/
def tailW : ℕ → Wd
  | 0 => inW
  | n+1 => .cat (.one lowS1) (tailW n)
def famW (N : ℕ) : Wd := .cat (.one topS) (tailW N)
def famT (N : ℕ) : Tr := .row .opn sd topS (.cat (.one .eps) (.hi topS (famW N) N))

theorem tailW_wide : ∀ N, (tailW N).wide = N+1
  | 0 => rfl
  | n+1 => by rw [tailW,Wd.wide,tailW_wide n]
theorem famW_wide (N : ℕ) : (famW N).wide = N+2 := by rw [famW,Wd.wide,tailW_wide]

/-- The key of `topS` with what is computed of it. -/
theorem top_key : ∃ k, topS.key = some (some k) ∧ (Wd.one lowS1).inc (pureD .seed) (some k) = some [] ∧
    inW.inc (pureD .seed) (some k) = some [] ∧ (Wd.one topS).inc (pureD .seed) (some k) = some [(none,0)] ∧
    (Wd.one .eps).inc (pureD .seed) (some k) = some [] ∧ fineB k.1 k.2.1 = true ∧ fineB k.1 k.2.2 = true ∧
      sameS (some k) (some k) = true := by
  have a : topS.key.isSome = true := by decide +kernel
  have b : (topS.key.map Option.isSome) = some true := by decide +kernel
  have c1 : (topS.key.bind fun k => (Wd.one lowS1).inc (pureD .seed) k) = some [] := by krfl
  have c2 : (topS.key.bind fun k => inW.inc (pureD .seed) k) = some [] := by krfl
  have c3 : (topS.key.bind fun k => (Wd.one topS).inc (pureD .seed) k) = some [(none,0)] := by krfl
  have c4 : (topS.key.bind fun k => (Wd.one .eps).inc (pureD .seed) k) = some [] := by krfl
  have c5 : (topS.key.map fun k => match k with | none => false | some k => fineB k.1 k.2.1) = some true := by
    decide +kernel
  have c6 : (topS.key.map fun k => match k with | none => false | some k => fineB k.1 k.2.2) = some true := by
    decide +kernel
  have c7 : (topS.key.map fun k => sameS k k) = some true := by decide +kernel
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp a
  rw [hk] at b c1 c2 c3 c4 c5 c6 c7
  cases k with
  | none => cases b
  | some k =>
    exact ⟨k,hk,c1,c2,c3,c4,Option.some.inj c5,Option.some.inj c6,Option.some.inj c7⟩

theorem towN_pos (N : ℕ) : (0:NONote) < towN N := by
  rw [← not_le]
  intro h
  have a : (towN N).repr ≤ (0:NONote).repr := h
  rw [towN_repr,zero_repr] at a
  cases N with
  | zero => exact absurd a (not_le.mpr (opow_pos _ omega0_pos))
  | succ n => rw [twr_pow] at a; exact absurd a (not_le.mpr (opow_pos _ omega0_pos))

theorem famT_idx (N : ℕ) : IsIdx (famT N).desc = true := by
  obtain ⟨k,hk,a,b,c,z,f1,f2,ss⟩ := top_key
  have t : ∀ n, (tailW n).inc (pureD .seed) (some k) = some [] := fun n => by
    induction n with
    | zero => exact b
    | succ n ih => rw [tailW,Wd.inc,a,Option.bind_some,ih]; rfl
  have w : (famW N).inc (pureD .seed) (some k) = some [(none,0)] := by
    rw [famW,Wd.inc,c,Option.bind_some,t]; rfl
  have tp := towN_pos N
  have h : (Wd.hi topS (famW N) N).inc (pureD .seed) (some k) = some [(none,towN N)] := by
    rw [Wd.inc,hk,Option.bind_some,w,Option.bind_some,if_neg (by simp [famW_wide]),absorbS_same (topS.jumps hk).1,
      one_mul_pow tp.ne']
  rw [famT,Tr.desc,sd_desc,Option.bind_some,hk,Option.bind_some,Wd.inc,z,Option.bind_some,h,Option.map_some,Option.bind_some,
    if_neg (by rw [Wd.fin,Wd.fin,hk]; simp [ss])]
  change IsIdx (finish .opn k.1 k.2.1 k.2.2 (pureD .seed) [(none,towN N)]) = true
  rw [finish,opAmt,if_pos (by simp [tp]),Option.bind_some,f1,f2,if_pos (by rfl)]
  rfl

theorem famT_desc (N : ℕ) : (famT N).desc.isSome = true := by
  have h := famT_idx N
  cases q : (famT N).desc with
  | none => rw [q] at h; cases h
  | some _ => rfl

/-! ## The rows -/

theorem low_seg : Segment lowS1.step := by
  have a : lowS1.key.isSome = true := by decide +kernel
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp a
  exact (lowS1.jumps hk).2.toSegment
theorem ins_seg : Segment ins1.step := (ins1.jumps ins1_key).2.toSegment

theorem low_len (h : 4 < j) : (lowS1.step j).length = 39 := by
  rw [seg_len low_seg (show 4 < 5 by omega) h]; decide +kernel
theorem ins_len (h : 4 < j) : (ins1.step j).length = 22 := by
  rw [seg_len ins_seg (show 4 < 5 by omega) h]; decide +kernel

theorem tail_len : ∀ (N : ℕ) {j : ℕ}, 4 < j → ((tailW N).den j).length = 61+39*N
  | 0, j, h => by rw [tailW,inW,Wd.den,two,Wd.den,Wd.den,List.length_append,low_len h,ins_len (by omega)]
  | n+1, j, h => by rw [tailW,Wd.den,two,Wd.den,List.length_append,low_len h,tail_len n (by omega)]; omega

theorem tail_stA : ∀ (N : ℕ) {i j : ℕ}, 4 < j → i ≤ N+1 → stA (tailW N).parts i j = j+39*i
  | _, 0, _, _, _ => rfl
  | 0, i+1, j, h, l => by
    obtain rfl : i = 0 := by omega
    rw [tailW,inW,stA_cons (Wd.cat _ _).parts,Wd.parts,Wd.den,low_len h,stA]
  | n+1, i+1, j, h, l => by
    rw [tailW,stA_cons (Wd.cat _ _).parts,parts_cat,Wd.parts,Wd.den,low_len h,tail_stA n (by omega) (by omega)]; omega

theorem tail_block : ∀ (N : ℕ) {m : ℕ}, 0 < m → Stand T m ((tailW N).den (m+4)) →
    (∀ x ≤ N, Stand T (m+39*x) (lowS1.step (m+39*x+4))) ∧ Stand T (m+39*N) (inW.den (m+39*N+4)) ∧
      Stand T (m+39*(N+1)) (ins1.step (m+39*(N+1)+4))
  | 0, m, g, a => by
    refine ⟨fun x l => ?_,a,?_⟩
    · obtain rfl : x = 0 := by omega
      rw [tailW,inW,Wd.den,two,Wd.den,Wd.den] at a
      exact a.left
    · rw [tailW,inW,Wd.den,two,Wd.den,Wd.den] at a
      have b := a.right
      rw [low_len (by omega)] at b
      rw [show m+39*(0+1)+4 = m+4+39 by omega]; exact b
  | n+1, m, g, a => by
    rw [tailW,Wd.den,two,Wd.den] at a
    have b := a.right
    rw [low_len (by omega),show m+4+39 = m+39+4 by omega] at b
    obtain ⟨p,q,r⟩ := tail_block n (by omega) b
    refine ⟨fun x l => ?_,by rw [show m+39*(n+1) = m+39+39*n by omega]; exact q,by
      rw [show m+39*(n+1+1) = m+39+39*(n+1) by omega]; exact r⟩
    cases x with
    | zero => exact a.left
    | succ x => rw [show m+39*(x+1) = m+39+39*x by omega]; exact p x (by omega)

/-- The rows before the lower steps. -/
def headP : Pat := factorRows ++ (epsStep 9 ++ topS.step 11)
theorem headP_len : headP.length = 75 := by decide +kernel

theorem famW_den (N : ℕ) : (famW N).den 11 = topS.step 11 ++ (tailW N).den 79 := by
  have l : (topS.step 11).length = 68 := by decide +kernel
  rw [famW,Wd.den,two,Wd.den,l]
theorem famW_len (N : ℕ) : ((famW N).den 11).length = 129+39*N := by
  have l : (topS.step 11).length = 68 := by decide +kernel
  rw [famW_den,List.length_append,l,tail_len N (by omega)]; omega
theorem famW_stA (l : i ≤ N+1) : stA (famW N).parts (i+1) 11 = 79+39*i := by
  have l' : (topS.step 11).length = 68 := by decide +kernel
  rw [famW,stA_cons (Wd.cat _ _).parts,parts_cat,Wd.parts,Wd.den,l',tail_stA N (by omega) l]

theorem famT_rows (N : ℕ) : (famT N).rows = headP ++ ((tailW N).den 79 ++
    (zr (flA (famW N).parts (N+1) 11).reverse (140+39*N) ++ [nodeRow (118+39*N) (142+40*N)])) := by
  have s9 : slot sd.rows = 9 := by decide +kernel
  have e2 : (epsStep 9).length = 2 := rfl
  rw [famT,Tr.rows,opRows,s9,Wd.den,two,Wd.den,Sp.step,e2,Wd.hi_den (by rw [famW_wide]),famW_len,famW_den,famW_stA le_rfl,headP,
    show 11+(129+39*N) = 140+39*N by omega,show 140+39*N+(N+2) = 142+40*N by omega,show 79+39*(N+1) = 118+39*N by omega]
  simp only [List.append_assoc]
  rfl

theorem row_left {A B : Pat} (h : i < A.length) : rowAt (A ++ B) i = rowAt A i := by
  rw [rowAt,rowAt,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem headP_st : ∀ i < 75, OpenRow (rowAt headP i) → i = 1 ∨ i = 5 ∨ i = 7 := by decide +kernel
theorem ins_refs : ∀ t < 22, 0 < t → ∃ y ∈ (rowAt (ins1.step 118) t).1, 118 ≤ y ∧ y < 118+t := by decide +kernel
theorem ins_end : rowAt (ins1.step 118) 21 = nodeRow 137 139 := by decide +kernel

theorem fam_all (N : ℕ) : Fam (famT N).rows N := by
  have R := famT_rows N
  generalize (famT N).rows = T at R
  have hl := headP_len
  have tl := tail_len N (show 4 < 79 by omega)
  have A : Stand T 75 (headP.drop 75 ++ ((tailW N).den 79 ++
      (zr (flA (famW N).parts (N+1) 11).reverse (140+39*N) ++ [nodeRow (118+39*N) (142+40*N)]))) :=
    Stand.all (by rw [R,List.drop_append_of_le_length (by omega)])
  rw [show headP.drop 75 = [] from List.drop_eq_nil_of_le (by omega),List.nil_append] at A
  obtain ⟨B1,B2,B3⟩ := tail_block N (by omega) A.left
  have Z := A.right
  rw [tl,show 75+(61+39*N) = 136+39*N by omega] at Z
  have cl0 : ∀ x ≤ N+1, rowAt T (136+39*N+x) = nodeRow (stA (famW N).parts (N+1-x) 11) (140+39*N+x) := fun x hx =>
    zr_row Z.left hx
  have cl : ∀ x ≤ N, rowAt T (136+39*N+x) = nodeRow (79+39*(N-x)) (140+39*N+x) := fun x hx => by
    rw [cl0 x (by omega),show N+1-x = N-x+1 by omega,famW_stA (by omega)]
  have cp : rowAt T (137+40*N) = nodeRow 11 (141+40*N) := by
    have r := cl0 (N+1) le_rfl
    rw [Nat.sub_self,stA,show 136+39*N+(N+1) = 137+40*N by omega,show 140+39*N+(N+1) = 141+40*N by omega] at r
    exact r
  have la : rowAt T (138+40*N) = nodeRow (118+39*N) (142+40*N) := by
    have r := Z.right.node
    rw [zr_len,List.length_reverse,flA_length,show 136+39*N+(N+1+1) = 138+40*N by omega] at r
    exact r
  have len : T.length = 138+40*N+1 := by
    rw [R]
    simp only [List.length_append,List.length_singleton,zr_len,List.length_reverse,flA_length,hl,tl]
    omega
  have Bl := fun x hx => (B1 x hx)
  have hd : ∀ i < 75, rowAt T i = rowAt headP i := fun i h => by rw [R,row_left (by omega)]
  have tk : ∀ i ≤ 75, T.take i = headP.take i := fun i h => by rw [R,List.take_append_of_le_length (by omega)]
  have sh1 : ins1.step (118+39*N) = liftAt 118 (39*N) (ins1.step 118) :=
    (ins_seg.shift 118 (by omega) 118 (by omega) le_rfl (39*N)).symm
  have B3' : Stand T (114+39*N) (ins1.step (118+39*N)) := by
    have := B3
    rw [show 75+39*(N+1) = 114+39*N by omega,show 114+39*N+4 = 118+39*N by omega] at this
    exact this
  have li := ins_len (show 4 < 118+39*N by omega)
  have row3 : ∀ t < 22, rowAt T (114+39*N+t) = mapRow (sh 118 (39*N)) (rowAt (ins1.step 118) t) := fun t ht => by
    have g := B3'.get (i:=t) (by omega)
    rw [← g]
    simp only [sh1,liftAt,List.getElem_map]
    congr 1
    rw [rowAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [ins_len (by omega)]; exact ht)]; rfl
  have st : ∀ i < 139+40*N, OpenRow (rowAt T i) → i = 1 ∨ i = 5 ∨ i = 7 ∨ ∃ x ≤ N+1, i = 75+39*x := by
    intro i hi q
    by_cases a : i < 75
    · rw [hd i a] at q
      rcases headP_st i a q with h|h|h <;> simp [h]
    by_cases b : i < 114+39*N
    · refine .inr (.inr (.inr ⟨(i-75)/39,by omega,?_⟩))
      by_contra z
      exact single_st lowS1.single (by omega) (B1 ((i-75)/39) (by omega)) (i:=i) (by omega)
        (by rw [low_len (by omega)]; omega) q
    by_cases b' : i < 136+39*N
    · refine .inr (.inr (.inr ⟨N+1,le_rfl,?_⟩))
      by_contra z
      exact single_st ins1.single (by omega) (m:=114+39*N) (by
        rw [show 114+39*N+4 = 118+39*N by omega]; exact B3') (i:=i) (by omega) (by rw [ins_len (by omega)]; omega) q
    exfalso
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b')
    rcases (by omega : x ≤ N ∨ x = N+1 ∨ x = N+2) with h|h|h
    · rw [cl x h] at q; exact node_st (by omega) (by omega) q
    · rw [h,show 136+39*N+(N+1) = 137+40*N by omega,cp] at q; exact node_st (by omega) (by omega) q
    · rw [h,show 136+39*N+(N+2) = 138+40*N by omega,la] at q; exact node_st (by omega) (by omega) q
  have bad : ∀ m, 11 ≤ m → m < 114+39*N+1 → Bad T (138+40*N) m := fun m h h' =>
    ⟨137+40*N,by omega,by omega,11,by rw [cp]; exact node_has _ _ (by omega),by omega,by omega⟩
  refine ⟨⟨len,by rw [show 138+40*N+4 = 142+40*N by omega]; exact la,⟨by omega,by omega⟩,?_,?_,?_,?_,?_,?_⟩,st,?_,?_,cl,cp,?_,?_,?_⟩
  · rw [tk 1 (by omega)]; decide +kernel
  · rw [tk 5 (by omega)]; decide +kernel
  · rw [tk 7 (by omega)]; decide +kernel
  · rw [hd 7 (by omega)]; decide +kernel
  · intro m hm q
    rcases st m (by omega) q with h|h|h|⟨x,hx,h⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr (bad m (by omega) (by omega))
  · exact .inr (bad _ (by omega) (by omega))
  · obtain ⟨R',e⟩ := ins_seg.head (118+39*N) (by omega)
    have g := B3'.get (i:=0) (by omega)
    simp only [e,List.getElem_cons_zero,Nat.add_zero] at g
    rw [← g]; exact ⟨by simp [stub],rfl⟩
  · have r := row3 21 (by omega)
    rw [ins_end,show 114+39*N+21 = 135+39*N by omega] at r
    rw [r]
    simp only [mapRow,nodeRow]
    rw [if_neg (by omega),if_neg (by omega)]
    simp only [List.map_cons,List.map_nil,sh]
    refine Prod.ext ?_ rfl
    simp only [List.cons.injEq,and_true]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> (split_ifs <;> omega)
  · intro i h1 h2 y hy
    by_cases b : i < 114+39*N
    · have := seg_ref low_seg (by omega) ((B1 N le_rfl).mem (i:=i) (by omega) (by rw [low_len (by omega)]; omega)) hy
      omega
    · have := seg_ref ins_seg (by omega) (B3'.mem (i:=i) (by omega) (by omega)) hy
      omega
  · intro q h1 h2
    obtain ⟨y,hy,a,b⟩ := ins_refs (q-(114+39*N)) (by omega) (by omega)
    refine ⟨sh 118 (39*N) y,?_,?_⟩
    · have r := row3 (q-(114+39*N)) (by omega)
      rw [show 114+39*N+(q-(114+39*N)) = q by omega] at r
      rw [r]; exact List.mem_map_of_mem hy
    · unfold sh; split_ifs <;> omega
  · rw [show 75+39*N+4 = 79+39*N by omega] at B2
    have l : (inW.den (79+39*N)).length = 61 := tail_len 0 (by omega)
    rw [List.drop_take,show 136+39*N-(75+39*N) = (inW.den (79+39*N)).length by omega]
    exact List.prefix_iff_eq_take.mp B2

/-! ## Every number is needed -/

/-- **`hi` with number `N` is needed for every `N`**: every described tree with the rows of `famT N` has in its last word a `hi` with
number `N` (`nst` counts as number zero). The parts, letters and the base are arbitrary. -/
theorem hi_each (N : ℕ) (t : Tr) (r : t.rows = (famT N).rows) (d : t.desc.isSome = true) :
    ∃ w, t.word = some w ∧ ¬ w.HiNe N := by
  have F := fam_all N
  obtain ⟨w,hw,q,V,M,s,k,c,_,_,hc,_,b⟩ := tape_row F.τ (famT_idx N) rfl t d r
  refine ⟨w,hw,fun no => ?_⟩
  rcases b with rfl|b
  · refine part_false (fam_word F w (m:=5) no hc (by omega) (by omega) (Stand.all q) ?_)
    have l := congrArg List.length q
    rw [List.length_drop,F.τ.len] at l
    change 136+39*N < 5+(w.den 9).length
    omega
  · exact fam_shut F b hc q

/-- All numbers of `hi` in the word are in `Q`; `nst` counts as number zero. -/
def Wd.HiIn (Q : ℕ → Prop) : Wd → Prop
  | .cat a b => a.HiIn Q ∧ b.HiIn Q
  | .cap _ a => a.HiIn Q
  | .inn _ a => a.HiIn Q
  | .ptr _ a b => a.HiIn Q ∧ b.HiIn Q
  | .ovr _ a _ _ => a.HiIn Q
  | .nst _ a b c => Q 0 ∧ a.HiIn Q ∧ b.HiIn Q ∧ c.HiIn Q
  | .hi _ w M => Q M ∧ w.HiIn Q
  | .mk _ w _ _ => w.HiIn Q
  | _ => True

theorem Wd.hiNe_of {Q : ℕ → Prop} (h : ¬ Q N) : ∀ e : Wd, e.HiIn Q → e.HiNe N
  | .cat a b, q => ⟨trivial,a.hiNe_of h q.1,b.hiNe_of h q.2⟩
  | .cap _ a, q => ⟨trivial,a.hiNe_of h q⟩
  | .inn _ a, q => ⟨trivial,a.hiNe_of h q⟩
  | .ptr _ a b, q => ⟨trivial,a.hiNe_of h q.1,b.hiNe_of h q.2⟩
  | .ovr _ a _ _, q => ⟨trivial,a.hiNe_of h q⟩
  | .nst _ a b c, q => ⟨fun z => h (z ▸ q.1),a.hiNe_of h q.2.1,b.hiNe_of h q.2.2.1,c.hiNe_of h q.2.2.2⟩
  | .hi _ w _, q => ⟨fun z => h (z ▸ q.1),w.hiNe_of h q.2⟩
  | .mk _ w _ _, q => ⟨trivial,w.hiNe_of h q⟩
  | .one _, _ => trivial
  | .put _ _, _ => trivial
  | .sm _ _ _, _ => trivial

/-- **No set of numbers is enough except the set of all numbers.** -/
theorem hi_numbers (Q : ℕ → Prop) (h : ∀ t : Tr, t.desc.isSome = true →
    ∃ t' : Tr, t'.rows = t.rows ∧ t'.desc.isSome = true ∧ ∀ w, t'.word = some w → w.HiIn Q) (N : ℕ) : Q N := by
  by_contra no
  obtain ⟨t',r,d,q⟩ := h _ (famT_desc N)
  obtain ⟨w,hw,ne⟩ := hi_each N t' r d
  exact ne (w.hiNe_of no (q w hw))

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
