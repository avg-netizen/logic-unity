import LogicUnity.CrossRepo.RawPairEncoding
import LogicUnity.Lanes.AstraA2.PairMoves

/-! A-R732 words over an arbitrary ranked complete prefix. The prefix is
opaque to all calls until the word has disappeared. As an application,
a base-moving pair that completes a root over any ranked four-entry history. -/
namespace LogicUnity.Lanes.AstraA7

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep
open LogicUnity.CrossRepo.RawMacroLeaves RawTransientClosure RawAffineTransient
open LogicUnity.CrossRepo.RawCallOrder (rawStep)
open LogicUnity.CrossRepo.RawPairWords RawPairEncoding

def Local (c : ℕ) (w : Word) : Prop := ∀ l ∈ w, ∀ x ∈ names l, c ≤ x

private theorem locAppend {c : ℕ} {u v : Word} :
    Local c (u++v) ↔ Local c u ∧ Local c v := by
  simp [Local, List.mem_append, or_imp, forall_and]

private theorem locMap {c : ℕ} {w : Word} (h : Local c w) (f : ℕ → ℕ)
    (hf : ∀ x, x ≤ f x) : Local c (w.map (ren f)) := by
  intro l hl y hy
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  rw [names_ren] at hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact (h _ hr x hx).trans (hf x)

private theorem locBlocks {c p : ℕ} {w : Word} (h : Local c w) (k : ℕ) :
    Local c (blocks p w k) := by
  induction k with
  | zero => simp [blocks,Local]
  | succ k ih =>
    rw [blocks,locAppend]
    exact ⟨ih,locMap h _ (by intro x; unfold sh; split <;> omega)⟩

theorem stable_rows {H : Pat} (v : Valid H) (s : Stable H) (i : ℕ) (w : Word) :
    Stable (H ++ rows i w) := by
  intro D r hr su
  rcases List.mem_append.mp hr with old|new
  · simpa only [List.append_assoc] using s (rows i w ++ D) r old su
  obtain ⟨j,hj,rfl⟩ := mem_rows new
  revert su
  generalize w[j]=l
  intro su
  cases l with
  | root =>
    obtain ⟨X,e⟩ := v.starts
    rw [←e,List.append_assoc,List.append_assoc]
    exact triv_root _ (getD_one_base _) _
  | ptr p => simp [rowOf,suitable] at su
  | pair b a => simp [rowOf,suitable] at su

private theorem pairRun {H : Pat} {c b a n : ℕ} {w : Word} (v : Valid H) (s : Stable H)
    (h : H.length+1=c) (hc : c≤b) (ba : b<a) (an : a<n)
    (hn : c+w.length=n) (vw : Valid (H++rows c w)) :
    rawStep (H++rows c w++[([b,a,n,n+1],1)]) 0 =
      some (H++rows c (if Clear b a (w.drop (a-c)) then
        w++(w.drop (a-c)).map (ren (att b a (w.drop (a-c)).length)) else w)) := by
  have hb := v.base_len
  have b3 : 3≤b := by omega
  let Z := H++rows c w
  let B := w.drop (a-c)
  have zl : Z.length+1=n := by simp only [Z,List.length_append,rows_len]; omega
  have bl : B.length=n-a := by simp only [B,List.length_drop]; omega
  have sp : ((Z++[(([b,a,n,n+1] : Row),1)]).drop (a-1)).take (n-a) = rows a B := by
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega),
      List.take_of_length_le (by rw [List.length_drop]; omega)]
    unfold Z B
    rw [List.drop_append,List.drop_of_length_le (by omega),List.nil_append,rows_drop,
      show a-1-H.length=a-c by omega,show c+(a-c)=a by omega]
  let t : Row×ℕ := ([b,a,n,n+1],1)
  have cp : copied (Z++[t]) =
      (optMap (fun r : Row×ℕ=>(ap r.1 [b,a,n,n+1] 1).map (fun u=>(u,r.2)))
        (rows a B)).map (Z++·) := by
    unfold t
    rw [copied_concat (by omega)]
    unfold copiedWith
    rw [show fromEnd [b,a,n,n+1] (1+2)=a from rfl,
      show fromEnd [b,a,n,n+1] (1+1)=n from rfl,
      if_neg (by simp; omega),List.dropLast_concat,sp]
  have size : (Z++[t]).length≠2 := by rw [List.length_append,List.length_singleton]; omega
  change rawStep (Z++[t]) 0 = _
  by_cases cl : Clear b a B
  · have bd : ∀ l∈B,∀ x∈names l,x≤n := by
      intro l hl x hx
      obtain ⟨j,hj⟩ := rows_mem (n:=c) (List.mem_of_mem_drop hl : l∈w)
      have z := valid_suffix_bounds vw rfl h _ hj x (names_row _ hx)
      rw [rows_len,hn] at z
      exact z
    let V := B.map (ren (att b a B.length))
    have copy : copied (Z++[t])=some (H++rows c (w++V)) := by
      rw [cp,copy_clear b3 ba an _ a le_rfl (by omega) bd cl,Option.map_some,
        rows_append,hn,show a+(n-a)=n by omega,←List.append_assoc]
      unfold V
      rw [bl]
    have st := stable_rows v s c (w++V)
    have run := M_of_triv copy (by simpa using st [])
    have cs : case (Z++[t])=.M := by
      rw [Raw.case,if_neg size,copy,if_neg (by simp)]
      unfold t
      rw [kind_concat (by omega)]; simp
    rw [rawStep,cs,if_pos rfl,run,if_pos cl]; rfl
  · rw [copy_blocked ba an _ a cl] at cp
    have cs : case (Z++[t])=.del := by rw [Raw.case,if_neg size,cp]; rfl
    rw [rawStep,cs,if_pos rfl,List.dropLast_concat,if_neg cl]

private theorem simulate {H : Pat} {c : ℕ} {W D : Word} (v : Valid H) (s : Stable H)
    (h : H.length+1=c) (hd : D.length+3=c)
    (hw : Local c W) (vw : Valid (H++rows c W)) (ne : W≠[])
    {Q : Pat} {m : ℕ} (e : rawStep (H++rows c W) m=some Q) :
    ∃ z, step (D++W) m=some (D++z) ∧ Local c z ∧ Q=H++rows c z := by
  obtain ⟨w,l,rfl⟩ := (nil_or_snoc W).resolve_left ne
  have hh := v.base_len
  have hw₀ := (locAppend.mp hw).1
  have loc := hw l (by simp)
  let Z := H++rows c w
  have zl : Z.length+1=c+w.length := by simp only [Z,List.length_append,rows_len]; omega
  have form : H++rows c (w++[l])=Z++[rowOf l (c+w.length)] := by
    simp [Z,rows_append,rows]
  rw [form] at vw e
  have inc := (rowAt_last vw).increasing
  have vz : Valid Z := vw.prefix (v.starts.trans (List.prefix_append ..)) (List.prefix_append ..)
  rw [←List.append_assoc]
  cases l with
  | root =>
    have cs : case (Z++[rowOf .root (c+w.length)])=.successor := by
      obtain ⟨T,eq⟩ := vz.starts
      rw [←eq]
      exact (case_node _ 0 _).trans (if_pos rfl)
    simp only [rawStep,cs,List.dropLast_concat] at e
    split at e <;> simp only [Option.some.injEq,reduceCtorEq] at e
    exact ⟨w,by rw [step_root,if_pos (by assumption)],hw₀,e.symm⟩
  | ptr p =>
    have cp := loc p (by simp [names])
    simp [rowOf,Increasing,List.pairwise_cons] at inc
    have pn : p≤Z.length := by omega
    have p3 : 3≤p := by omega
    have node : rowOf (.ptr p) (c+w.length)=nodeRow p (Z.length+1) := by
      simp [rowOf,nodeRow,zl,show p≠0 by omega]
    rw [node] at e vw
    rw [node_step vw p3 pn] at e
    let A := w.take (p-c)
    let B := w.drop (p-c)
    let T := blocks p B (2^(m+1))
    have hl : c+A.length=p := by simp only [A,List.length_take]; omega
    have cut : Z=(H++rows c A)++rows p B := by
      unfold Z
      conv_lhs => rw [←List.take_append_drop (p-c) w]
      rw [rows_append,←List.append_assoc,show c+(w.take (p-c)).length=p from hl]
    have addr : (H++rows c A).length=p-1 := by rw [List.length_append,rows_len]; omega
    refine ⟨A++T,?_,locAppend.mpr ⟨fun l hl=>hw₀ l (List.mem_of_mem_take hl),
      locBlocks (fun l hl=>hw₀ l (List.mem_of_mem_drop hl)) _⟩,?_⟩
    · rw [step_ptr,List.take_append,List.take_of_length_le (by omega),List.drop_append,
        List.drop_of_length_le (by omega),List.nil_append,show p-3-D.length=p-c by omega,
        List.append_assoc]
    · rw [←Option.some.inj e,cut,List.take_left' addr,List.drop_left' addr,
        ←rows_blocks p3,rows_append,hl,List.append_assoc]
  | pair b a =>
    have cb := loc b (by simp [names])
    simp [rowOf,Increasing,List.pairwise_cons] at inc
    have ba : b<a := by omega
    have an : a<c+w.length := by omega
    have mz : m=0 := by
      by_contra nz
      have kindM : kind (Z++[rowOf (.pair b a) (c+w.length)])=.M := by
        rw [rowOf,kind_concat (by omega)]; simp
      simp only [rawStep,Raw.case,kindM] at e
      split_ifs at e
    subst m
    rw [rowOf,pairRun v s h cb ba an rfl vz] at e
    rw [step_pair,if_pos rfl,List.drop_append,List.drop_of_length_le (by omega),
      List.nil_append,show a-3-D.length=a-c by omega]
    split_ifs at e ⊢ with cl
    · refine ⟨_,by rw [List.append_assoc],locAppend.mpr ⟨hw₀,
        locMap (fun l hl=>hw₀ l (List.mem_of_mem_drop hl)) _
          (by intro x; unfold att; split_ifs <;> omega)⟩,(Option.some.inj e).symm⟩
    · exact ⟨w,rfl,hw₀,(Option.some.inj e).symm⟩

theorem tail_ranked {H : Pat} {c : ℕ} {w : Word} (v : Valid H) (s : Stable H)
    (r : Ranked H) (h : H.length+1=c) (g : Good w) (hw : Local c w)
    (vw : Valid (H++rows c w)) : Ranked (H++rows c w) := by
  let D := List.replicate (c-3) L.root
  have hd : D.length+3=c := by have := v.base_len; simp [D]; omega
  have gd : Good D := by
    intro l hl
    simp [D] at hl
    rw [hl.2]; trivial
  have aux : ∀ x, Acc StepR x → ∀ u, x=D++u → Local c u → Valid (H++rows c u) →
      Acc (RawCallOrder.StepR rawStep) (H++rows c u) := by
    intro x ax
    induction ax with
    | intro x _ ih =>
      rintro u rfl hu vu
      by_cases emp : u=[]
      · simpa [emp,rows] using (ranked_iff_acc v).mp r
      refine Acc.intro _ ?_
      rintro Q ⟨m,e⟩
      obtain ⟨z,eq,hz,rfl⟩ := simulate v s h hd hu vu emp e
      exact ih _ ⟨m,eq⟩ z rfl hz (raw_call_valid vu e)
  exact (ranked_iff_acc vw).mpr (aux _ (good_accessible _ (good_append.mpr ⟨gd,g⟩)) w rfl hw vw)

#print axioms tail_ranked

open LogicUnity.Lanes.AstraA.Relocation
open LogicUnity.Lanes.AstraA2.PairMoves (RootSuitable)

def Four (X : Pat) : Prop :=
  ∀ r ∈ X, ∃ b a i : ℕ, r = ([b,a,i,i+1],1)

theorem four_suitable {X : Pat} (f : Four X) : RootSuitable X := by
  intro r hr su
  obtain ⟨b,a,i,rfl⟩ := f _ hr
  simp [suitable] at su

theorem four_stable {X : Pat} (f : Four X) : Stable (base++X) := by
  intro D r hr su
  rcases List.mem_append.mp hr with old|new
  · simp [base] at old
    rcases old with rfl|rfl <;> contradiction
  obtain ⟨b,a,i,rfl⟩ := f _ new
  simp [suitable] at su

private theorem shifted_pairs {X : Pat} {i y : ℕ} (hy : 3≤y) (f : Four X)
    (atX : ∀ j (hj : j<X.length), RowAt (i+j) X[j]) :
    ∃ w, Good w ∧ Local y w ∧ X.map (shift y)=rows (y+i) w := by
  induction X generalizing i with
  | nil => exact ⟨[],by simp [Good],by simp [Local],rfl⟩
  | cons r X ih =>
    obtain ⟨b,a,j,rfl⟩ := f r (by simp)
    have fst := atX 0 (by simp)
    have eq : j=i := fst.own
    subst j
    have inc := fst.increasing
    simp [Increasing,List.pairwise_cons] at inc
    obtain ⟨w,g,l,eq⟩ := ih (i:=i+1) (fun r hr=>f _ (by simp [hr])) (by
      intro j hj
      rw [show i+1+j=i+(j+1) by omega]
      exact atX (j+1) (by simp [hj]))
    refine ⟨.pair (y+b) (y+a)::w,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simp [GoodL]; omega
      · exact g z hz
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simp [names]
      · exact l z hz
    · simp only [List.map_cons,eq,rows,rowOf,shift,List.map_nil,Nat.add_assoc]

private theorem relocated {X : Pat} {y : ℕ} (hy : 3≤y) (v : Valid (base++X)) (f : Four X)
    (r : Ranked (base++X)) (h : (base++X).length+1=y)
    (vv : Valid (copiedPrefix y X ++ X.map (shift y))) :
    Ranked (copiedPrefix y X ++ X.map (shift y)) := by
  obtain ⟨w,g,l,eq⟩ := shifted_pairs (i:=3) hy f (by
    intro j hj
    have a := v.rows (2+j) (by simp [base]; omega)
    simp only [List.getElem_append_right (by change 2≤2+j; omega : base.length≤2+j),show base.length=2 from rfl,
        Nat.add_sub_cancel_left,show 2+j+1=3+j by omega] at a
    exact a)
  let W : Word := [.root,.ptr y,.pair y (y+1)]
  have eg : Good W := by
    intro z hz
    simp [W] at hz
    rcases hz with rfl|rfl|rfl <;> simp [GoodL,hy]
  have el : Local y W := by
    intro z hz
    simp [W] at hz
    rcases hz with rfl|rfl|rfl <;> simp [names]
  have whole : copiedPrefix y X ++ X.map (shift y) = base++X++rows y (W++w) := by
    rw [eq]
    simp [copiedPrefix,anchor,owner,unitRow,root,LogicUnity.Lanes.AstraA.Relocation.child,
      W,rows,rowOf,List.append_assoc]
  rw [whole] at vv ⊢
  exact tail_ranked v (four_stable f) r h (good_append.mpr ⟨eg,g⟩) (locAppend.mpr ⟨el,l⟩) vv

theorem moving_valid {X : Pat} {y : ℕ} (v : Valid (base++X))
    (h : (base++X).length+1=y) : Valid (owner y X ++ [start y]) := by
  have hy := v.base_len
  have vv : Valid (owner y X) := valid_snoc v (by
    rw [h]
    exact rowOf_rowAt (l:=.root) (by omega) trivial)
  apply valid_snoc vv
  rw [show (owner y X).length=y by rw [owner,List.length_append,List.length_singleton,h]]
  refine ⟨?_,by simp [start],rfl,rfl,by simp [start,StepAllowed]⟩
  simp [start,Increasing,List.pairwise_cons]; omega

theorem moving_four {X : Pat} {y : ℕ} (v : Valid (base++X)) (f : Four X)
    (r : Ranked (base++X)) (h : (base++X).length+1=y) :
    Ranked (owner y X ++ [start y]) := by
  have h3 := v.base_len
  have hy : 3≤y := by omega
  have vv := moving_valid v h
  have small : y=3 → X=[] := by intro e; simp [base] at h; apply List.length_eq_zero_iff.mp; omega
  have m₁ : M (owner y X ++ [start y])=some (anchor y X ++ [longLast y]) := by
    by_cases lt : y=3
    · rw [small lt,lt]; decide
    exact PairMoves.first (by omega) h (four_suitable f)
  have m₂ : M (anchor y X ++ [longLast y])=some (copiedPrefix y X ++ X.map (shift y)) := by
    by_cases lt : y=3
    · rw [small lt,lt]; decide
    apply PairMoves.second (by omega) h (four_suitable f)
    intro z hz x hx
    have bd := valid_suffix_bounds v rfl (U:=base) (B:=X) rfl z hz x hx
    simp [base] at bd h
    omega
  obtain ⟨α,ar⟩ := relocated hy v f r h (M_valid (M_valid vv m₁) m₂)
  refine ⟨α,.trans ?_ m₁ (.trans ?_ m₂ ar)⟩
  · have cp : copied (owner y X ++ [start y]) ≠ none := by
      intro e; simp [M,e] at m₁
    rw [Raw.case,if_neg (by simp [owner,base]),if_neg cp]
    unfold start
    rw [kind_concat (by simp [owner,base])]; simp
  · have cp : copied (anchor y X ++ [longLast y]) ≠ none := by
      intro e; simp [M,e] at m₂
    rw [Raw.case,if_neg (by simp [anchor,owner,base]),if_neg cp]
    unfold longLast
    rw [kind_concat (by simp [anchor,owner,base])]; simp

#print axioms moving_four

/-! Triples and pairs without any lower bound on the addresses.
The two base rows participate in the simulation. A dummy first slot
represents name zero. -/
def Short (r : Row×ℕ) : Prop :=
  (∃ a i j : ℕ, r=([a,i,j],1)) ∨ (∃ b a i j : ℕ, r=([b,a,i,j],1))

def Thin (P : Pat) : Prop := ∀ r∈P, Short r

def letter (r : Row×ℕ) : L :=
  match r.1 with
  | [a,_,_] => .ptr (a+3)
  | [b,a,_,_] => .pair (b+3) (a+3)
  | _ => .root

def shadow (P : Pat) : Word := .root :: P.map letter

private theorem thin_good {P : Pat} (v : Valid P) (t : Thin P) : Good (shadow P) := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl|hl
  · trivial
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  obtain ⟨k,hk,e⟩ := List.getElem_of_mem hr
  have inc := (v.rows k hk).increasing
  rw [e] at inc
  rcases t _ hr with ⟨a,i,j,rfl⟩|⟨b,a,i,j,rfl⟩
  · simp [letter,GoodL]
  · simp [Increasing,List.pairwise_cons] at inc
    simp [letter,GoodL]; omega

private theorem short_map {r : Row×ℕ} (hr : Short r) (f : ℕ→ℕ) :
    Short (mapRow f r) := by
  rcases hr with ⟨a,i,j,rfl⟩|⟨b,a,i,j,rfl⟩
  · exact .inl ⟨_,_,_,rfl⟩
  · exact .inr ⟨_,_,_,_,rfl⟩

private theorem letter_map {B : Pat} (t : Thin B) (f g : ℕ→ℕ)
    (e : ∀ x, f x+3=g (x+3)) :
    (B.map (mapRow f)).map letter=(B.map letter).map (ren g) := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro r hr
  rcases t _ hr with ⟨a,i,j,rfl⟩|⟨b,a,i,j,rfl⟩ <;>
    simp [Function.comp,letter,mapRow,ren,e]

private theorem shadow_snoc (P : Pat) (r : Row×ℕ) :
    shadow (P++[r])=shadow P++[letter r] := by simp [shadow]

private theorem shadow_drop (P : Pat) {a : ℕ} (pos : 0<a) :
    (shadow P).drop a=(P.drop (a-1)).map letter := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp [shadow,List.map_drop]

private theorem suffix_copy {P C : Pat} {a n : ℕ} {u : Row}
    (hn : P.length+1=n) (pn : P.length≠1)
    (lo : fromEnd u 3=a) (hi : fromEnd u 2=n)
    (cp : copied (P++[(u,1)])=some C) :
    0<a ∧ ∃ B, C=P++B ∧ optMap (remap (u,1)) (P.drop (a-1))=some B := by
  rw [copied_concat pn] at cp
  unfold copiedWith at cp
  rw [lo,hi,List.dropLast_concat] at cp
  split at cp
  · contradiction
  rename_i ok
  have pos : 0<a := by omega
  have d : ((P++[(u,1)]).drop (a-1)).take (n-a)=P.drop (a-1) := by
    by_cases an : a≤n
    · rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega),
        List.take_of_length_le (by rw [List.length_drop]; omega)]
    · rw [Nat.sub_eq_zero_of_le (by omega : n≤a),List.take_zero,
        List.drop_of_length_le (by omega)]
  rw [d] at cp
  obtain ⟨B,hB,rfl⟩ := Option.map_eq_some_iff.mp cp
  exact ⟨pos,B,rfl,hB⟩

private theorem remap_eq {B T : Pat} {u : Row} (h : optMap (remap (u,1)) B=some T)
    (f : ℕ→ℕ) (h₁ : ∀ r∈B, ∀ x∈r.1, apEntry u 1 x=some (f x))
    (sz : 3≤u.length) (pos : 0<fromEnd u 3) :
    T=B.map (mapRow f) := by
  rw [optMap_eq_map (g:=mapRow f) (by
    intro r hr
    simp only [remap,ap,if_neg (show ¬(u.length<1+2 ∨ fromEnd u (1+2)=0) by exact not_or.mpr ⟨not_lt.mpr sz,pos.ne'⟩),
      optMap_eq_map (h₁ r hr)]
    rfl)] at h
  exact (Option.some.inj h).symm

private theorem copy_shadow {P C : Pat} {r : Row×ℕ}
    (v : Valid (P++[r])) (t : Thin (P++[r])) (pn : P.length≠1)
    (cp : copied (P++[r])=some C) :
    Thin C ∧ step (shadow (P++[r])) 0=some (shadow C) := by
  have last := rowAt_last v
  have own := last.own
  have nxt := last.next
  have inc := last.increasing
  have pt : Thin P := fun s hs=>t s (List.mem_append_left _ hs)
  have bd : ∀ s∈P, ∀ x∈s.1,x≤P.length+1 := by
    intro s hs x hx
    obtain ⟨k,hk,eq⟩ := List.getElem_of_mem hs
    have tag := v.rows k (by simp; omega)
    rw [List.getElem_append_left hk,eq] at tag
    have := tag.entry_le hx
    omega
  have kt (f : ℕ→ℕ) (a : ℕ) : Thin (P++(P.drop (a-1)).map (mapRow f)) := by
    intro s hs
    rcases List.mem_append.mp hs with old|new
    · exact pt s old
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp new
    exact short_map (pt _ (List.mem_of_mem_drop hr)) _
  rw [shadow_snoc]
  rcases t r (by simp) with ⟨a,i,j,rfl⟩|⟨b,a,i,j,rfl⟩
  · have ei : i=P.length+1 := own
    have ej : j=P.length+1+1 := nxt
    subst i j
    let n := P.length+1
    obtain ⟨pos,B,rfl,hB⟩ := suffix_copy (a:=a) rfl pn rfl rfl cp
    have an : a<n := by simp [Increasing,List.pairwise_cons] at inc; unfold n; omega
    have same := remap_eq hB (sh a (n-a)) (by
      intro s hs x hx
      have xn := bd s (List.mem_of_mem_drop hs) x hx
      have e := apEntry_shift (a:=a) (d:=n-a) (x:=x) (by unfold n at *; omega)
      rwa [show a+(n-a)=n by omega] at e) le_rfl pos
    rw [same]
    refine ⟨kt _ _,?_⟩
    change step (shadow P++[L.ptr (a+3)]) 0=_
    rw [step_ptr,Nat.add_sub_cancel,show 2^(0+1)=1+1 by decide,blocks,blocks_one,
      ←List.append_assoc,List.take_append_drop,shadow_drop P pos,List.length_map,Nat.mul_one,
      List.length_drop,show P.length-(a-1)=n-a by unfold n; omega]
    have eq := letter_map (B:=P.drop (a-1)) (fun r hr=>pt _ (List.mem_of_mem_drop hr))
      (sh a (n-a)) (sh (a+3) (n-a)) (by intro x; unfold sh; split_ifs <;> omega)
    simp only [shadow,List.map_append,List.cons_append,eq]
  · have ei : i=P.length+1 := own
    have ej : j=P.length+1+1 := nxt
    subst i j
    let n := P.length+1
    obtain ⟨pos,B,rfl,hB⟩ := suffix_copy (a:=a) rfl pn rfl rfl cp
    simp [Increasing,List.pairwise_cons] at inc
    have an : a<n := by unfold n; omega
    have ba : b<a := by omega
    have clear : ∀ s∈P.drop (a-1), ∀ x∈s.1,x≤b ∨ a≤x := by
      intro s hs x hx
      by_contra bad
      have e : remap ([b,a,n,n+1],1) s=none := by
        unfold remap
        rw [ap_pair pos.ne',optMap_none hx (apEntry_pair_none an (by omega) (by omega))]
        rfl
      rw [optMap_none hs e] at hB
      contradiction
    have same := remap_eq hB (att b a (n-a)) (fun s hs x hx =>
      apEntry_pair_keep ba an (bd _ (List.mem_of_mem_drop hs) x hx) (clear _ hs _ hx))
      (by simp) pos
    rw [same]
    refine ⟨kt _ _,?_⟩
    have cw : Clear (b+3) (a+3) ((P.drop (a-1)).map letter) := by
      intro l hl x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
      have cr := clear r hr
      rcases pt _ (List.mem_of_mem_drop hr) with ⟨p,i,j,rfl⟩|⟨q,p,i,j,rfl⟩
      · have := cr p (by simp)
        simp [letter,names] at hx; omega
      · have := cr p (by simp)
        have := cr q (by simp)
        simp [letter,names] at hx; omega
    change step (shadow P++[L.pair (b+3) (a+3)]) 0=_
    rw [step_pair,Nat.add_sub_cancel,if_pos rfl,shadow_drop P pos,if_pos cw,
      List.length_map,List.length_drop,show P.length-(a-1)=n-a by unfold n; omega]
    have eq := letter_map (B:=P.drop (a-1)) (fun r hr=>pt _ (List.mem_of_mem_drop hr))
      (att b a (n-a)) (att (b+3) (a+3) (n-a)) (by intro x; unfold att; split_ifs <;> omega)
    simp only [shadow,List.map_append,List.cons_append,eq]

/-- Arbitrary triples and four-entry rows, including references to 0, 1, 2. -/
theorem thin_ranked {P : Pat} (v : Valid P) (t : Thin P) : Ranked P := by
  have aux : ∀ x, Acc StepR x → ∀ Q T, x=shadow Q++T → Valid Q → Thin Q →
      Acc (RawCallOrder.StepR rawStep) Q := by
    intro x ax
    induction ax with
    | intro x _ ih =>
      rintro Q T rfl vq tq
      rcases nil_or_snoc T with rfl|⟨U,l,rfl⟩
      · refine Acc.intro _ ?_
        rintro Y ⟨m,e⟩
        have big := vq.base_len
        by_cases z : Q.length=2
        · exact (step_zero (by simp [Raw.case,z]) e).elim
        obtain ⟨A,r,rfl⟩ := (nil_or_last Q).resolve_left (by intro h; simp [h] at big)
        have pn : A.length≠1 := by simp at z; omega
        cases cp : copied (A++[r]) with
        | none =>
          have cs : case (A++[r])=.del := by rw [Raw.case,if_neg z,cp]; rfl
          have y := step_del cs e
          rw [List.dropLast_concat] at y
          subst Y
          obtain ⟨T,hT⟩ := step_extends (shadow A) (letter r)
          exact ih _ ⟨0,by rw [List.append_nil,shadow_snoc]; exact hT⟩ A T rfl
            (raw_call_valid vq e) (fun s hs=>tq s (List.mem_append_left _ hs))
        | some C =>
          obtain ⟨tc,ec⟩ := copy_shadow vq tq pn cp
          have cm : case (A++[r])=.M := by
            rw [Raw.case,if_neg z,cp,if_neg (by simp)]
            rcases tq r (by simp) with ⟨a,i,j,rfl⟩|⟨b,a,i,j,rfl⟩ <;>
              rw [kind_concat pn] <;> simp
          have run := M_of_triv cp (by
            intro s hs su
            rcases tc s hs with ⟨a,i,j,rfl⟩|⟨b,a,i,j,rfl⟩ <;> simp [suitable] at su)
          have y := step_M cm run e
          subst Y
          exact ih _ ⟨0,by rw [List.append_nil]; exact ec⟩ C [] (List.append_nil _).symm
            (raw_call_valid vq e) tc
      · obtain ⟨T,hT⟩ := step_extends (shadow Q++U) l
        exact ih _ ⟨0,by rw [←List.append_assoc]; exact hT⟩ Q (U++T) (List.append_assoc ..) vq tq
  exact (ranked_iff_acc v).mpr
    (aux _ (good_accessible _ (thin_good v t)) P [] (List.append_nil _).symm v t)

theorem four_ranked {X : Pat} (v : Valid (base++X)) (f : Four X) : Ranked (base++X) := by
  apply thin_ranked v
  intro r hr
  rcases List.mem_append.mp hr with old|new
  · simp [base] at old
    rcases old with rfl|rfl
    · exact .inl ⟨0,1,2,rfl⟩
    · exact .inr ⟨0,1,2,3,rfl⟩
  obtain ⟨b,a,i,rfl⟩ := f _ new
  exact .inr ⟨b,a,i,i+1,rfl⟩

/-- No rank hypothesis on the history. The two raw M moves include a
nonempty completion and an early cut through row 2. -/
theorem root_pair_ranked {X : Pat} {y : ℕ} (v : Valid (base++X)) (f : Four X)
    (h : (base++X).length+1=y) : Ranked (owner y X ++ [start y]) :=
  moving_four v f (four_ranked v f) h

theorem root_pair_stable {X : Pat} {y : ℕ} (f : Four X) :
    Stable (owner y X ++ [start y]) := by
  intro D r hr su
  simp only [owner,List.mem_append,List.mem_singleton] at hr
  rcases hr with (old|rfl)|rfl
  · simpa only [owner,List.append_assoc] using
      four_stable f ([root y]++[start y]++D) r (List.mem_append.mpr old) su
  · simp only [owner,List.append_assoc]
    exact triv_root _ (getD_one_base _) _
  · simp [start,suitable] at su

#print axioms thin_ranked
#print axioms four_ranked
#print axioms root_pair_ranked
#print axioms root_pair_stable

theorem thin_stable {P : Pat} (t : Thin P) : Stable P := by
  intro D r hr su
  rcases t r hr with ⟨a,i,j,rfl⟩|⟨b,a,i,j,rfl⟩ <;> simp [suitable] at su

/-- Both alternatives allow an arbitrary local pair word after the prefix. -/
def Admitted (P : Pat) : Prop := ∃ H c w,
  (Thin H ∨ ∃ X y, Four X ∧ (base++X).length+1=y ∧ H=owner y X++[start y]) ∧
  base<+:H ∧ H.length+1=c ∧ Good w ∧ Local c w ∧ P=H++rows c w

theorem admitted_ranked {P : Pat} (v : Valid P) (ok : Admitted P) : Ranked P := by
  obtain ⟨H,c,w,mode,b,h,g,l,rfl⟩ := ok
  have vh := v.prefix b (List.prefix_append ..)
  rcases mode with t|⟨X,y,f,hy,rfl⟩
  · exact tail_ranked vh (thin_stable t) (thin_ranked vh t) h g l v
  · have vx : Valid (base++X) :=
      vh.prefix (List.prefix_append ..) ((List.prefix_append ..).trans (List.prefix_append ..))
    exact tail_ranked vh (root_pair_stable f) (root_pair_ranked vx f hy) h g l v

theorem admits_pair_words {w : Word} (ok : Allowed w) : Admitted (encode w) := by
  have g := allowed_good ok
  refine ⟨base,3,w,.inl ?_,List.prefix_refl _,rfl,g,?_,rfl⟩
  · intro r hr
    simp [base] at hr
    rcases hr with rfl|rfl
    · exact .inl ⟨0,1,2,rfl⟩
    · exact .inr ⟨0,1,2,3,rfl⟩
  · intro l hl x hx
    have gl := g l hl
    cases l <;> simp [names,GoodL] at gl hx <;> omega

#print axioms four_suitable
#print axioms four_stable
#print axioms moving_valid
#print axioms stable_rows
#print axioms thin_stable
#print axioms admitted_ranked
#print axioms admits_pair_words

end LogicUnity.Lanes.AstraA7
