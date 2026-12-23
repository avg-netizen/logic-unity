import LogicUnity.CrossRepo.DotRankWidthCompressionNecessary

namespace LogicUnity.CrossRepo.DotRankWidthCompressionBalance
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawStableFrontier
open LogicUnity.Lanes.AstraA2
open DotRankWidthCompressionColumns DotRankWidthCompressionPrune
open DotRankWidthCompressionNecessary DotRankWidthCompressionExternal DotRankWidthCompressionLiveBound

def excess (p q : ℕ×ℕ) (B : Pairs) (i : ℕ) := rig (p::q::B) [] i
def balanced (p q : ℕ×ℕ) (B : Pairs) (i : ℕ) := rig B [p.2,q.2] i

theorem balanced_sub {p q : ℕ×ℕ} {B : Pairs} {i : ℕ} :
    List.Sublist (balanced p q B i).1 (excess p q B i).1 := by
  simp only [balanced,excess,rig,lefts,rights,List.map_cons,List.map_nil,List.nil_append,List.cons_append]
  exact List.sublist_cons_of_sublist _ (List.sublist_cons_of_sublist _ (List.Sublist.refl _))

theorem balanced_valid {p q : ℕ×ℕ} {B : Pairs} {i : ℕ} (L : 2≤B.length)
    (V : RowAt i (excess p q B i)) : RowAt i (balanced p q B i) :=
  rig_row L (by simp) (V.increasing.sublist balanced_sub)

theorem balanced_cuts (p q : ℕ×ℕ) (B : Pairs) (i : ℕ) :
    cutLo (balanced p q B i)=cutLo (excess p q B i) ∧
    cutHi (balanced p q B i)=cutHi (excess p q B i) := by
  simp [balanced,excess,cut_lo,cut_hi,rights]

private theorem head_le_of_sub {r s : Row} (V : Increasing r) (H : List.Sublist s r)
    (S : 0<s.length) : r.headD 0≤s.headD 0 := by
  rw [head_getD s,List.getD_eq_getElem _ _ S,head_getD r]
  obtain ⟨j,J,E⟩ := List.getElem_of_mem (H.subset (List.getElem_mem S))
  rw [←E,List.getD_eq_getElem _ _ (by omega : 0<r.length)]
  rcases Nat.eq_zero_or_pos j with rfl|Jp
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp V _ _ _ _ Jp).le

/-- The two source columns whose images hit the cuts may be removed
when neither source is read. The resulting caller is balanced even,
with the same cuts and successful action at every other address. -/
theorem balanced_entry {p q : ℕ×ℕ} {B : Pairs} {i x y : ℕ}
    (L : 2≤B.length) (V : RowAt i (excess p q B i))
    (P : x≠p.1) (Q : x≠q.1)
    (E : apEntry (excess p q B i).1 (excess p q B i).2 x=some y) :
    apEntry (balanced p q B i).1 (balanced p q B i).2 x=some y := by
  let r := excess p q B i
  let s := balanced p q B i
  have U := balanced_valid L V
  have C := balanced_cuts p q B i
  have H : r.1.headD 0≤s.1.headD 0 := head_le_of_sub V.increasing balanced_sub (by exact Nat.lt_of_lt_of_le (by decide : 0<3) U.nontrivial)
  have Hi : x≤cutHi r := by
    by_contra! N
    change fromEnd r.1 (r.2+1)<x at N
    change apEntry r.1 r.2 x=some y at E
    simp [apEntry,N] at E
  change apEntry s.1 s.2 x=some y
  by_cases Low : x<r.1.headD 0
  · have Hi' : x≤cutHi s := C.2.symm ▸ Hi
    change x≤fromEnd r.1 (r.2+1) at Hi
    change x≤fromEnd s.1 (s.2+1) at Hi'
    have E₁ : apEntry r.1 r.2 x=some x := by simp only [apEntry,if_neg (not_lt.mpr Hi),if_pos Low]
    have E₂ : apEntry s.1 s.2 x=some x := by simp only [apEntry,if_neg (not_lt.mpr Hi'),if_pos (Low.trans_le H)]
    exact E₂.trans (E₁.symm.trans E)
  by_cases X : x<cutLo r
  · have Z := external_pair V (not_lt.mp Low) X E
    change (x,y)∈p::q::B at Z
    rcases List.mem_cons.mp Z with Z|Z
    · exact (P (congrArg Prod.fst Z)).elim
    rcases List.mem_cons.mp Z with Z|Z
    · exact (Q (congrArg Prod.fst Z)).elim
    exact pair_image U Z
  · have A := entry_affine V.increasing V.step_fits (not_lt.mp X) Hi
    have Ls : cutLo s≤x := C.1.trans_le (not_lt.mp X)
    have Bs : x≤cutHi s := C.2.symm ▸ Hi
    have B' := entry_affine U.increasing U.step_fits Ls Bs
    rw [V.own] at A
    rw [U.own] at B'
    change apEntry s.1 s.2 x=some (i+x-cutLo s) at B'
    rw [C.1] at B'
    exact B'.trans (A.symm.trans E)

private theorem map_transfer {α β : Type} {f g : α→Option β} {xs : List α} {ys : List β}
    (H : optMap f xs=some ys)
    (K : ∀ x∈xs,∀ y,f x=some y → g x=some y) : optMap g xs=some ys := by
  induction xs generalizing ys with
  | nil => simpa [optMap] using H
  | cons x xs IH =>
    cases E : f x <;> cases F : optMap f xs <;> simp [optMap,E,F] at H
    rename_i y zs
    subst ys
    have G := K x (by simp) y E
    have J := IH F (fun x X y Y=>K x (List.mem_cons_of_mem _ X) y Y)
    simp [optMap,G,J]

theorem copy_congr_live {P Q : Pat} {r s : Row×ℕ}
    (VP : Valid P) (V : RowAt (P.length+1) r) (W : RowAt (P.length+1) s)
    (C₁ : cutLo s=cutLo r) (C₂ : cutHi s=cutHi r)
    (C : copied (P++[r])=some Q)
    (H : ∀ x∈liveNames (P++[r]) r,∀ y,apEntry r.1 r.2 x=some y → apEntry s.1 s.2 x=some y) :
    copied (P++[s])=some Q := by
  have Pos := copy_positive VP.base_len C
  have Eq := same_span V Pos C₁ C₂
  obtain ⟨D,E,F⟩ := copy_data VP.base_len C
  have Transfer : ∀ t∈spanRows (P++[r]) r,∀ z,remap r t=some z → remap s t=some z := by
    intro t M z Z
    obtain ⟨out,R,G⟩ := Option.map_eq_some_iff.mp Z
    have Safe : ¬(r.1.length<r.2+2 ∨ cutLo r=0) := by have := V.step_fits;omega
    have Safe' : ¬(s.1.length<s.2+2 ∨ cutLo s=0) := by have := W.step_fits;omega
    change (if r.1.length<r.2+2 ∨ cutLo r=0 then none else optMap (apEntry r.1 r.2) t.1)=some out at R
    rw [if_neg Safe] at R
    have K : optMap (apEntry s.1 s.2) t.1=some out := by
      apply map_transfer R
      intro x X y Y
      exact H x (List.mem_flatMap.mpr ⟨t,M,X⟩) y Y
    have Out : ap t.1 s.1 s.2=some out := by
      change (if s.1.length<s.2+2 ∨ cutLo s=0 then none else optMap (apEntry s.1 s.2) t.1)=some out
      rw [if_neg Safe',K]
    exact Option.map_eq_some_iff.mpr ⟨out,Out,G⟩
  have Map := map_transfer E Transfer
  have Hs : copiedWith (P++[s]) s.1 s.2=some Q := by
    change (if s.1.length<s.2+2 ∨ cutLo s<1 then none else
      (optMap (remap s) (spanRows (P++[s]) s)).map (P++[s]).dropLast.append)=some Q
    have Fit := W.step_fits
    rw [if_neg (by omega),←Eq,Map,Option.map_some,List.dropLast_concat]
    exact congrArg some F.symm
  obtain ⟨a,b⟩ := s
  rw [copied_concat (by have := VP.base_len;omega)]
  exact Hs

/-- Excess is removable from a genuinely executed transient caller
if neither of its two cut-hitting source registers is used. This
reduces excess without any rank-existence hypothesis. -/
theorem balance_terminal {P Q : Pat} {p q : ℕ×ℕ} {B : Pairs} {a : Ordinal.{0}}
    (VP : Valid P) (L : 2≤B.length)
    (V : RowAt (P.length+1) (excess p q B (P.length+1)))
    (High : 3≤(excess p q B (P.length+1)).1.headD 0)
    (C : copied (P++[excess p q B (P.length+1)])=some Q)
    (X : p.1∉liveNames (P++[excess p q B (P.length+1)]) (excess p q B (P.length+1)))
    (Y : q.1∉liveNames (P++[excess p q B (P.length+1)]) (excess p q B (P.length+1))) :
    let r := excess p q B (P.length+1)
    let s := balanced p q B (P.length+1)
    Valid (P++[s]) ∧ copied (P++[s])=some Q ∧
      s.1.length=2*s.2 ∧ (HasRankRaw (P++[r]) a ↔ HasRankRaw (P++[s]) a) := by
  dsimp
  let r := excess p q B (P.length+1)
  let s := balanced p q B (P.length+1)
  have W := balanced_valid L V
  have Cuts := balanced_cuts p q B (P.length+1)
  have D : copied (P++[s])=some Q := copy_congr_live VP V W Cuts.1 Cuts.2 C
    (fun x HX y E=>balanced_entry L V (fun eq=>X (eq ▸ HX)) (fun eq=>Y (eq ▸ HX)) E)
  have Tag := high_case_M VP High C
  have Tag' := high_case_M VP (High.trans (head_le_of_sub V.increasing balanced_sub (by have := W.nontrivial;omega))) D
  have M : M (P++[r])=M (P++[s]) := by unfold M; rw [C,D]
  refine ⟨valid_snoc VP W,D,by simp [s,balanced];omega,?_⟩
  constructor
  · intro R
    cases R with
    | zero E | del E _ | succ E _ | lim _ _ E _ _ => simp [Tag] at E
    | trans _ E R => exact .trans Tag' (M ▸ E) R
  · intro R
    cases R with
    | zero E | del E _ | succ E _ | lim _ _ E _ _ => simp [Tag'] at E
    | trans _ E R => exact .trans Tag (M.symm ▸ E) R

/-- A balanced-even caller cannot move an external register into
either cut. Its first possible moved target is strictly above cutHi. -/
theorem balanced_no_cut_image {r : Row×ℕ} {i x y : ℕ} (V : RowAt i r)
    (Bal : r.1.length=2*r.2)
    (X : x<cutLo r) (Y : cutLo r≤y) (E : apEntry r.1 r.2 x=some y) :
    cutHi r<y := by
  have C := cuts V
  have Hi : x≤cutHi r := X.le.trans C.1.le
  have Hi' : ¬fromEnd r.1 (r.2+1)<x := not_lt.mpr Hi
  have Lo' : x<fromEnd r.1 (r.2+2) := X
  by_cases Low : x<r.1.headD 0
  · have F : apEntry r.1 r.2 x=some x := by simp only [apEntry,if_neg Hi',if_pos Low]
    have XY := Option.some.inj (F.symm.trans E)
    omega
  have N := external_named V (not_lt.mp Low) X E
  obtain ⟨j,J,A⟩ := List.getElem_of_mem N
  have J' : j<r.1.length-(r.2+2) := by simp only [List.length_take] at J;omega
  have K : j<r.1.length := by omega
  have Xj : r.1[j]=x := by simpa only [List.getElem_take] using A
  have Mem : x∈r.1 := Xj ▸ List.getElem_mem K
  have Index : r.1.idxOf x=j := by rw [←Xj,V.increasing.nodup.idxOf_getElem]
  have F : apEntry r.1 r.2 x=some (r.1.getD (j+r.2) 0) := by
    simp only [apEntry,if_neg Hi',if_neg Low,if_pos Lo',if_pos Mem,Index]
  have Pos := V.step_pos
  have H : j+r.2<r.1.length := by omega
  rw [List.getD_eq_getElem _ _ H] at F
  have F' := Option.some.inj (F.symm.trans E)
  have CH : cutHi r=r.1[r.2-1]'(by omega) := by
    unfold cutHi fromEnd
    rw [show r.1.length-(r.2+1)=r.2-1 by omega,List.getD_eq_getElem _ _ (by omega)]
  rw [CH,←F']
  exact List.pairwise_iff_getElem.mp V.increasing _ _ _ _ (by omega)

theorem excess_cuts (p q : ℕ×ℕ) (B : Pairs) (i : ℕ) :
    cutLo (excess p q B i)=p.2 ∧ cutHi (excess p q B i)=q.2 := by
  simp [excess,cut_lo,cut_hi,rights]

/-- Exact criterion for balanced-even elimination with fixed donor
interval and identical ordinary-copy output. The two cut-hit source
registers are the only obstruction, irrespective of total row width. -/
theorem balance_exact_iff {P Q : Pat} {p q : ℕ×ℕ} {B : Pairs}
    (VP : Valid P) (L : 2≤B.length)
    (V : RowAt (P.length+1) (excess p q B (P.length+1)))
    (C : copied (P++[excess p q B (P.length+1)])=some Q) :
    let r := excess p q B (P.length+1)
    (∃ s, RowAt (P.length+1) s ∧ s.1.length=2*s.2 ∧
      cutLo s=cutLo r ∧ cutHi s=cutHi r ∧ copied (P++[s])=some Q) ↔
      p.1∉liveNames (P++[r]) r ∧ q.1∉liveNames (P++[r]) r := by
  dsimp
  let r := excess p q B (P.length+1)
  have RC := excess_cuts p q B (P.length+1)
  constructor
  · rintro ⟨s,W,Bal,Lo,Hi,D⟩
    have F := same_copy_action VP.base_len V Lo Hi C D
    have Pimage : apEntry r.1 r.2 p.1=some p.2 := pair_image V (by simp)
    have Qimage : apEntry r.1 r.2 q.1=some q.2 := pair_image V (by simp)
    have Py : p.1<cutLo r := (source_external V (by simp : p∈p::q::B)).2
    have Qx : q.1<cutLo r := (source_external V (by simp : q∈p::q::B)).2
    have R := cuts W
    constructor
    · intro X
      obtain ⟨y,E,F'⟩ := F p.1 X
      have Ey := Option.some.inj (Pimage.symm.trans E)
      subst y
      have H := balanced_no_cut_image W Bal (by rw [Lo];exact Py) (by rw [Lo,RC.1]) F'
      rw [Hi,RC.2] at H
      rw [Lo,RC.1,Hi,RC.2] at R
      omega
    · intro X
      obtain ⟨y,E,F'⟩ := F q.1 X
      have Ey := Option.some.inj (Qimage.symm.trans E)
      subst y
      have H := balanced_no_cut_image W Bal (by rw [Lo];exact Qx) (by rw [←RC.2,←Hi];exact R.1.le) F'
      rw [Hi,RC.2] at H
      omega
  · rintro ⟨X,Y⟩
    let s := balanced p q B (P.length+1)
    have W := balanced_valid L V
    have Cuts := balanced_cuts p q B (P.length+1)
    refine ⟨s,W,by simp [s,balanced];omega,Cuts.1,Cuts.2,?_⟩
    exact copy_congr_live VP V W Cuts.1 Cuts.2 C
      (fun x HX y E=>balanced_entry L V (fun eq=>X (eq ▸ HX)) (fun eq=>Y (eq ▸ HX)) E)

#print axioms balanced_no_cut_image
#print axioms balance_exact_iff
#print axioms copy_congr_live
#print axioms balance_terminal
#print axioms balanced_valid
#print axioms balanced_cuts
#print axioms balanced_entry
end LogicUnity.CrossRepo.DotRankWidthCompressionBalance
