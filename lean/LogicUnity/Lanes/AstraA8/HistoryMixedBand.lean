import LogicUnity.Lanes.AstraA8.HistoryProtectedBand

/-! The protected band may also contain literal forest nodes.
Their base names do not create completion debt, and canonical E
can replicate them alongside genuinely moving band rows. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H K B D : Pat} {L : ℕ→Prop} {f : ℕ→ℕ} {b : ℕ} {q r : R}

def ForestBand (b : ℕ) (r : R) : Prop :=
  r.1.take 3=[0,1,2] ∧
    (r.1.length=5 ∧ r.2=2 ∨ r.1.length=6 ∧ r.2=3) ∧
    ∀ x∈r.1.drop 3,b≤x

def MixedRow (b : ℕ) (r : R) : Prop :=
  (∀ x∈r.1,x=0 ∨ b≤x) ∨ ForestBand b r
def MixedBand (b : ℕ) (B : Pat) : Prop := ∀ r∈B,MixedRow b r

theorem forest_shape_split (h : ForestBand b r) :
    ∃ T, r.1=[0,1,2]++T ∧ (T.length=2 ∧ r.2=2 ∨ T.length=3 ∧ r.2=3) ∧ ∀ x∈T,b≤x := by
  refine ⟨r.1.drop 3,?_,?_,h.2.2⟩
  · rw [←h.1,List.take_append_drop]
  have len := List.length_drop (i:=3) (l:=r.1)
  rcases h.2.1 with ⟨e,s⟩|⟨e,s⟩
  · exact .inl ⟨by omega,s⟩
  exact .inr ⟨by omega,s⟩

theorem forest_from_body {T : Row} (e : r.1=[0,1,2]++T)
    (size : T.length=2 ∧ r.2=2 ∨ T.length=3 ∧ r.2=3)
    (high : ∀ x∈T,b≤x) : ForestBand b r := by
  refine ⟨by rw [e];simp,?_,?_⟩
  · rw [e]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  simpa [e] using high

theorem forest_mapped {g : ℕ→ℕ} {c : ℕ} (fr : ForestBand b r)
    (fix : ∀ x≤2,g x=x) (high : ∀ x∈r.1.drop 3,b≤x → c≤g x) :
    ForestBand c (mapRow g r) := by
  obtain ⟨T,e,size,tail⟩ := forest_shape_split fr
  apply forest_from_body (T:=T.map g)
  · change r.1.map g=[0,1,2]++T.map g
    rw [e,List.map_append]
    simp [fix 0 (by decide),fix 1 (by decide),fix 2 (by decide)]
  · simpa only [List.length_map,mapRow] using size
  intro y my
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  exact high _ (by simpa [e] using mx) (tail x mx)

theorem mixed_shift {c d : ℕ} (h : MixedRow b r) (cut : 3≤c) :
    MixedRow b (mapRow (sh c d) r) := by
  have above (x : ℕ) (hx : b≤x) : b≤sh c d x := by unfold sh;split <;> omega
  have fix (x : ℕ) (hx : x≤2) : sh c d x=x := if_pos (by omega)
  rcases h with interior|forest
  · left
    intro y my
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
    rcases interior x mx with rfl|hx
    · exact .inl (fix _ (by omega))
    exact .inr (above _ hx)
  exact .inr (forest_mapped forest fix (fun x _=>above x))

theorem forest_no_gap {P : Pat} (v : Valid P) (forest : ForestBand b r) (su : suitable r.1=true) :
    names P r=[] := by
  obtain ⟨T,e,size,_⟩ := forest_shape_split forest
  rcases size with ⟨two,step⟩|⟨three,step⟩
  · have levels : gapLo r=1 ∧ gapHi r=2 := by
      unfold gapLo gapHi
      simp [e,step]
    have basePath : predecessor base 2=1 := by decide
    have inherit : predecessor P 2=1 := by
      have same := RawPersistentPrefix.prefix_take v.starts (show 2≤base.length from by decide)
      exact (RawSpineCompletion.preceding_same same (by decide) (by decide)).symm.trans basePath
    unfold names
    rw [List.reverse_eq_nil_iff]
    exact RawStableCopy.triv_of_predecessor (levels.1.symm ▸ levels.2.symm ▸ (by decide : (1:ℕ)<2))
      (by rw [levels.1,levels.2,inherit])
  simp [suitable,e,three] at su

private theorem forest_not_M {Z : Pat} (forest : ForestBand b q) (len : 2≤Z.length) :
    Raw.case (Z++[q])≠.M := by
  intro m
  unfold Raw.case at m
  split at m
  · contradiction
  split at m
  · contradiction
  rw [kind_concat (by omega)] at m
  obtain ⟨head,shape,tail⟩ := forest
  obtain ⟨row,step⟩ := q
  change row.take 3=[0,1,2] at head
  rcases shape with ⟨sz,s⟩|⟨sz,s⟩
  · simp [head,sz] at m
  have eq : step=3 := s
  simp [head,sz,eq] at m

private theorem mixed_copied_row {n : ℕ} (tag : RowAt n q) (qt : ∀ x∈q.1,x=0 ∨ b≤x)
    (cut : b≤cutLo q) (low : 3≤b)
    (donor : MixedRow b r) (fit : ∀ x∈r.1,∃ y,apEntry q.1 q.2 x=some y) :
    MixedRow b (mapRow (act q) r) := by
  rcases donor with broad|forest
  · left
    intro y my
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
    exact band_action tag qt cut (broad x mx) (fit x mx)
  right
  have has1 : 1∈r.1 := List.mem_of_mem_take (by rw [forest.1];simp)
  obtain ⟨y,entry⟩ := fit 1 has1
  have hi : 2<hd q := by
    by_contra! small
    have qp := tag.nontrivial
    have head : hd q∈q.1 := by
      unfold hd
      rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    have head0 : hd q=0 := by rcases qt _ head with z|g <;> omega
    have allowed := ((Wide.dispatch tag).mp entry).1
    rcases allowed.2 with fixed|named|aff
    · change 1<hd q at fixed;omega
    · have imp := qt 1 (List.mem_of_mem_take named)
      omega
    omega
  have mapBig (x : ℕ) (hx : b≤x) (hit : ∃ y,apEntry q.1 q.2 x=some y) : b≤act q x := by
    rcases band_action tag qt cut (.inr hx) hit with zero|high
    · by_cases fixed : x<hd q
      · have e := Loose.fix tag fixed
        omega
      obtain ⟨y,e⟩ := hit
      have d : Dom q x := fun _=>⟨y,e⟩
      have h := act_band tag d (by omega)
      omega
    exact high
  obtain ⟨T,e,size,tail⟩ := forest_shape_split forest
  apply forest_from_body (T:=T.map (act q))
  · change r.1.map (act q)=[0,1,2]++T.map (act q)
    rw [e,List.map_append]
    simp [Loose.fix tag (show (0:ℕ)<hd q by omega),Loose.fix tag (show (1:ℕ)<hd q by omega),
      Loose.fix tag (show (2:ℕ)<hd q by omega)]
  · simpa only [List.length_map,mapRow] using size
  intro y my
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  exact mapBig x (tail x mx) (fit x (by rw [e];exact List.mem_append_right _ mx))

theorem mixed_band_copied (v : Valid (H++B++[q])) (band : MixedBand b (B++[q]))
    (inside : H.length<cutLo q) (bH : b≤H.length) (b3 : 3≤b)
    (cs : Raw.case (H++B++[q])=.M)
    (cp : copied (H++B++[q])=some (H++D)) : MixedBand b D := by
  have base : 2≤(H++B).length := by rw [List.length_append];omega
  have fit := fits_of_copy_pos v (by omega) base (by rw [cp];simp)
  have eq := copied_of_fits_pos v (by omega) base fit
  have same := Option.some.inj (cp.symm.trans eq)
  rw [List.append_assoc] at same
  have suffix := List.append_cancel_left same
  subst D
  intro r mr
  rcases List.mem_append.mp mr with prior|new
  · exact band _ (List.mem_append_left _ prior)
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp new
  have inB : t∈B := by
    unfold spanRows at mt
    rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append] at mt
    exact List.mem_of_mem_drop (List.mem_of_mem_take mt)
  have tag := (band q (by simp)).resolve_right (fun fr=>forest_not_M fr base cs)
  exact mixed_copied_row (rowAt_last v) tag (by omega) b3 (band _ (List.mem_append_left _ inB)) (fit _ mt)

theorem mixed_band_finish (v : Valid (H++B)) (s : Stable H)
    (band : MixedBand b B) (bH : b≤H.length) (b3 : 3≤b) :
    MixedBand b ((finish (H++B)).drop H.length) := by
  let C := H++B
  have loc (j : ℕ) (hj : j<B.length) : RowAt (H.length+1+j) B[j] := by
    have h : H.length+j<C.length := by unfold C;rw [List.length_append];omega
    have e := v.rows (H.length+j) h
    rw [List.getElem_append_right (by omega)] at e
    simpa only [Nat.add_sub_cancel_left,Nat.add_right_comm] using e
  have sweep (D E : Pat) (i : ℕ) (floor : b ≤ i) (all : D⊆B) (new : MixedBand b E)
      (locD : ∀ j (hj : j<D.length),RowAt (i+j) D[j]) : MixedBand b (Wide.sweep C i D E) := by
    induction D generalizing i with
    | nil => exact new
    | cons r D ih =>
      have rD : RowAt i r := by
        have e := locD 0 (by simp)
        change RowAt (i+0) r at e
        simpa only [Nat.add_zero] using e
      have next (j : ℕ) (hj : j<D.length) : RowAt (i+1+j) D[j] := by
        have e := locD (j+1) (by simp;omega)
        change RowAt (i+(j+1)) D[j] at e
        simpa only [Nat.add_assoc,Nat.add_comm 1 j] using e
      have flow := ih (i+1) (by omega) (fun _ m=>all (List.mem_cons_of_mem _ m)) next
      have body := band r (all (by simp))
      rw [Wide.sweep,place]
      by_cases su : suitable r.1=true
      · rw [if_pos su,put]
        intro t mt
        rcases List.mem_append.mp mt with pk|rest
        · rcases body with simple|forest
          · have iP := all (show r∈r::D from by simp)
            obtain ⟨k,hk,e⟩ := List.getElem_of_mem (List.mem_append_right H iP)
            have row := v.rows k hk
            rw [e] at row
            have bounds := gap_bounds row su
            have lo := band_lower row su simple
            have h : gapHi r≤C.length := by change k<C.length at hk;omega
            have extra : ∀ x∈names C r,x=0 ∨ b≤x := by
              intro x mx
              exact .inr (lo.trans ((inserted_desc v h).2 _ (List.mem_reverse.mp mx)).1.le)
            exact .inl (faces_support simple extra (fun _ h=>.inr (by omega)) _ pk)
          have no := forest_no_gap v forest su
          rw [no,no_names rD] at pk
          obtain rfl := List.mem_singleton.mp pk
          exact .inr forest
        obtain ⟨t,u,rfl⟩ := List.mem_map.mp rest
        exact mixed_shift (flow _ u) (by omega)
      rw [if_neg su]
      intro t mt
      rcases List.mem_cons.mp mt with rfl|rest
      · exact body
      exact flow _ rest
  rw [finish_block v s,List.drop_left]
  exact sweep _ _ _ (by omega) (fun _ m=>m) (by simp [MixedBand]) loc

theorem forest_band_map_iff (F : Ren H.length K.length L f)
    (mark : L b) (on : ∀ x∈r.1,L x) :
    ForestBand (f b) (mapRow f r) ↔ ForestBand b r := by
  constructor
  · intro fr
    refine ⟨?_,?_,?_⟩
    · have shape : (r.1.take 3).map f=[0,1,2] := by
        rw [List.map_take]
        exact fr.1
      have baseImage : ([0,1,2]:Row).map f=[0,1,2] := by
        simp [F.fix 0 (by decide),F.fix 1 (by decide),F.fix 2 (by decide)]
      exact marked_nat_list_inj F (fun x mx=>on x (List.mem_of_mem_take mx))
        (by intro x mx; apply F.small; simp at mx;omega) (shape.trans baseImage.symm)
    · simpa only [mapRow,List.length_map] using fr.2.1
    intro x mx
    have kept : f x∈(mapRow f r).1.drop 3 := by
      change f x∈(r.1.map f).drop 3
      rw [←List.map_drop]
      exact List.mem_map_of_mem mx
    have lower := fr.2.2 _ kept
    by_contra! less
    exact (F.lt (on x (List.mem_of_mem_drop mx)) mark less).not_ge lower
  intro fr
  apply forest_mapped fr F.fix
  intro x mx hx
  rcases hx.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (F.lt mark (on x (List.mem_of_mem_drop mx)) lt).le

theorem mixed_band_map_iff (F : Ren H.length K.length L f) (mark : L b) (on : OnRows L B) :
    MixedBand (f b) (B.map (mapRow f)) ↔ MixedBand b B := by
  have per (r : R) (mr : r∈B) : MixedRow (f b) (mapRow f r) ↔ MixedRow b r := by
    apply or_congr _ (forest_band_map_iff F mark (on r mr))
    have one : OnRows L [r] := by intro u mu; obtain rfl := List.mem_singleton.mp mu;exact on _ mr
    simpa only [Band,OnRows,List.map_singleton,List.mem_singleton,forall_eq] using band_map_iff F mark one
  constructor
  · intro h r mr
    exact (per _ mr).mp (h _ (List.mem_map_of_mem mr))
  intro h t mt
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mt
  exact (per _ mr).mpr (h _ mr)

theorem mixed_band_demands {S : ℕ→Bool} (F : Ren H.length K.length (fun x=>S x=true) f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f))) (on : OnRows (fun x=>S x=true) B)
    (band : MixedBand b B) (mark : ∀ x≥b,S x=true)
    (frontier : ∀ u, b<u → u≤H.length → ∃ c≤b,safeCut H K S f u=some c) :
    DemandedRoutes H K (fun x=>S x=true) f B := by
  apply (demanded_routes_iff_safe_cut F v w on).mpr
  intro r m su
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem (List.mem_append_right H m)
  have row := v.rows i hi
  rw [e] at row
  have bounds := gap_bounds row su
  have high : gapHi r≤(H++B).length := by omega
  by_cases plainBand : ∀ x∈r.1,x=0 ∨ b≤x
  · have low := band_lower row su plainBand
    refine ⟨fun x mx=>mark x (low.trans ((inserted_desc v high).2 _ (List.mem_reverse.mp mx)).1.le),?_⟩
    split
    next => trivial
    next u U eq =>
      have route := (names_iff v bounds.1 high).mp rfl
      obtain ⟨old,past,_,_,_⟩ := firstOld_native bounds.1 route eq
      obtain ⟨c,h,fc⟩ := frontier u (low.trans_lt past) old
      exact ⟨c,h.trans low,fc⟩
  have forest := (band r m).resolve_left plainBand
  have ph : names (H++B) r=[] := forest_no_gap v forest su
  -- A forest root asks at upper gap 2, whose complete old profile
  -- agrees in every valid prefix. Its only relevant cutoff is 1.
  obtain ⟨T,shape,size,tail⟩ := forest_shape_split forest
  rcases size with ⟨two,step⟩|⟨three,step⟩
  · have levels : gapLo r=1 ∧ gapHi r=2 := by
      unfold gapLo gapHi
      simp [shape,step]
    have vH : Valid H := v.prefix
      (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by change 2≤H.length;exact F.baseLen))
      (List.prefix_append ..)
    have wK : Valid K := w.prefix
      (List.prefix_of_prefix_length_le w.starts (List.prefix_append ..) (by change 2≤K.length;have := F.baseLen;have := F.le;omega))
      (List.prefix_append ..)
    have stop : CutMatch H K (fun x=>S x=true) f 2 1 := by
      have baseV : Valid base := valid_iff_syntax.mpr (by decide)
      have bh := RawCompletionPrefix.inserted_prefix baseV vH.starts (l:=1) (h:=2) (by decide)
      have bk := RawCompletionPrefix.inserted_prefix baseV wK.starts (l:=1) (h:=2) (by decide)
      have be : inserted base 1 2=[] := by decide
      rw [be] at bh bk
      simp [CutMatch,F.fix 1 (by decide),F.fix 2 (by decide),←bh,←bk]
    have ok := (safeCut_iff F vH wK (F.small 2 (by decide)) (F.small 1 (by decide))
      (by decide : (1:ℕ)<2) F.baseLen).mp stop
    rw [ph,levels.1,levels.2,List.reverse_nil]
    simp only [List.not_mem_nil,IsEmpty.forall_iff,firstOld,if_pos F.baseLen]
    exact ⟨fun _=>True.intro,ok⟩
  simp [suitable,shape,three] at su

theorem mixed_copies {p : ℕ} (cut : 3≤p) (band : MixedBand b B) (n : ℕ) :
    MixedBand b (RawTransientClosure.copies p B n) := by
  induction n with
  | zero => simp [RawTransientClosure.copies,MixedBand]
  | succ n ih =>
    intro r mr
    rw [RawTransientClosure.copies] at mr
    rcases List.mem_append.mp mr with old|new
    · exact ih _ old
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp new
    exact mixed_shift (band _ mt) cut

theorem test_mixed_band_preserved {Y : Pat} (v : Valid (K++B)) (stableK : Stable K)
    (low : b≤K.length) (high : 3≤b) (band : MixedBand b B)
    (step : TestStep K Y (K++B)) : ∃ D,Y=K++D ∧ MixedBand b D := by
  have pop (C : Pat) (t : R) (e : K++B=K++C++[t]) (g : Y=K++C) :
      ∃ D,Y=K++D ∧ MixedBand b D := by
    have eq := List.append_cancel_left (show K++B=K++(C++[t]) from by simpa only [List.append_assoc] using e)
    exact ⟨C,g,fun _ m=>band _ (eq.symm ▸ List.mem_append_left _ m)⟩
  rcases step with active|⟨C,t,e,g⟩
  · obtain ⟨C,t,e,raw,alt⟩ := active
    rcases alt with out|⟨inner,cs⟩|⟨p,a,d,_,form⟩
    · exact pop C t e out
    · have body := List.append_cancel_left (show K++B=K++(C++[t]) from by simpa only [List.append_assoc] using e)
      subst B
      have valid : Valid (K++C++[t]) := by simpa only [List.append_assoc] using v
      have no : copied (K++C++[t])≠none := by
        intro n
        rw [e] at cs
        unfold Raw.case at cs
        rw [n] at cs
        split at cs <;> contradiction
      have fit := fits_of_copy_pos valid (by omega) (by rw [List.length_append];omega) no
      let U := C++(spanRows (K++C) t).map (mapRow (act t))
      have cp : copied (K++C++[t])=some (K++U) := by
        simpa only [U,List.append_assoc] using copied_of_fits_pos valid (by omega)
          (by rw [List.length_append];omega) fit
      have run := (finish_copy valid cp).1
      let T := (finish (K++U)).drop K.length
      have ep : finish (K++U)=K++T := by unfold T;rw [finish_block (copied_valid valid cp) stableK,List.drop_left]
      rw [ep] at run
      rw [e] at raw cs
      refine ⟨T,step_M cs run raw.choose_spec,?_⟩
      exact mixed_band_finish (copied_valid valid cp) stableK (mixed_band_copied valid band inner low high cs cp) low high
    have body := List.append_cancel_left (show K++B=K++(C++[t]) from by simpa only [List.append_assoc] using e)
    subst B t
    have valid : Valid (K++C++[([0,1,2,p,a,d],3)]) := by simpa only [List.append_assoc] using v
    obtain ⟨n,run⟩ := raw
    rw [e] at run
    rw [(node_run (by omega : 3≤p) valid n).2] at run
    have eq := Option.some.inj run
    let J := C.take (p-1-K.length)
    let T := C.drop (p-1-K.length)
    have hTake : (K++C).take (p-1)=K++J := by
      rw [List.take_append,List.take_of_length_le (by omega)]
    have hDrop : (K++C).drop (p-1)=T := by
      rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append]
    rw [hTake,hDrop,List.append_assoc] at eq
    refine ⟨_,eq.symm,?_⟩
    intro t mt
    rcases List.mem_append.mp mt with old|new
    · exact band _ (List.mem_append_left _ (List.mem_of_mem_take old))
    exact mixed_copies (by omega : 3≤p) (fun _ m=>band _ (List.mem_append_left _ (List.mem_of_mem_drop m))) _ t new
  exact pop C t e g

theorem local_routes_of_mixed_band {S : ℕ→Bool}
    (F : Ren H.length K.length (fun x=>S x=true) f) (b3 : 3≤b) (bH : b≤H.length)
    (on : OnRows (fun x=>S x=true) B) (band : MixedBand b B) (mark : ∀ x≥b,S x=true)
    (frontier : ∀ u, b<u → u≤H.length → ∃ c≤b,safeCut H K S f u=some c) :
    LocalRoutes H K (fun x=>S x=true) f (K++B.map (mapRow f)) := by
  intro C r form seen inside active v U cp vu wu onU
  have e : B.map (mapRow f)=(C++[r]).map (mapRow f) := by
    apply List.append_cancel_left (as:=K)
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using form
  have same := marked_pat_map_inj F on active e
  have bandC : MixedBand b (C++[r]) := same ▸ band
  have row := rowAt_last v
  have inH : H.length<cutLo r := by
    by_contra! old
    have h := active r (by simp) (cutLo r) (end_mem (by omega) row.step_fits)
    change K.length<fromEnd (r.1.map f) (r.2+2) at inside
    rw [F.last] at inside
    exact inside.not_ge (F.low h old)
  have kindTarget : Raw.kind (K++C.map (mapRow f)++[mapRow f r])=.M := by
    rw [form] at seen
    unfold Raw.case at seen
    split at seen
    · contradiction
    split at seen
    · contradiction
    exact seen
  have kindSource := (kind_map F (active r (by simp))).symm.trans kindTarget
  have sourceCase : Raw.case (H++C++[r])=.M := by
    unfold Raw.case
    rw [if_neg (by simp only [List.length_append,List.length_singleton];have := F.baseLen;omega),
      cp,if_neg (by simp),kindSource]
  exact mixed_band_demands F vu wu onU (mixed_band_copied v bandC inH bH b3 sourceCase cp) mark frontier

/-- From a ranked native donor, the entire internal test region is
accessible in the changed context. A single fixed frontier covers all future internal demands even
with canonical limits interleaved among moving copies. -/
theorem mixed_test_accessible_by_guards
    (F : Ren H.length K.length L f) (b3 : 3≤b) (bH : b≤H.length)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (band : MixedBand b B) (marked : L b)
    (guard : ∀ C, OnRows L C → MixedBand b C → LocalRoutes H K L f (K++C.map (mapRow f)))
    (rank : Ranked (H++B)) :
    Acc (TestStep K) (K++B.map (mapRow f)) := by
  have flo : f b≤K.length := F.low marked bH
  have fhi : 3≤f b := F.big marked b3
  have go : ∀ X, Acc (TransGen (StepR rawStep)) X →
    ∀ D, X=H++D → Valid X → Stable X → Valid (K++D.map (mapRow f)) →
    OnRows L D → MixedBand b D → Acc (TestStep K) (K++D.map (mapRow f)) := by
    intro X acc
    induction acc with
    | intro X ax ih =>
      intro D eq valid stable out cover bd
      subst X
      have ranked := (ranked_iff_acc valid).mpr (acc_transGen_iff.mp (.intro _ ax))
      refine Acc.intro _ ?_
      intro Y st
      have paid : DemandedTestStep H K L f Y (K++D.map (mapRow f)) := by
        rcases st with inner|pop
        · exact .inl ⟨inner,guard D cover bd⟩
        exact .inr pop
      obtain ⟨U,eq,lt,vu,su,wu,markedU⟩ :=
        demanded_test_counterpart F valid out stable left right cover ranked paid
      obtain ⟨T,pushed,bandT⟩ := test_mixed_band_preserved out right flo fhi
        ((mixed_band_map_iff F marked cover).mpr bd) st
      have Tform := List.append_cancel_left (eq.symm.trans pushed)
      have bandU := (mixed_band_map_iff F marked markedU).mp (Tform.symm ▸ bandT)
      rw [eq]
      exact ih _ lt U rfl vu su (eq ▸ wu) markedU bandU
  exact go _ (acc_transGen_iff.mpr ((ranked_iff_acc v).mp rank)) B rfl v source w on band

theorem mixed_test_accessible {S : ℕ→Bool}
    (F : Ren H.length K.length (fun x=>S x=true) f) (b3 : 3≤b) (bH : b≤H.length)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows (fun x=>S x=true) B) (band : MixedBand b B) (mark : ∀ x≥b,S x=true)
    (frontier : ∀ u, b<u → u≤H.length → ∃ c≤b,safeCut H K S f u=some c)
    (rank : Ranked (H++B)) :
    Acc (TestStep K) (K++B.map (mapRow f)) :=
  mixed_test_accessible_by_guards F b3 bH v w source left right on band (mark b le_rfl)
    (fun _ tracked mixed=>local_routes_of_mixed_band F b3 bH tracked mixed mark frontier) rank

theorem mixed_external_failure {S : ℕ→Bool}
    (F : Ren H.length K.length (fun x=>S x=true) f) (b3 : 3≤b) (bH : b≤H.length)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (target : Stable (K++B.map (mapRow f))) (left : Stable H) (right : Stable K)
    (on : OnRows (fun x=>S x=true) B) (band : MixedBand b B) (mark : ∀ x≥b,S x=true)
    (frontier : ∀ u, b<u → u≤H.length → ∃ c≤b,safeCut H K S f u=some c)
    (rank : Ranked (H++B)) (oldRank : A K) (bad : ¬A (K++B.map (mapRow f))) :
    ∃ D t Y, ReflTransGen (TestStep K) (K++D++[t]) (K++B.map (mapRow f)) ∧
      Valid (K++D++[t]) ∧ Stable (K++D++[t]) ∧ A (K++D) ∧ ¬A (K++D++[t]) ∧
      StepR rawStep Y (K++D++[t]) ∧ ¬A Y ∧
      ((Raw.case (K++D++[t])=.M ∧ cutLo t≤K.length) ∨
       (Raw.case (K++D++[t])=.limit ∧ src t≤K.length)) := by
  have kLen : 2≤K.length := by have := F.le;have := F.baseLen;omega
  exact external_failure_of_test_acc kLen w target ⟨_,rfl⟩
    (mixed_test_accessible F b3 bH v w source left right on band mark frontier rank) oldRank bad

#print axioms mixed_external_failure
#print axioms mixed_test_accessible
#print axioms mixed_band_map_iff
#print axioms mixed_band_demands
#print axioms mixed_band_copied
#print axioms mixed_band_finish
#print axioms forest_band_map_iff
#print axioms forest_no_gap
#print axioms forest_not_M
#print axioms mixed_copied_row
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
