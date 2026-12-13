import LogicUnity.Lanes.AstraA8.HistorySeamFrontier

/-! Keep the native suffix in an address band above a paid old
frontier. No individual future internal completion needs to be
assumed in advance. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H K B D : Pat} {L : ℕ→Prop} {f : ℕ→ℕ} {b : ℕ} {q : R}

/-- The suffix uses zero and addresses at or above the protected band. -/
def Band (b : ℕ) (B : Pat) : Prop := OnRows (fun x=>x=0 ∨ b≤x) B

private theorem band_lower {i : ℕ} (v : RowAt i q) (su : suitable q.1=true)
    (namesInBand : ∀ x∈q.1,x=0 ∨ b≤x) : b≤gapLo q := by
  obtain ⟨sz,step⟩ := suitable_size v su
  have h : q.2-1<q.1.length := by omega
  have h0 : 0<q.1.length := by omega
  have positive := (List.pairwise_iff_getElem.mp v.increasing) 0 (q.2-1) h0 h (by omega)
  unfold gapLo
  rw [List.getD_eq_getElem _ _ h]
  exact (namesInBand _ (List.getElem_mem h)).resolve_left (by omega)

private theorem band_action {n x : ℕ} (v : RowAt n q) (byTags : ∀ z∈q.1,z=0 ∨ b≤z)
    (cut : b≤cutLo q) (bx : x=0 ∨ b≤x) (hit : ∃ y,apEntry q.1 q.2 x=some y) :
    act q x=0 ∨ b≤act q x := by
  obtain ⟨y,e⟩ := hit
  by_cases low : x<hd q
  · rwa [Loose.fix v low]
  by_cases below : x<cutLo q
  · have allowed := ((Wide.dispatch v).mp e).1
    have m : x∈inputs q := by
      rcases allowed.2 with fixed|named|inside
      · exact (low fixed).elim
      · exact named
      omega
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem m
    have ar : j<arity q := by rwa [(lengths v).1] at hj
    have jfit : j<q.1.length := by unfold arity at ar;omega
    have h : q.1.getD j 0=x := by
      rw [List.getD_eq_getElem _ _ jfit]
      exact (List.getElem_take (h:=hj)).symm.trans eq
    have t := (named v ar).2.2.2.2.2.2
    rw [h,e,Option.some.injEq] at t
    rw [act_eq v e,t]
    have k : q.2+j<q.1.length := by unfold arity at ar;omega
    rw [List.getD_eq_getElem _ _ k]
    exact byTags _ (List.getElem_mem k)
  right
  rw [act,if_neg below]
  omega

theorem band_copied (v : Valid (H++B++[q])) (band : Band b (B++[q]))
    (inside : H.length<cutLo q) (bH : b≤H.length)
    (cp : copied (H++B++[q])=some (H++D)) : Band b D := by
  have size : 2≤(H++B).length := by
    have := v.base_len
    unfold copied at cp
    split at cp
    · contradiction
    simp only [List.length_append,List.length_singleton] at *
    omega
  have fit := fits_of_copy_pos v (by omega) size (by rw [cp]; simp)
  have e := copied_of_fits_pos v (by omega) size fit
  have same := Option.some.inj (cp.symm.trans e)
  rw [List.append_assoc] at same
  have suffix := List.append_cancel_left same
  subst D
  intro r mr x mx
  rcases List.mem_append.mp mr with inherited|new
  · exact band _ (List.mem_append_left _ inherited) _ mx
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp new
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
  have inB : t∈B := by
    unfold spanRows at mt
    rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append] at mt
    exact List.mem_of_mem_drop (List.mem_of_mem_take mt)
  exact band_action (rowAt_last v) (band _ (by simp)) (by omega)
    (band _ (List.mem_append_left _ inB) _ my) (fit _ mt _ my)

theorem band_finish (v : Valid (H++B)) (s : Stable H) (band : Band b B) (bH : b≤H.length) :
    Band b ((finish (H++B)).drop H.length) := by
  rw [finish_block v s,List.drop_left]
  apply sweep_support band (by simp [OnRows])
  · intro r mr su x mx
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem (List.mem_append_right H mr)
    have row := v.rows i hi
    rw [e] at row
    have bounds := gap_bounds row su
    have low := band_lower row su (band _ mr)
    exact .inr (low.trans ((inserted_desc v (by omega : gapHi r≤(H++B).length)).2 _
      (List.mem_reverse.mp mx)).1.le)
  exact fun _ hx=>Or.inr (by omega)

/-- A uniform frontier checks every copied row in the protected
band, irrespective of the size or rank of the new suffix. -/
theorem band_demands {S : ℕ→Bool} (F : Ren H.length K.length (fun x=>S x=true) f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f))) (on : OnRows (fun x=>S x=true) B)
    (band : Band b B) (markBand : ∀ x≥b,S x=true)
    (frontier : ∀ u, b<u → u≤H.length → ∃ c≤b,safeCut H K S f u=some c) :
    DemandedRoutes H K (fun x=>S x=true) f B := by
  apply (demanded_routes_iff_safe_cut F v w on).mpr
  intro r m su
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem (List.mem_append_right H m)
  have row := v.rows i hi
  rw [e] at row
  have bounds := gap_bounds row su
  have low := band_lower row su (band _ m)
  have high : gapHi r≤(H++B).length := by omega
  refine ⟨fun x mx=>markBand x (low.trans ((inserted_desc v high).2 _ (List.mem_reverse.mp mx)).1.le),?_⟩
  split
  next => trivial
  next u U eq =>
    have route := (names_iff v bounds.1 high).mp rfl
    obtain ⟨old,past,_,_,_⟩ := firstOld_native bounds.1 route eq
    obtain ⟨c,h,fc⟩ := frontier u (low.trans_lt past) old
    exact ⟨c,h.trans low,fc⟩

private theorem marked_nat_list_inj (F : Ren H.length K.length L f) {A B : Row}
    (sa : ∀ x∈A,L x) (sb : ∀ x∈B,L x) (same : A.map f=B.map f) : A=B := by
  induction A generalizing B with
  | nil => simpa using same
  | cons a A ih =>
    cases B with
    | nil => simp at same
    | cons b B =>
      simp only [List.map_cons,List.cons.injEq] at same
      have head : a=b := by
        rcases lt_trichotomy a b with l|rfl|g
        · exact ((F.lt (sa _ (by simp)) (sb _ (by simp)) l).ne same.1).elim
        · rfl
        exact ((F.lt (sb _ (by simp)) (sa _ (by simp)) g).ne same.1.symm).elim
      exact congrArg₂ List.cons head
        (ih (fun _ m=>sa _ (List.mem_cons_of_mem _ m)) (fun _ m=>sb _ (List.mem_cons_of_mem _ m)) same.2)

theorem marked_pat_map_inj (F : Ren H.length K.length L f)
    (sb : OnRows L B) (sd : OnRows L D) (same : B.map (mapRow f)=D.map (mapRow f)) :
    B=D := by
  induction B generalizing D with
  | nil => simpa using same
  | cons t B ih =>
    cases D with
    | nil => simp at same
    | cons u D =>
      simp only [List.map_cons,List.cons.injEq] at same
      have p : t.1.map f=u.1.map f := congrArg Prod.fst same.1
      have q := congrArg (fun z : R=>z.2) same.1
      change t.2=u.2 at q
      have h : t=u := Prod.ext (marked_nat_list_inj F (sb _ (by simp)) (sd _ (by simp)) p) q
      exact congrArg₂ List.cons h
        (ih (fun _ m=>sb _ (List.mem_cons_of_mem _ m)) (fun _ m=>sd _ (List.mem_cons_of_mem _ m)) same.2)

theorem band_map_iff (F : Ren H.length K.length L f) (mark : L b) (on : OnRows L B) :
    Band (f b) (B.map (mapRow f)) ↔ Band b B := by
  constructor
  · intro band r mr x mx
    have img : f x=0 ∨ f b≤f x :=
      band _ (List.mem_map_of_mem mr) _ (List.mem_map_of_mem mx)
    rcases img with zero|bound
    · exact .inl (Ren.base_preimage F (on _ mr _ mx) (by omega) zero)
    right
    by_contra! below
    exact (F.lt (on _ mr _ mx) mark below).not_ge bound
  intro source t mt y my
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mt
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  rcases source _ mr _ mx with rfl|bound
  · exact .inl (F.fix _ (by omega))
  rcases bound.eq_or_lt with rfl|lt
  · exact .inr le_rfl
  exact .inr (F.lt mark (on _ mr _ mx) lt).le

theorem test_band_preserved {Y : Pat} (v : Valid (K++B)) (stableK : Stable K)
    (low : b≤K.length) (high : 3≤b) (band : Band b B)
    (step : TestStep K Y (K++B)) : ∃ D,Y=K++D ∧ Band b D := by
  have pop (C : Pat) (t : R) (e : K++B=K++C++[t]) (g : Y=K++C) :
      ∃ D,Y=K++D ∧ Band b D := by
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
      exact band_finish (copied_valid valid cp) stableK (band_copied valid band inner low cp) low
    have body := List.append_cancel_left (show K++B=K++(C++[t]) from by simpa only [List.append_assoc] using e)
    subst B t
    have hit : 1∈(([0,1,2,p,a,d],3) : R).1 := by simp
    have impossible := band _ (List.mem_append_right C (by simp)) _ hit
    omega
  exact pop C t e g

theorem local_routes_of_band {S : ℕ→Bool}
    (F : Ren H.length K.length (fun x=>S x=true) f) (bH : b≤H.length)
    (on : OnRows (fun x=>S x=true) B) (band : Band b B) (mark : ∀ x≥b,S x=true)
    (frontier : ∀ u, b<u → u≤H.length → ∃ c≤b,safeCut H K S f u=some c) :
    LocalRoutes H K (fun x=>S x=true) f (K++B.map (mapRow f)) := by
  intro C r form _ inside active v U cp vu wu onU
  have e : B.map (mapRow f)=(C++[r]).map (mapRow f) := by
    apply List.append_cancel_left (as:=K)
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using form
  have same := marked_pat_map_inj F on active e
  have bandC : Band b (C++[r]) := same ▸ band
  have row := rowAt_last v
  have inH : H.length<cutLo r := by
    by_contra! old
    have h := active r (by simp) (cutLo r) (end_mem (by omega) row.step_fits)
    change K.length<fromEnd (r.1.map f) (r.2+2) at inside
    rw [F.last] at inside
    exact inside.not_ge (F.low h old)
  exact band_demands F vu wu onU (band_copied v bandC inH bH cp) mark frontier

/-- From a ranked native donor, the entire internal test region is
accessible in the changed context. A single fixed frontier and a
preserved lower band discharge all future internal demands. -/
theorem protected_test_accessible {S : ℕ→Bool}
    (F : Ren H.length K.length (fun x=>S x=true) f) (b3 : 3≤b) (bH : b≤H.length)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows (fun x=>S x=true) B) (band : Band b B) (mark : ∀ x≥b,S x=true)
    (frontier : ∀ u, b<u → u≤H.length → ∃ c≤b,safeCut H K S f u=some c)
    (rank : Ranked (H++B)) :
    Acc (TestStep K) (K++B.map (mapRow f)) := by
  have marked : S b=true := mark b le_rfl
  have flo : f b≤K.length := F.low marked bH
  have fhi : 3≤f b := F.big marked b3
  have go : ∀ X, Acc (TransGen (StepR rawStep)) X →
    ∀ D, X=H++D → Valid X → Stable X → Valid (K++D.map (mapRow f)) →
    OnRows (fun x=>S x=true) D → Band b D → Acc (TestStep K) (K++D.map (mapRow f)) := by
    intro X acc
    induction acc with
    | intro X ax ih =>
      intro D eq valid stable out cover bd
      subst X
      have ranked := (ranked_iff_acc valid).mpr (acc_transGen_iff.mp (.intro _ ax))
      refine Acc.intro _ ?_
      intro Y st
      have paid : DemandedTestStep H K (fun x=>S x=true) f Y (K++D.map (mapRow f)) := by
        rcases st with inner|pop
        · exact .inl ⟨inner,local_routes_of_band F bH cover bd mark frontier⟩
        exact .inr pop
      obtain ⟨U,eq,lt,vu,su,wu,markedU⟩ :=
        demanded_test_counterpart F valid out stable left right cover ranked paid
      obtain ⟨T,pushed,bandT⟩ := test_band_preserved out right flo fhi
        ((band_map_iff F marked cover).mpr bd) st
      have Tform := List.append_cancel_left (eq.symm.trans pushed)
      have bandU := (band_map_iff F marked markedU).mp (Tform.symm ▸ bandT)
      rw [eq]
      exact ih _ lt U rfl vu su (eq ▸ wu) markedU bandU
  exact go _ (acc_transGen_iff.mpr ((ranked_iff_acc v).mp rank)) B rfl v source w on band

/-- Match the predecessor while it is strictly inside the band.
At the exit, the two predecessors may be completely different, as
long as neither remains above its corresponding cutoff. -/
def ClippedArchive (H K : Pat) (f : ℕ→ℕ) (b : ℕ) : Prop :=
  ∀ x, b<x → x≤H.length →
    (b<predecessor H x → predecessor K (f x)=f (predecessor H x)) ∧
    (predecessor H x≤b → predecessor K (f x)≤f b)

theorem clipped_archive_frontier {S : ℕ→Bool}
    (F : Ren H.length K.length (fun x=>S x=true) f)
    (v : Valid H) (w : Valid K) (mark : ∀ x≥b,S x=true)
    (clip : ClippedArchive H K f b) :
    ∀ u, b<u → u≤H.length → ∃ c≤b,safeCut H K S f u=some c := by
  have route : ∀ T x, b<x → x≤H.length → Wide.Path H b x T →
      Wide.Path K (f b) (f x) (T.map f) := by
    intro T
    induction T with
    | nil =>
      intro x low hi e
      exact (clip x low hi).2 e
    | cons y T ih =>
      intro x low hi e
      have yH : y≤H.length := by rw [←e.1];exact (predecessor_lt v (by omega) hi).le.trans hi
      exact ⟨((clip x low hi).1 (e.1.symm ▸ e.2.1)).trans (congrArg f e.1),
        F.lt (mark b le_rfl) (mark y e.2.1.le) e.2.1,ih y e.2.1 yH e.2.2⟩
  intro u low hi
  apply (safeCut_iff F v w (mark u low.le) (mark b le_rfl) low hi).mp
  have native := (path_iff v low hi le_rfl).mpr (rfl : inserted H b u=inserted H b u)
  have target := route (inserted H b u) u low hi native
  have hiF := F.low (mark u low.le) hi
  exact ⟨fun x h=>mark x ((inserted_desc v hi).2 _ h).1.le,
    (path_iff w (F.lt (mark b le_rfl) (mark u low.le) low) hiF le_rfl).mp target⟩

theorem protected_external_failure {S : ℕ→Bool}
    (F : Ren H.length K.length (fun x=>S x=true) f) (b3 : 3≤b) (bH : b≤H.length)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (target : Stable (K++B.map (mapRow f))) (left : Stable H) (right : Stable K)
    (on : OnRows (fun x=>S x=true) B) (band : Band b B) (mark : ∀ x≥b,S x=true)
    (frontier : ∀ u, b<u → u≤H.length → ∃ c≤b,safeCut H K S f u=some c)
    (rank : Ranked (H++B)) (oldRank : A K) (bad : ¬A (K++B.map (mapRow f))) :
    ∃ D t Y, ReflTransGen (TestStep K) (K++D++[t]) (K++B.map (mapRow f)) ∧
      Valid (K++D++[t]) ∧ Stable (K++D++[t]) ∧ A (K++D) ∧ ¬A (K++D++[t]) ∧
      StepR rawStep Y (K++D++[t]) ∧ ¬A Y ∧
      ((Raw.case (K++D++[t])=.M ∧ cutLo t≤K.length) ∨
       (Raw.case (K++D++[t])=.limit ∧ src t≤K.length)) := by
  have kLen : 2≤K.length := by have := F.le;have := F.baseLen;omega
  exact external_failure_of_test_acc kLen w target ⟨_,rfl⟩
    (protected_test_accessible F b3 bH v w source left right on band mark frontier rank) oldRank bad

#print axioms protected_external_failure
#print axioms clipped_archive_frontier
#print axioms local_routes_of_band
#print axioms protected_test_accessible
#print axioms band_copied
#print axioms band_finish
#print axioms band_demands
#print axioms marked_pat_map_inj
#print axioms band_map_iff
#print axioms test_band_preserved
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
