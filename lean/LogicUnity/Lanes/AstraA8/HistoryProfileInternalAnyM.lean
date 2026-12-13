import LogicUnity.Lanes.AstraA8.HistoryProfileInternalLimit
import LogicUnity.Lanes.AstraA8.HistoryDemandedRoutes

/-! The archived internal M transport uses a positive cut, not a
high head. Thus base-moving transient callers are included. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
open LogicUnity.Lanes.AstraA8.Wide
variable {H K B Z : Pat} {L : ℕ→Prop} {f : ℕ→ℕ} {r : R}

theorem copied_form_pos (v : Valid (Z++[r])) (h : 0<cutLo r) (len : 2≤Z.length) :
    copied (Z++[r])=(optMap (remap r) (spanRows Z r)).map (Z++·) := by
  have t := rowAt_last v
  have b := cuts t
  have fit := t.step_fits
  obtain ⟨a,l⟩ := r
  rw [copied_concat (by omega)]
  change (if a.length<l+2 ∨ cutLo (a,l)<1 then none else
    (optMap (remap (a,l)) (spanRows (Z++[(a,l)]) (a,l))).map ((Z++[(a,l)]).dropLast++·))=_
  change l+2≤a.length at fit
  rw [if_neg (by omega),span_snoc (by omega) b.1 b.2,List.dropLast_concat]

theorem fits_of_copy_pos (v : Valid (Z++[r])) (h : 0<cutLo r) (len : 2≤Z.length)
    (e : copied (Z++[r])≠none) : Fits r (spanRows Z r) := by
  rw [copied_form_pos v h len] at e
  cases a : optMap (remap r) (spanRows Z r) with
  | none => simp [a] at e
  | some W =>
    intro t ht
    obtain ⟨u,hu⟩ := opt_forall a t ht
    obtain ⟨z,hz,_⟩ := Option.map_eq_some_iff.mp hu
    unfold ap at hz
    split at hz
    · contradiction
    exact opt_forall hz

theorem copied_of_fits_pos (v : Valid (Z++[r])) (h : 0<cutLo r) (len : 2≤Z.length)
    (a : Fits r (spanRows Z r)) :
    copied (Z++[r])=some (Z++(spanRows Z r).map (mapRow (act r))) := by
  rw [copied_form_pos v h len]
  have t := rowAt_last v
  have fit := t.step_fits
  have e : optMap (remap r) (spanRows Z r)=some ((spanRows Z r).map (mapRow (act r))) := by
    apply optMap_eq_map
    intro q hq
    unfold remap ap
    erw [if_neg (show ¬(r.1.length<r.2+2 ∨ cutLo r=0) by omega)]
    rw [optMap_eq_map (g:=act r) (by
      intro x hx
      obtain ⟨y,hy⟩ := a q hq x hx
      rwa [act_eq t hy])]
    rfl
  rw [e];rfl

theorem Ren.base_preimage (F : Ren H.length K.length L f)
    {x b : ℕ} (sup : L x) (lo : b≤2) (e : f x=b) : x=b := by
  by_cases sm : x≤2
  · rwa [F.fix _ sm] at e
  have big := F.big sup (by omega)
  omega

theorem kind_map (F : Ren H.length K.length L f) (on : ∀ x∈r.1,L x) :
    Raw.kind (K++B.map (mapRow f)++[mapRow f r])=Raw.kind (H++B++[r]) := by
  have hLen : 2≤(H++B).length := by rw [List.length_append];have := F.baseLen;omega
  have kLen : 2≤(K++B.map (mapRow f)).length := by
    rw [List.length_append];have := F.baseLen;have := F.le;omega
  have test : (r.1.map f).take 3=[0,1,2] ↔ r.1.take 3=[0,1,2] := by
    rw [←List.map_take]
    constructor
    · intro e
      simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at e
      obtain ⟨x,X,r1,x0,y,Y,r2,y1,z,Z,r3,z2,r4⟩ := e
      subst Z Y X
      have inR : ∀ a∈[x,y,z],L a := by rw [←r1];exact fun _ m=>on _ (List.mem_of_mem_take m)
      rw [r1,Ren.base_preimage F (inR _ (by simp)) (by decide) x0,
        Ren.base_preimage F (inR _ (by simp)) (by decide) y1,
        Ren.base_preimage F (inR _ (by simp)) (by decide) z2]
    intro b
    rw [b]
    simp [F.fix]
  obtain ⟨s,k⟩ := r
  rw [kind_concat (show (K++B.map (mapRow f)).length≠1 by omega),
    kind_concat (show (H++B).length≠1 by omega)]
  simp only [mapRow,List.length_map,test]

theorem internal_M_by_routes (F : Ren H.length K.length L f)
    (v : Valid (H++B++[r])) (w : Valid (K++B.map (mapRow f)++[mapRow f r]))
    (left : Stable H) (right : Stable K) (on : OnRows L (B++[r]))
    (inner : H.length<cutLo r)
    (fit : Fits (mapRow f r) (spanRows (K++B.map (mapRow f)) (mapRow f r)))
    (tested : ∀ U, copied (H++B++[r])=some (H++U) → Valid (H++U) →
      Valid (K++U.map (mapRow f)) → OnRows L U → DemandedRoutes H K L f U) :
    ∃ D, M (H++B++[r])=some (H++D) ∧
      M (K++B.map (mapRow f)++[mapRow f r])=some (K++D.map (mapRow f)) ∧
      OnRows L D := by
  obtain ⟨native,align⟩ := F.mirror v on inner fit
  have hLen : 2≤(H++B).length := by rw [List.length_append];have := F.baseLen;omega
  have kLen : 2≤(K++B.map (mapRow f)).length := by
    rw [List.length_append];have := F.baseLen;have := F.le;omega
  have target : K.length<cutLo (mapRow f r) := by
    change K.length<fromEnd (r.1.map f) (r.2+2)
    rw [F.last]
    change K.length<f (cutLo r)
    rw [F.shift _ inner]
    have := F.le
    omega
  let V := B++(spanRows (H++B) r).map (mapRow (act r))
  have cp : copied (H++B++[r])=some (H++V) := by
    rw [copied_of_fits_pos v (by omega) hLen native,List.append_assoc]
  have cq : copied (K++B.map (mapRow f)++[mapRow f r])=some (K++V.map (mapRow f)) := by
    unfold V
    rw [copied_of_fits_pos w (by omega) kLen fit,align,List.append_assoc,List.map_append]
  have row := rowAt_last v
  have sup : OnRows L V := by
    intro t mt x mx
    rcases List.mem_append.mp mt with m|m
    · exact on _ (List.mem_append_left _ m) _ mx
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
    by_cases lo : act r y≤H.length
    · have eq := (external row inner (native.dom _ mu _ my) lo).1
      have mb : u∈B := by
        unfold spanRows at mu
        rw [List.drop_append,List.drop_of_length_le (by omega),List.nil_append] at mu
        exact List.mem_of_mem_drop (List.mem_of_mem_take mu)
      exact eq.symm ▸ on _ (List.mem_append_left _ mb) _ my
    exact F.high _ (by omega)
  obtain ⟨eq,body⟩ := finish_of_demanded_routes F (copied_valid v cp) (copied_valid w cq)
    left right sup (tested _ cp (copied_valid v cp) (copied_valid w cq) sup)
  let D := (finish (H++V)).drop H.length
  have nat : finish (H++V)=H++D := by
    unfold D
    rw [finish_block (copied_valid v cp) left,List.drop_left]
  have pa := (finish_copy v cp).1
  have pb := (finish_copy w cq).1
  rw [eq] at pb
  rw [nat] at pa
  exact ⟨D,pa,pb,body⟩

/-- A full predecessor archive is one sufficient way to pay the
demanded routes. This wrapper retains the persistent-archive API. -/
theorem archived_internal_M_pos (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B++[r])) (w : Valid (K++B.map (mapRow f)++[mapRow f r]))
    (left : Stable H) (right : Stable K) (on : OnRows L (B++[r]))
    (inner : H.length<cutLo r)
    (fit : Fits (mapRow f r) (spanRows (K++B.map (mapRow f)) (mapRow f r))) :
    ∃ D, M (H++B++[r])=some (H++D) ∧
      M (K++B.map (mapRow f)++[mapRow f r])=some (K++D.map (mapRow f)) ∧
      ArchiveMap (H++D) (K++D.map (mapRow f)) f L ∧ OnRows L D := by
  obtain ⟨D,e,g,sup⟩ := internal_M_by_routes F v w left right on inner fit
    (fun _ _ a b c=>demanded_of_archive F old a b c)
  exact ⟨D,e,g,old.append F (M_valid v e) sup,sup⟩

#print axioms internal_M_by_routes
#print axioms copied_of_fits_pos
#print axioms kind_map
#print axioms archived_internal_M_pos
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
