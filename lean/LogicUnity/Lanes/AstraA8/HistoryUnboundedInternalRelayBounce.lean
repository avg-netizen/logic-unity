import LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayPalette

/-! An internal bounce may increase arity relative to
the intermediate relay. It still strictly spends the
*original* interval, unless the donor switches to the
untouched old archive. This survives source stamps. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {K B V : Pat} {q r t z : R} {g : ℕ→ℕ} {n m j : ℕ}

/-- If a supported old read remains on the copied
side and its source is before original input j's
image, both its head and source come from inputs
strictly before j (unless the head dropped below the
original head, excluded here). This gives the strict
bound arity < j in the test itself. -/
theorem sparse_internal_return_loses_original_arity
    (row : RowAt (n+1) q) (high : 3≤hd q) (hName : hd q∈Γ)
    (sup : OnRows (Dom q) V)
    (move : SparseMove Γ (n+1) (V.map (mapRow (act q))) g)
    (jlt : j<arity q)
    (cutName : Names Γ (n+1) (V.map (mapRow (act q))) (act q (q.1.getD j 0)))
    (mt : t∈V) (actual : RowAt m (mapRow (g∘act q) t))
    (lo : g (hd q)≤hd (mapRow (g∘act q) t))
    (moving : hd (mapRow (g∘act q) t)<src (mapRow (g∘act q) t))
    (srcBefore : src (mapRow (g∘act q) t)<g (act q (q.1.getD j 0))) :
    arity (mapRow (g∘act q) t)<j := by
  have pin : g (n+1)-1+1=g (n+1) := by have := move.nonshrinking;omega
  have F := move.ren_comp pin (act_ren row high)
  have on : ∀ x∈t.1, Keep Γ n V (Dom q) (act q) x :=
    mapped_keep (Γ:=Γ) (n:=n) (f:=act q) sup _ mt
  have sz := actual.nontrivial
  have ft := actual.step_fits
  simp only [mapRow,List.length_map] at sz ft
  have th : hd t∈t.1 := by
    unfold hd
    rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have ts : src t∈t.1 := by
    unfold src cutLo fromEnd
    split <;> rw [List.getD_eq_getElem _ _ (by omega)] <;> exact List.getElem_mem _
  have h := on _ th
  have s := on _ ts
  have before : act q (src t)<act q (q.1.getD j 0) := by
    apply (move.ren.cmp s.2 cutName).mp
    change (g∘act q) (src t)<_
    rwa [←F.src _ h]
  have dj : Dom q (q.1.getD j 0) := fun _=>⟨_,(named row jlt).2.2.2.2.2.2⟩
  have nativeBefore := ((act_ren row high).cmp s.1 dj).mp before
  have old := nativeBefore.trans (named row jlt).2.1
  have nativeLo : hd q≤hd t := by
    by_contra! earlier
    rw [F.head] at lo
    change g (hd q)≤g (act q (hd t)) at lo
    have fixed := Loose.fix row earlier
    rw [fixed] at lo
    have hh : Names Γ (n+1) (V.map (mapRow (act q))) (hd t) := fixed ▸ h.2
    exact lo.not_gt (move.lt hh (.inr (.inl hName)) earlier)
  have nativeMove : hd t<src t := by
    rw [F.head,F.src _ h] at moving
    exact (F.cmp h s).mp moving
  have inc := actual.increasing
  change List.Pairwise (·<·) (t.1.map (g∘act q)) at inc
  rw [List.pairwise_map] at inc
  have order : t.1.Pairwise (·<·) := by
    apply inc.imp_of_mem
    intro a b aM bM e
    exact (F.cmp (on _ aM) (on _ bM)).mp e
  obtain ⟨a,b,ab,bl,_,eb,_,bound⟩ :=
    non_earlier_relay_arity_interval row high order ft sz nativeLo nativeMove old (sup _ mt)
  rw [eb] at nativeBefore
  have jT : j<q.1.length := by unfold arity at jlt;omega
  have bT : b<q.1.length := by unfold arity at bl;omega
  rw [List.getD_eq_getElem _ _ bT,List.getD_eq_getElem _ _ jT] at nativeBefore
  have bj : b<j := by
    by_contra! h
    rcases h.eq_or_lt with eq|gt
    · subst b; omega
    exact nativeBefore.not_ge ((List.pairwise_iff_getElem.mp row.increasing j b jT bT gt).le)
  have loss : arity t<j := by omega
  simpa only [arity,mapRow,List.length_map] using loss

/-- Marked version: an internal bounce within the
copied band strictly decreases the original arity
budget, even if it increased relative to the relay.
The other branch identifies the actual old donor
past the relay's lower cut, with its original stamp.
The mark does not depend on how long the following
native continuation took to expose the return. -/
theorem marked_return_loses_original_arity_or_archive
    (row : RowAt (n+1) q) (high : 3≤hd q) (hName : hd q∈Γ)
    (sup : OnRows (Dom q) V)
    (move : SparseMove Γ (n+1) (V.map (mapRow (act q))) g)
    (jlt : j<arity q)
    (cutName : Names Γ (n+1) (V.map (mapRow (act q))) (act q (q.1.getD j 0)))
    (v : Valid K) (placed : Valid (K++B))
    (copies : B⊆V.map (mapRow (g∘act q)))
    (rCut : cutLo r=g (act q (q.1.getD j 0))) (pos : 0<cutLo r)
    {p b : ℕ} {shape : Stamp} (origin : Unbounded.ActualDonorOrigin (K++B) r p b shape)
    (above : g (hd q)≤b) (moving : b<p) (old : p<cutLo r) :
    shape.1-(shape.2.1+2)<j ∨
      ∃ z∈K.drop (cutLo r-1),src z=p ∧ hd z=b ∧ stamp z=shape := by
  obtain ⟨z,mz,eS,eH,eStamp⟩ := origin
  rcases List.mem_append.mp (sub_span mz) with oldRow|new
  · have low : cutLo r≤fromEnd z.1 2 := by
      obtain ⟨k,kl,rfl⟩ := List.getElem_of_mem mz
      obtain ⟨d,e⟩ := span_get k kl
      rw [e,(placed.rows _ d).own]
      omega
    exact .inr ⟨z,Five.in_drop v oldRow low,eS,eH,eStamp⟩
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (copies new)
  obtain ⟨i,tag⟩ := row_mem placed (sub_span mz)
  have loss := sparse_internal_return_loses_original_arity row high hName sup move jlt cutName
    mt tag (eH.symm ▸ above) (eH.symm ▸ eS.symm ▸ moving)
    (by rwa [rCut,←eS] at old)
  exact .inl (eStamp ▸ loss)

#print axioms sparse_internal_return_loses_original_arity
#print axioms marked_return_loses_original_arity_or_archive

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
