import LogicUnity.CrossRepo.DotLongPortCopy

namespace LogicUnity.CrossRepo.DotLongPortExposure
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawBLPWellFormed

theorem entry_eq_iff {t : Row×ℕ} {n a b y : ℕ} (tag : RowAt n t)
    (ha : apEntry t.1 t.2 a = some y) (hb : apEntry t.1 t.2 b = some y) :
    a=b := by
  rcases lt_trichotomy a b with lt|eq|gt
  · have q := apEntry_strict tag.increasing tag.step_pos tag.step_fits lt ha hb
    omega
  · exact eq
  · have q := apEntry_strict tag.increasing tag.step_pos tag.step_fits gt hb ha
    omega

theorem entry_reflect_lt {t : Row×ℕ} {n a b y z : ℕ} (tag : RowAt n t)
    (ha : apEntry t.1 t.2 a = some y) (hb : apEntry t.1 t.2 b = some z)
    (lt : y<z) : a<b := by
  rcases lt_trichotomy a b with h|h|h
  · exact h
  · subst b
    rw [ha] at hb
    have eq := Option.some.inj hb
    omega
  · have q := apEntry_strict tag.increasing tag.step_pos tag.step_fits h hb ha
    omega

theorem fresh_parent_copy {P Q : Pat} (vp : Valid P) (vq : Valid Q) {t : Row×ℕ}
    (tag : RowAt P.length t) (run : copiedWith P t.1 t.2 = some Q)
    {v : ℕ} (fresh : P.length ≤ v) (bound : v ≤ Q.length) :
    ∃ b, 0 < b ∧ b ≤ P.length ∧
      apEntry t.1 t.2 b = some v ∧
      apEntry t.1 t.2 (predecessor P b) = some (predecessor Q v) := by
  obtain ⟨C,eq,rel⟩ := copy_view run
  have npos : 0<P.length := by have := vp.base_len; omega
  have lp : P.dropLast.length=P.length-1 := List.length_dropLast
  let k := v-P.length
  have kc : k<C.length := by
    rw [eq,List.length_append,lp] at bound
    dsimp [k]
    omega
  have ks : k<(spanRows P t).length := by rw [rel.length_eq]; exact kc
  obtain ⟨j,jEq⟩ := span_get k ks
  let b := cutLo t+k
  have positive : 0<cutLo t := by
    change (if t.1.length<t.2+2 ∨ cutLo t<1 then none else
      (optMap (remap t) (spanRows P t)).map (P.dropLast++·))=some Q at run
    split at run
    · contradiction
    · omega
  have bb : 0<b := by dsimp [b]; omega
  have j' : cutLo t-1+k=b-1 := by dsimp [b]; omega
  have bp : b ≤ P.length := by dsimp [b]; omega
  have bf : b-1<P.length := by omega
  have qf : v-1<Q.length := by omega
  have matchS : (spanRows P t)[k]=P[b-1] := by
    rw [jEq]
    congr
  have matchQ : Q[v-1]=C[k] := by
    have ix : v-1-P.dropLast.length=k := by rw [lp]; dsimp [k]; omega
    subst Q
    rw [List.getElem_append_right (by rw [lp]; omega)]
    simp only [ix]
  have relGet := rel.get ks kc
  change remap t (spanRows P t)[k] = some C[k] at relGet
  rw [matchS,←matchQ] at relGet
  change remap t P[b-1]=some Q[v-1] at relGet
  unfold remap at relGet
  cases e : ap P[b-1].1 t.1 t.2 with
  | none => simp [e] at relGet
  | some u =>
    have eRow : (u,P[b-1].2)=Q[v-1] := by simpa [e] using relGet
    have e1 : u=Q[v-1].1 := congrArg Prod.fst eRow
    rw [e1] at e
    have src := vp.rows (b-1) bf
    have orig := ap_fromEnd e (show 0<2 by decide) (show 2≤P[b-1].1.length by
      have := src.nontrivial; omega)
    have par := ap_fromEnd e (show 0<3 by decide) src.nontrivial
    have dst := vq.rows (v-1) qf
    rw [src.own,dst.own,show b-1+1=b by omega,show v-1+1=v by omega] at orig
    refine ⟨b,bb,bp,orig,?_⟩
    unfold predecessor
    rw [List.getD_eq_getElem _ _ bf,List.getD_eq_getElem _ _ qf]
    exact par

/-- A new point inherits the absence of any previously exposed interior
gap from its unique copied source. Its actual parent is transported too. -/
theorem fresh_gapClean_copy {P Q : Pat} (vp : Valid P) (vq : Valid Q)
    {t : Row×ℕ} (tag : RowAt P.length t)
    (run : copiedWith P t.1 t.2 = some Q)
    {v b : ℕ} (fresh : P.length ≤ v)
    (eb : apEntry t.1 t.2 b=some v)
    (ep : apEntry t.1 t.2 (predecessor P b)=some (predecessor Q v))
    (clean : GapClean P b) : GapClean Q v := by
  intro x low hi seen
  obtain ⟨C,eq,rel⟩ := copy_view run
  obtain ⟨r,hr,hx,hv⟩ := seen
  rw [eq,List.mem_append] at hr
  rcases hr with pre|post
  · have seen0 : Seen P.dropLast x v := ⟨r,pre,hx,hv⟩
    have vp0 := vp.dropLast
    obtain ⟨j,hj,ej⟩ := List.getElem_of_mem pre
    have hj' : j<P.length := by simp only [List.length_dropLast] at hj; omega
    have e' := (List.dropLast_prefix P).getElem hj
    rw [e'] at ej
    rw [←ej] at hv
    have le := row_bound (vp.rows j hj') hv
    simp only [List.length_dropLast] at hj
    omega
  · obtain ⟨s,hs,m⟩ := paired_mem rel post
    unfold remap at m
    cases aE : ap s.1 t.1 t.2 with
    | none => simp [aE] at m
    | some u =>
      have eRow : (u,s.2)=r := by simpa [aE] using m
      subst r
      obtain ⟨a,ha,ea⟩ := map_active_preimage aE hx
      obtain ⟨b',hb',eb'⟩ := map_active_preimage aE hv
      have e := entry_eq_iff tag eb' eb
      subst b'
      exact clean a (entry_reflect_lt tag ep ea low)
        (entry_reflect_lt tag ea eb hi) ⟨s,span_mem hs,ha,hb'⟩

#print axioms fresh_parent_copy
#print axioms fresh_gapClean_copy
end LogicUnity.CrossRepo.DotLongPortExposure
