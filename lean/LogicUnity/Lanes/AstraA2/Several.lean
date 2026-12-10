import LogicUnity.Lanes.AstraA2.Witness

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA

/-- The initial term may be any old tail term. New roots may contain a pair
of bare K children under one marker, with an optional final leaf on that root. -/
inductive Several
  | start (t : TailTerm)
  | forest (p : Several) (x : U5) (hx : Top5 x)
  | double (p : Several)
  | crown (p : Several)

def Several.extra : Several → Pat
  | .start t => t.rows.drop 2
  | .forest p x _ => let R := p.extra; R ++ enc5 x 0 0 0 ((base ++ R).length+1)
  | .double p => let R := p.extra; R ++ doubleBlock ((base ++ R).length+1)
  | .crown p => let R := p.extra; R ++ crowned ((base ++ R).length+1)

def Several.rows (x : Several) : Pat := base ++ x.extra

noncomputable def Several.value : Several → O
  | .start t => t.value
  | .forest p x _ => p.value + t5 x
  | .double p => p.value + siblingOrdinal
  | .crown p => p.value + siblingOrdinal*ω

theorem start_rows (t : TailTerm) : (Several.start t).rows = t.rows := by
  cases t <;> simp [Several.rows,Several.extra,TailTerm.rows,tailPat,pat5,base]

private theorem stable_old (t : TailTerm) : Stable t.rows := by
  have hs : Stable (base ++ []) := stable_of_local (by decide)
  cases t with
  | core x hx => simpa [TailTerm.rows,graft,pat5,base] using stable_graft hs hx
  | tail r i l k hr hi hl hk =>
    apply stable_append_unsuitable
    · simpa [graft,pat5,base] using stable_graft hs (atSite_top hr hi (WfF5.trc hl hk))
    · simp [markerIndex,nodeRow,suitable]

theorem Several.rank (p : Several) : Stable p.rows ∧ HasRankRaw p.rows p.value := by
  induction p with
  | start t =>
    rw [start_rows]
    exact ⟨stable_old t,(t.rank_iff _).2 rfl⟩
  | forest p x hx ih =>
    simp only [rows,extra,value,← List.append_assoc]
    exact ⟨stable_graft ih.1 hx,rank_graft ih.1 ih.2 hx⟩
  | double p ih =>
    simp only [rows,extra,value,← List.append_assoc]
    exact ⟨stable_double ih.1 rfl,rank_doubleBlock ih.1 ih.2 rfl⟩
  | crown p ih =>
    simp only [rows,extra,value,← List.append_assoc]
    refine ⟨?_,rank_crowned ih.1 ih.2 rfl⟩
    rw [crowned,← List.append_assoc]
    apply stable_append_unsuitable (stable_double ih.1 rfl)
    simp [nodeRow,suitable]

theorem Several.rank_iff (p : Several) (α : O) : HasRankRaw p.rows α ↔ α = p.value :=
  ⟨fun h => hasRankRaw_unique h p.rank.2,fun e => e ▸ p.rank.2⟩

noncomputable def ceiling : O := (siblingOrdinal*ω)*ω

private theorem crown_lt_ceiling : siblingOrdinal*ω < ceiling := by
  have H := mul_lt_mul_of_pos_left one_lt_omega0 (zero_le.trans_lt above_lambda)
  simpa [ceiling] using H

private theorem principal_ceiling : IsPrincipal (· + ·) ceiling := by
  have he : ω ^ siblingOrdinal = siblingOrdinal := sibling_least.1 0
  have e : ceiling = ω ^ ((siblingOrdinal+1)+1) := by
    rw [opow_add_one,opow_add_one,he,ceiling]
  rw [e]; exact isPrincipal_add_omega0_opow _

theorem Several.lt_ceiling (p : Several) : p.value < ceiling := by
  have hl := above_lambda.trans crown_lt_ceiling
  induction p with
  | start t => exact (tailTerm_upper t).trans_lt hl
  | forest p x _ ih => exact principal_ceiling ih ((u5_bound x).1.trans hl)
  | double p ih => exact principal_ceiling ih hl
  | crown p ih => exact principal_ceiling ih crown_lt_ceiling

private theorem finite_quotient {a b : O} (hb : b ≠ 0) (h : a < b*ω) :
    ∃ (n : ℕ) (t : O), t < b ∧ a = b*n+t := by
  obtain ⟨n,hn⟩ := lt_omega0.1 ((lt_mul_iff_div_lt hb).1 h)
  exact ⟨n,a%b,Ordinal.mod_lt _ hb,by simpa only [hn] using (Ordinal.div_add_mod a b).symm⟩

private theorem repeat_value (c : Several → Several) (v : O) (h : ∀ p, (c p).value = p.value+v)
    (p : Several) (n : ℕ) : (c^[n] p).value = p.value+v*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',h,ih,Nat.cast_succ,mul_add_one,add_assoc]

theorem several_raw_range (α : O) : (∃ p : Several, HasRankRaw p.rows α) ↔ α < ceiling := by
  refine ⟨fun ⟨p,h⟩ => (p.rank_iff _).1 h ▸ p.lt_ceiling, ?_⟩
  intro h
  obtain ⟨n,s,hs,e⟩ := finite_quotient (zero_le.trans_lt above_lambda).ne' h
  obtain ⟨m,t,ht,e'⟩ := finite_quotient (zero_le.trans_lt gamma_one_lt_sibling).ne' hs
  obtain ⟨x,hx,hr⟩ := (Range.u5_raw_range t).2 ht
  let z := Several.start (.core .nil .nil)
  let p := Several.double^[m] (Several.crown^[n] z)
  refine ⟨.forest p x hx, (Several.rank_iff _ _).2 ?_⟩
  change α = p.value+t5 x
  rw [← (raw_rank5 hx _).1 hr]
  unfold p
  rw [repeat_value _ siblingOrdinal (fun _ => rfl),repeat_value _ (siblingOrdinal*ω) (fun _ => rfl)]
  change α = ((0 : O)+_+_)+t
  rw [zero_add,add_assoc,← e',← e]

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.Several.rank_iff
#print axioms LogicUnity.Lanes.AstraA2.several_raw_range
