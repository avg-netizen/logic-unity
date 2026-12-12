import LogicUnity.CrossRepo.WideNativePortBottomReturn

/-! Names actually read by the wide port recall. In particular
the open interval (u,v) is absent from the entire carried tape:
copyability is not inferred just from a bound on row addresses. -/
namespace LogicUnity.CrossRepo.WideNativePortRecallNames

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeThirdPort WideNativeArchiveCarrier WideNativeArchiveWord
open LogicUnity.CrossRepo.WideNativePortBottomSource (firstRow3)
open LogicUnity.CrossRepo.WideFirstHistory
open LogicUnity.CrossRepo.WideWarmExit WideWarmRibbon
open LogicUnity.CrossRepo.WideArchive (Slice)

theorem body_names {u v w a n : ℕ} (wa : w≤a) :
    ∀ r∈body3 u v w a n,∀ x∈r.1,x=u ∨ x=v ∨ w≤x := by
  intro r hr x hx
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  unfold at3
  split_ifs <;> omega

theorem x_names {u v w a c : ℕ} (wa : w≤a) (wc : w≤c) :
    ∀ d,∀ r∈x3 u v w a c d,∀ x∈r.1,x=u ∨ x=v ∨ w≤x
  | 0 => by simp [x3]
  | d+1 => by
    intro r hr x hx
    rw [x3] at hr
    rcases List.mem_append.mp hr with old|last
    · exact x_names wa wc d r old x hx
    · obtain rfl := List.mem_singleton.mp last
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      omega

theorem tape_names {u v w a n : ℕ} (wa : w≤a) :
    ∀ z,∀ r∈tape3 u v w a n z,∀ x∈r.1,x=u ∨ x=v ∨ w≤x := by
  intro z
  induction z generalizing a with
  | nil => simp [tape3]
  | cons d ds ih =>
    intro r hr x hx
    simp only [tape3,word3,List.mem_append] at hr
    rcases hr with (body|old)|later
    · exact body_names wa r body x hx
    · exact x_names wa (by omega) d r old x hx
    · exact ih (by omega) r later x hx

theorem band_names {n : ℕ} (C : Carrier n) :
    ∀ r∈C.band,∀ x∈r.1,x<C.u ∨ x=C.u ∨ C.v≤x := by
  intro r hr x hx
  have st := C.s_t
  have tp := C.t_p
  have pu := C.p_u
  have vp := C.v_port
  simp only [Carrier.band,List.mem_append,List.mem_singleton] at hr
  rcases hr with rfl|body
  · simp [lead] at hx
    omega
  · have h := tape_names (n:=n) (Nat.le_succ C.port) _ _ body x hx
    omega

theorem blocks_guard {n : ℕ} (C : Carrier n) :
    ∀ d,∀ r∈C.layout.blocks C.port d,∀ x∈r.1,
      x≤(C.copy d).port ∧ (x<C.u ∨ x=C.u ∨ C.v≤x) := by
  intro d
  induction d with
  | zero => simp [Layout.blocks]
  | succ d ih =>
    intro r hr x hx
    change r∈C.layout.blocks C.port d++C.layout.atRow (C.port+C.layout.width*d) at hr
    rcases List.mem_append.mp hr with old|current
    · have h := ih r old x hx
      exact ⟨h.1.trans (by
        change C.port+C.layout.width*d≤C.port+C.layout.width*(d+1)
        rw [Nat.mul_succ]
        omega),h.2⟩
    · change r∈C.band.map (mapRow (sh C.port (C.port+C.layout.width*d-C.port))) at current
      rw [Nat.add_sub_cancel_left,C.band_shift] at current
      have hi := (C.copy d).band_bound r current x hx
      have len : (C.copy d).band.length=C.layout.width := by
        rw [Carrier.band_length,show C.layout.width=C.band.length by rfl,C.band_length]
        rfl
      have hit := band_names (C.copy d) r current x hx
      refine ⟨?_,hit⟩
      rw [len] at hi
      change x≤C.port+C.layout.width*(d+1)
      rw [Nat.mul_succ]
      simpa only [Carrier.copy,Nat.add_assoc] using hi

theorem history_first {P : Pat} {u v d : ℕ} (H : FirstHistory P u v d) :
    ∃ s t,s<t ∧ t+2<u ∧ (⟨v,[firstRow3 s t (t+1) u v]⟩ : Slice).Present P := by
  cases H with
  | native lo uv read => exact ⟨0,1,by decide,lo,read⟩
  | shifted prev lo hi read => exact ⟨_,_,prev.addresses.2,lo,read⟩

theorem source_prefix {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (d : ℕ)
    {s t : ℕ} (old : (⟨C.v,[firstRow3 s t (t+1) C.u C.v]⟩ : Slice).Present C.before)
    {Q : Pat} (keep : (C.copy d).before<+:Q) :
    (⟨C.v,[firstRow3 s t (t+1) C.u C.v]++C.layout.blocks C.port d⟩ : Slice).Present Q := by
  obtain ⟨B,T,atB,eq⟩ := old
  change B.length+1=C.v at atB
  change C.before=B++[firstRow3 s t (t+1) C.u C.v]++T at eq
  have atC := C.addr
  rw [adj,eq] at atC
  have nil : T=[] := List.length_eq_zero_iff.mp (by
    simp only [List.length_append,List.length_singleton] at atC
    omega)
  subst T
  have h : (⟨C.v,[firstRow3 s t (t+1) C.u C.v]++C.layout.blocks C.port d⟩ : Slice).Present
      (C.copy d).before := by
    refine ⟨B,[],atB,?_⟩
    change C.before++C.layout.blocks C.port d=_
    simp only [eq,List.append_nil,List.append_assoc]
  exact h.extend keep

theorem source_span {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (d s t : ℕ) :
    ([firstRow3 s t (t+1) C.u C.v]++C.layout.blocks C.port d).length=(C.copy d).port-C.v := by
  have b := C.layout.blocks_len (a:=C.port) (by rfl) d
  change ([firstRow3 s t (t+1) C.u C.v]++C.layout.blocks C.port d).length=
    C.port+C.layout.width*d-C.v
  rw [List.length_append,List.length_singleton,b,adj]
  omega

end LogicUnity.CrossRepo.WideNativePortRecallNames

#print axioms LogicUnity.CrossRepo.WideNativePortRecallNames.blocks_guard
#print axioms LogicUnity.CrossRepo.WideNativePortRecallNames.source_prefix
