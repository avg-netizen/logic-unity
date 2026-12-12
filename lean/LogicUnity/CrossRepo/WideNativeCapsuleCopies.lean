import LogicUnity.CrossRepo.WideNativeCapsulePhase

/-! A capsule and its trailing first rows copy as one
literal band. The origin and both earlier traces are
retained while the active address shifts. -/
namespace LogicUnity.CrossRepo.WideNativeCapsuleCopies

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeCapsulePhase WideHeadRowTrace WideNativeEmptyLead
open LogicUnity.CrossRepo.WideNativeArchiveCarrier (lead)
open LogicUnity.CrossRepo.WideNativeHeadFan (replicas replica_even replica_length first_shift)
open LogicUnity.CrossRepo.WideWarmExit WideWarmRibbon WideCompletionWord

theorem replica_entries (s t a j : ℕ) :
    ∀ q,∀ r∈replicas s t a j q,∀ x∈r.1,
      x=s ∨ x=t ∨ x=t+1 ∨ x=a ∨ (j≤x ∧ x≤j+q)
  | 0 => by simp [replicas]
  | q+1 => by
    intro r hr x hx
    rw [replicas] at hr
    rcases List.mem_append.mp hr with old|current
    · have h := replica_entries s t a j q r old x hx
      omega
    · obtain rfl := List.mem_singleton.mp current
      simp [firstRow,X_head] at hx
      omega

theorem replicas_shift (s t j : ℕ) (st : s<t) (tj : t+1<j) (d q : ℕ) :
    (replicas s t j (j+2) q).map (mapRow (sh j d))=replicas s t (j+d) (j+d+2) q := by
  have fix (x : ℕ) (h : x<j) : sh j d x=x := if_pos h
  have high (x : ℕ) (h : j≤x) : sh j d x=x+d := if_neg (not_lt.mpr h)
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [replicas,replicas,List.map_append,ih,List.map_singleton]
    simp only [firstRow,X_head,mapRow,List.map_cons,List.map_nil,fix s (by omega),fix t (by omega),
      fix (t+1) tj,high j le_rfl,high (j+2+q) (by omega),high (j+2+q+1) (by omega)]
    rw [show j+2+q+d=j+d+2+q by omega,show j+2+q+1+d=j+d+2+q+1 by omega]

theorem band_length {h d : ℕ} (F : Phase h d) (q : ℕ) :
    (F.band q).length=2+q := by simp [Phase.band,replica_length,Nat.add_comm]; omega

theorem band_even {h d : ℕ} (F : Phase h d) (q : ℕ) :
    ∀ r∈F.band q,suitable r.1=false := by
  intro r hr
  simp only [Phase.band,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl)|tail
  · simp [Phase.first,firstRow,X_head,suitable]
  · simp [Phase.stem,lead,suitable]
  · exact replica_even _ _ _ _ _ _ tail

theorem band_bound {h d : ℕ} (F : Phase h d) (q : ℕ) :
    ∀ r∈F.band q,∀ x∈r.1,x≤F.j+(F.band q).length := by
  intro r hr x hx
  have old := F.ordered
  have st := F.firstOrder
  have ta := F.firstBelow
  have gl := F.leadOrder
  have lp := F.leadCut
  have pa := F.leadBelow
  rw [band_length]
  simp only [Phase.band,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl)|tail
  · simp [Phase.first,firstRow,X_head] at hx; omega
  · simp [Phase.stem,lead] at hx; omega
  · have tailBound := replica_entries _ _ _ _ _ _ tail x hx
    omega

def _root_.LogicUnity.CrossRepo.WideNativeCapsulePhase.Phase.layout {h d : ℕ} (F : Phase h d) (q : ℕ) : Layout :=
  suffixLayout F.j (F.band q) (by rw [band_length]; omega) (band_bound F q)

theorem blocks_even {h d : ℕ} (F : Phase h d) (q : ℕ) :
    ∀ b,∀ r∈(F.layout q).blocks F.j b,suitable r.1=false := by
  intro b
  induction b with
  | zero => simp [Layout.blocks]
  | succ b ih =>
    intro r hr
    rw [Layout.blocks] at hr
    rcases List.mem_append.mp hr with old|new
    · exact ih _ old
    · change r∈(F.band q).map (mapRow (sh F.j (F.j+(F.layout q).width*b-F.j))) at new
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp new
      simpa only [mapRow,suitable,List.length_map] using band_even F q s hs

theorem blocks_starts {h d : ℕ} (F : Phase h d) (q b : ℕ) :
    [F.first]<+:(F.layout q).blocks F.j (b+1) := by
  induction b with
  | zero =>
    rw [Layout.blocks]
    change [F.first]<+:[]++(F.band q).map (mapRow (sh F.j (F.j+(F.layout q).width*0-F.j)))
    have idMap : mapRow (sh F.j 0)=id := by
      have e : sh F.j 0=id := by funext x; simp [sh]
      funext r
      rcases r with ⟨r,k⟩
      simp [mapRow,e]
    simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_self,idMap,List.map_id,List.nil_append]
    exact ⟨[F.stem]++replicas F.s F.t F.j (F.j+2) q,by simp [Phase.band]⟩
  | succ b ih =>
    rw [Layout.blocks]
    exact ih.trans (List.prefix_append ..)

theorem copy_ready {h d : ℕ} (F : Phase h d) (q b : ℕ) :
    let j' := F.j+(F.layout q).width*b
    let P := (F.prefixRows++(F.layout q).blocks F.j b)++[firstRow F.s F.t F.a j']
    F.firstPrefix<+:P ∧ Stable P := by
  cases b with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero,Layout.blocks,List.append_nil,Phase.firstPrefix,Phase.first]
      using And.intro (List.prefix_rfl : F.firstPrefix<+:F.firstPrefix) F.stable
  | succ b =>
    let j' := F.j+(F.layout q).width*(b+1)
    let r := firstRow F.s F.t F.a j'
    let B := (F.layout q).blocks F.j (b+1)
    obtain ⟨T,et⟩ := blocks_starts F q b
    have et' : B=[F.first]++T := et.symm
    have shape : ((F.prefixRows++B)++[r])=F.firstPrefix++(T++[r]) := by
      rw [et']
      simp only [Phase.firstPrefix,List.append_assoc]
    have tail : ∀ x∈T++[r],suitable x.1=false := by
      intro x hx
      rcases List.mem_append.mp hx with inside|one
      · apply blocks_even F q (b+1) x
        change x∈B
        rw [et']
        exact List.mem_append_right _ inside
      · obtain rfl := List.mem_singleton.mp one
        simp [r,firstRow,X_head,suitable]
    change F.firstPrefix<+:((F.prefixRows++B)++[r]) ∧ Stable ((F.prefixRows++B)++[r])
    rw [shape]
    exact ⟨List.prefix_append ..,stable_even_suffix F.stable tail⟩

def _root_.LogicUnity.CrossRepo.WideNativeCapsulePhase.Phase.copy {h d : ℕ} (F : Phase h d) (q b : ℕ) : Phase h d where
  prefixRows := F.prefixRows++(F.layout q).blocks F.j b
  a := F.a
  j := F.j+(F.layout q).width*b
  s := F.s
  t := F.t
  g := F.g
  l := F.l
  p := F.p
  old := F.old
  ordered := F.ordered.trans_le (Nat.le_add_right ..)
  addr := by
    have h := F.addr
    rw [List.length_append,(F.layout q).blocks_len (a:=F.j) le_rfl b]
    omega
  firstOrder := F.firstOrder
  firstBelow := F.firstBelow
  leadOrder := F.leadOrder
  leadCut := F.leadCut
  leadBelow := F.leadBelow
  stable := (copy_ready F q b).2
  baseFirst := F.baseFirst.trans (copy_ready F q b).1
  firstTrace := F.firstTrace.extend (copy_ready F q b).1
  leadTrace := F.leadTrace.extend (copy_ready F q b).1

theorem shift_band {h d : ℕ} (F : Phase h d) (q b : ℕ) :
    (F.band q).map (mapRow (sh F.j ((F.layout q).width*b)))=(F.copy q b).band q := by
  let e := (F.layout q).width*b
  have fixed (x : ℕ) (lo : x<F.j) : sh F.j e x=x := if_pos lo
  have hi (x : ℕ) (lo : F.j≤x) : sh F.j e x=x+e := if_neg (not_lt.mpr lo)
  have st := F.firstOrder
  have ta := F.firstBelow
  have aj := F.ordered
  have gl := F.leadOrder
  have lp := F.leadCut
  have pa := F.leadBelow
  have stem : mapRow (sh F.j e) F.stem=(F.copy q b).stem := by
    simp only [Phase.stem,lead,mapRow,List.map_cons,List.map_nil,Phase.copy,←show e=(F.layout q).width*b from rfl,
      fixed F.g (by omega),fixed F.l (by omega),fixed (F.l+1) (by omega),fixed F.p (by omega),fixed F.a aj,
      hi F.j le_rfl,hi (F.j+1) (by omega),hi (F.j+1+1) (by omega)]
    simp only [e]
    rw [show F.j+1+(F.layout q).width*b=F.j+(F.layout q).width*b+1 by omega,
      show F.j+1+1+(F.layout q).width*b=F.j+(F.layout q).width*b+1+1 by omega]
  unfold Phase.band
  rw [List.map_append,List.map_cons,List.map_cons,List.map_nil]
  change [mapRow (sh F.j e) (firstRow F.s F.t F.a F.j),mapRow (sh F.j e) F.stem]++
    (replicas F.s F.t F.j (F.j+2) q).map (mapRow (sh F.j e))=_
  rw [first_shift st ta aj,stem,replicas_shift F.s F.t F.j st (by omega)]
  rfl

theorem opens {h d : ℕ} (F : Phase h d) (q m : ℕ) :
    let b := WideNativePortWarmLanding.copies m
    let N := F.copy q b
    E (F.pattern q) (m+1)=some (N.prefixRows++N.band q) := by
  let b := WideNativePortWarmLanding.copies m
  have de : b+1=2^(m+1) := by
    unfold b WideNativePortWarmLanding.copies
    have := Nat.two_pow_pos (m+1)
    omega
  have lower : 3≤F.j := by have := F.old; have := F.ordered; omega
  have op := E_suffix F.addr lower (by rw [band_length]; omega) (band_bound F q) (F.j+2+q) (m+1)
  change E (F.pattern q) (m+1)=some (F.prefixRows++(F.layout q).blocks F.j (2^(m+1))) at op
  rw [←de,Layout.blocks,←List.append_assoc] at op
  change E (F.pattern q) (m+1)=some ((F.copy q b).prefixRows++
    (F.band q).map (mapRow (sh F.j (F.j+(F.layout q).width*b-F.j)))) at op
  rwa [Nat.add_sub_cancel_left,shift_band F q b] at op

end LogicUnity.CrossRepo.WideNativeCapsuleCopies

#print axioms LogicUnity.CrossRepo.WideNativeCapsuleCopies.opens
