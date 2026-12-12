import LogicUnity.CrossRepo.RawCrossedFamilies

/-! The two-owner family is a reusable ordinal addition
above any ranked complete prefix, not just a base example. -/
namespace LogicUnity.CrossRepo.RawCrossedPrefix

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Layout
open LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawPointerWords RawSingleAnchorRanks RawCrossedFamilies
open LogicUnity.CrossRepo.RawBLPWellFormed

def roles (a : ℕ) (s : List Bool) : Word := s.reverse.map (fun b=>if b then a else 0)

theorem roles_len (a : ℕ) (s : List Bool) : (roles a s).length=s.length := by simp [roles]

theorem roles_cons (a : ℕ) (b : Bool) (s : List Bool) :
    roles a (b::s)=roles a s++[if b then a else 0] := by simp [roles]

theorem roles_append (a : ℕ) (s t : List Bool) : roles a (s++t)=roles a t++roles a s := by
  simp [roles,List.reverse_append]

theorem roles_mem {a : ℕ} {s : List Bool} {p : ℕ} (h : p∈roles a s) : p=0 ∨ p=a := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  cases b <;> simp

theorem layouts_roles (a : ℕ) (s : List Bool) : (flat s).atRow a=nodes a (0::roles a s) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [flat]
    change (flat s).atRow a++[nodeRow (if b then a else 0) (a+(flat s).width)]=_
    rw [ih,flats_width,roles_cons,←List.cons_append,nodes_append,List.length_cons,roles_len]
    rw [show a+(s.length+1)=a+(1+s.length) by omega]
    rfl

theorem split_roles (a : ℕ) (pre band : List Bool) :
    (flat (band++pre)).atRow a=(flat pre).atRow a++nodes (a+1+pre.length) (roles a band) := by
  rw [layouts_roles a (band++pre),roles_append,←List.cons_append,nodes_append,layouts_roles a pre]
  simp only [List.length_cons,roles_len,Nat.add_assoc,Nat.add_comm pre.length 1]

theorem roles_copies {a cut : ℕ} (older : a< cut) (s : List Bool) (n : ℕ) :
    roles a (RawCrossedFamilies.copies s n)=RawPointerWords.blocks cut (roles a s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RawCrossedFamilies.copies,roles_append,ih,RawPointerWords.blocks]
    congr 1
    symm
    exact (List.map_congr_left (fun p hp=>show sh cut ((roles a s).length*n) p=p from
      if_pos (by rcases roles_mem hp with eq|eq <;> omega))).trans (List.map_id _)

def capAt (a : ℕ) (pre band : List Bool) : Pat :=
  (flat (band++pre)).atRow a++[nodeRow (a+1+pre.length) (a+(flat (band++pre)).width)]

theorem capAt_stable {R : Pat} {α : O} {a : ℕ} {pre band : List Bool}
    (atA : (base++R).length+1=a) (st : Stable (base++R)) (rank : HasRankRaw (base++R) α) :
    Stable ((base++R)++capAt a pre band) := by
  have a3 : 3≤ a := by simp [base] at atA; omega
  have old := ((flat_adds (band++pre)) atA st rank).1
  rw [capAt,←List.append_assoc]
  exact stable_node ((List.prefix_append ..).trans (List.prefix_append ..)) old (.inr (by omega))

theorem capAt_sup {R : Pat} {α : O} {a : ℕ} {pre band : List Bool}
    (atA : (base++R).length+1=a) (st : Stable (base++R)) (rank : HasRankRaw (base++R) α)
    (nz : band≠[]) :
    HasRankRaw ((base++R)++capAt a pre band)
      (α+(⨆ m : ℕ, flatValue (RawCrossedFamilies.copies band (2^(m+1))++pre))) := by
  let cut := a+1+pre.length
  let W := roles a band
  let U := (base++R)++(flat pre).atRow a
  let B := nodes cut W
  let n := a+(flat (band++pre)).width
  have a3 : 3≤ a := by simp [base] at atA; omega
  have below : a< cut := by dsimp [cut]; omega
  have cut3 : 3≤ cut := by omega
  have addr : U.length+1=cut := by
    have atA' : base.length+R.length+1=a := by simpa only [List.length_append] using atA
    have l := (flat pre).len a (by rw [flat_floor]; exact a3)
    simp only [U,List.length_append,l,flats_width,cut]
    omega
  have pos : 0< B.length := by simpa only [B,W,nodes_len,roles_len] using List.length_pos_of_ne_nil nz
  have cutBd : ∀ r∈B,∀ x∈r.1,x≤ cut+B.length := by
    intro r hr x hx
    obtain ⟨i,fit,eq⟩ := List.getElem_of_mem hr
    have wfit : i< W.length := by simpa only [B,nodes_len] using fit
    have head := (nodes_entry (n:=cut) wfit).symm.trans eq
    have rw0 := roles_mem (s:=band) (a:=a) (show W[i]∈W from List.getElem_mem _)
    rw [←head] at hx
    rcases rw0 with zero|named
    · simp [nodeRow,zero] at hx
      simp only [B,nodes_len]
      omega
    · simp [nodeRow,named,show a≠0 by omega] at hx
      simp only [B,nodes_len]
      omega
  have form : (base++R)++capAt a pre band=(U++B)++[nodeRow cut n] := by
    simp only [capAt,split_roles,U,B,W,cut,n,List.append_assoc]
  have lim : case ((base++R)++capAt a pre band)=.limit := by
    rw [form]
    exact RawCompleteReduction.terminal_limit
      ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))) cut3
  have child (m : ℕ) : E ((base++R)++capAt a pre band) (m+1)=
      some ((base++R)++(flat (RawCrossedFamilies.copies band (2^(m+1))++pre)).atRow a) := by
    rw [form,E_suffix addr cut3 pos cutBd,split_roles]
    have mem (p : ℕ) (h : p∈W) : p=0 ∨ 3≤ p := by
      rcases roles_mem h with z|e
      · exact .inl z
      · exact .inr (e.symm ▸ a3)
    have blocksEq := nodes_blocks cut3 W mem pos cutBd (2^(m+1))
    have eqRole := roles_copies below band (2^(m+1))
    rw [←blocksEq,←eqRole]
    simp only [U,cut,List.append_assoc]
  let f (m : ℕ) := flatValue (RawCrossedFamilies.copies band (2^(m+1))++pre)
  rw [Ordinal.add_iSup]
  exact .lim (fun m=>α+f m) _ lim child (fun m=>((flat_adds _) atA st rank).2)

theorem capAt_link {R : Pat} {α : O} {a : ℕ} {pre band : List Bool}
    (atA : (base++R).length+1=a) (st : Stable (base++R)) (rank : HasRankRaw (base++R) α)
    (link : true∈band) :
    HasRankRaw ((base++R)++capAt a pre band) (α+ω^ω) := by
  have nz : band≠[] := by rintro rfl; simp at link
  have val := hasRankRaw_unique (cap_rank_sup (pre:=pre) nz) (crossed_rank_family link)
  simpa only [val] using capAt_sup atA st rank (pre:=pre) nz

theorem capAt_roots {R : Pat} {α : O} {a : ℕ} {pre band : List Bool}
    (atA : (base++R).length+1=a) (st : Stable (base++R)) (rank : HasRankRaw (base++R) α)
    (nz : band≠[]) (noLink : links band=0) :
    HasRankRaw ((base++R)++capAt a pre band) (α+(flatValue pre+ω)) := by
  have val := hasRankRaw_unique (cap_rank_sup (pre:=pre) nz) (root_band_rank_family nz noLink)
  simpa only [val] using capAt_sup atA st rank (pre:=pre) nz

def capLayout (pre band : List Bool) : Layout where
  floor := 3
  width := (flat (band++pre)).width+1
  pos := by omega
  atRow j := capAt j pre band
  len := by
    intro j h
    have z := (flat (band++pre)).len j (by rwa [flat_floor])
    simp only [capAt,List.length_append,List.length_singleton,z]
  bound := by
    intro j floor r mem x inside
    rcases List.mem_append.mp mem with core|last
    · have z := (flat (band++pre)).bound j (by rwa [flat_floor]) r core x inside
      omega
    · obtain rfl := List.mem_singleton.mp last
      have wide : pre.length+1≤(flat (band++pre)).width := by
        simp only [flats_width,List.length_append]; omega
      simp [nodeRow] at inside
      omega
  move := by
    intro a j d a3 aj
    unfold capAt
    rw [List.map_append,List.map_singleton,(flat (band++pre)).move a j d (by rwa [flat_floor]) aj]
    congr 2
    have h := RawNodeProjection.mapped_node (a:=a) (d:=d) (n:=j+(flat (band++pre)).width)
      (p:=j+1+pre.length) a3 (by omega) (.inr (by omega))
    have set (x : ℕ) : sh a d (j+x)=j+d+x := by unfold sh; rw [if_neg (by omega)]; omega
    rw [show j+1+pre.length=j+(1+pre.length) by omega,set,set,show j+d+(1+pre.length)=j+d+1+pre.length by omega] at h
    simpa only [Nat.add_assoc] using h

theorem capLayout_adds_link {pre band : List Bool} (link : true∈band) :
    (capLayout pre band).Adds (ω^ω) := by
  intro R α a atA st rank
  exact ⟨capAt_stable atA st rank,capAt_link atA st rank link⟩

theorem capLayout_adds_roots {pre band : List Bool} (nz : band≠[]) (noLink : links band=0) :
    (capLayout pre band).Adds (flatValue pre+ω) := by
  intro R α a atA st rank
  exact ⟨capAt_stable atA st rank,capAt_roots atA st rank nz noLink⟩

theorem finite_crossed_blocks {pre band : List Bool} (link : true∈band)
    {R : Pat} {a : ℕ} {α : O} (atA : (base++R).length+1=a)
    (st : Stable (base++R)) (rank : HasRankRaw (base++R) α) (k : ℕ) :
    HasRankRaw ((base++R)++(capLayout pre band).blocks a k) (α+ω^ω*k) := by
  have a3 : 3≤ a := by simp [base] at atA; omega
  exact ((capLayout pre band).adds_blocks (capLayout_adds_link link) atA a3 st rank k).2


end LogicUnity.CrossRepo.RawCrossedPrefix

#print axioms LogicUnity.CrossRepo.RawCrossedPrefix.capAt_link
#print axioms LogicUnity.CrossRepo.RawCrossedPrefix.capAt_roots
