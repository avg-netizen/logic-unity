import LogicUnity.Lanes.AstraA7.RepeatRows
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

open RawReplicaCompletion
variable {L : Row}

theorem Inside.faces (z : Inside h b r) (bi : b≤ i)
    (su : L≠[] → suitable r.1=true) (hi : ∀ x∈L,b≤x) :
    ∀ q∈Packets.faces r i L,Inside h b q := by
  by_cases e : L=[]
  · simpa [Packets.faces,e]
  have a := su e
  rcases z with z|⟨_,_,_,_,_,_,rfl⟩
  · have big : 5≤r.1.length := by simp [suitable] at a;omega
    let M := L.insertionSort (·≤·)
    have part (k n) : Tall h b (completedCore r (M.take k)++List.range' (i+1) n,r.2+k) := by
      refine ⟨by simp [completedCore];omega,?_⟩
      intro x hx
      simp only [completedCore,List.mem_append] at hx
      rcases hx with ((l|m)|d)|w
      · exact z.2 _ (List.mem_of_mem_take l)
      · exact .inr (hi x (by simpa [M] using (List.mem_of_mem_take m : x∈M)))
      · exact z.2 _ (List.mem_of_mem_drop (List.dropLast_subset _ d))
      exact .inr (by obtain ⟨n,_,rfl⟩ := List.mem_range'.mp w;omega)
    rw [Packets.faces,if_neg e,compBlock]
    intro t ht
    left
    rcases List.mem_append.mp ht with q|q
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp q
      exact part (k+1) (k+1)
    obtain rfl := List.mem_singleton.mp q
    simpa only [List.take_length] using part M.length (M.length+1)
  simp [suitable] at a

theorem At.renameZone (a : At h b f) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (eq : V.length+1=f b) : Ren U.length V.length (Zone h b) f := by
  have := a.le
  refine ⟨by omega,by omega,fun _ u=>.inl u,fun x hx=>a.low _ (by omega),
    fun _ u=>.inr (.inr (by omega)),fun x hx=>by rw [a.up x (by omega)];omega,?_⟩
  intro x y sx sy xy
  have := a.pos
  have := a.lt
  rcases sx with x2|rfl|bx <;> rcases sy with y2|rfl|by' <;>
    first | omega | (try rw [a.low x (by omega)])
  all_goals
    try rw [a.low y (by omega)]
    try rw [a.up x (by omega)]
    try rw [a.up y (by omega)]
    omega

theorem At.packet (a : At h b f) (bi : b≤ i) (r : R) (hi : ∀ x∈L,b≤x) :
    tr f (Packets.faces r i L)=Packets.faces (mapRow f r) (i+(f b-b)) (L.map f) := by
  by_cases e : L=[]
  · simp [Packets.faces,e,tr]
  have sort : (L.insertionSort (·≤·)).map f=(L.map f).insertionSort (·≤·) := by
    let g := fun x=>x+(f b-b)
    have m : StrictMono g := fun x y xy=>Nat.add_lt_add_right xy _
    rw [List.map_congr_left (f:=f) (g:=g) (l:=L) (fun x hx=>a.up x (hi _ hx)),←sort_map g m]
    exact List.map_congr_left fun x hx=>a.up _ (hi _ (by simpa using hx))
  rw [Packets.faces,if_neg e,Packets.faces,if_neg (by simpa),←sort]
  have ranges (k : ℕ) : (List.range' (i+1) k).map f=List.range' (i+(f b-b)+1) k := by
    apply WideCompletionRibbon.ranges_map
    intro j _
    rw [a.up _ (by omega)];omega
  simp only [tr,compBlock,List.map_append,List.map_map,List.length_map,List.map_cons,List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply,mapRow,List.map_append,map_core,List.map_take,ranges]
  · simp only [mapRow,List.map_append,map_core,ranges]

theorem At.bumpRow (a : At h b f) (hh : 3<h) (hb : h<b) (bi : b≤ i) (k) (z : Inside h b r) :
    mapRow f (laterRow i k r)=laterRow (i+(f b-b)) k (mapRow f r) := by
  simp only [laterRow,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x hx
  have := a.le
  have := a.lt
  have := a.pos
  simp only [Function.comp_apply,bump]
  rcases z.zone x hx with y|rfl|y
  · rw [if_neg (by omega),a.low _ (by omega),if_neg (by omega)]
  · rw [if_neg (by omega),if_neg (by omega)]
  rw [a.up x y]
  split_ifs <;> first | omega | exact a.up x y | rw [a.up (x+k) (by omega), Nat.add_right_comm]

theorem At.packets (a : At h b f) (hh : 3<h) (hb : h<b) (bi : b≤ i)
    (z : ∀ r∈B,Inside h b r) (p q : ℕ → R → Row)
    (work : ∀ k r,B[k]?=some r → suitable r.1=true →
      (p (i+k) r).map f=q (i+(f b-b)+k) (mapRow f r) ∧ ∀ x∈p (i+k) r,b≤x) :
    (∀ r∈Packets.attach p i B,Inside h b r) ∧
    tr f (Packets.attach p i B)=Packets.attach q (i+(f b-b)) (tr f B) := by
  induction B generalizing i with
  | nil => exact ⟨by simp [Packets.attach],rfl⟩
  | cons r B ih =>
    obtain ⟨good,rest⟩ := ih (i:=i+1) (by omega) (fun s hs=>z _ (by simp [hs])) (by
      intro k t hk su
      simpa only [Nat.add_assoc,Nat.add_comm 1 k,Nat.add_left_comm 1 (f b-b)] using work (k+1) t hk su)
    let L := if suitable r.1 then p i r else []
    have hi : ∀ x∈L,b≤x := by
      unfold L;split
      · exact (work 0 r rfl (by assumption)).2
      simp
    have e : L.map f=if suitable (mapRow f r).1 then q (i+(f b-b)) (mapRow f r) else [] := by
      rw [show suitable (mapRow f r).1=suitable r.1 by simp [suitable,mapRow]]
      unfold L;split
      · exact (work 0 r rfl (by assumption)).1
      rfl
    constructor
    · rw [Packets.attach]
      intro t ht
      rcases List.mem_append.mp ht with g|g
      · exact (z r (by simp)).faces (by omega : b≤ i+1) (by unfold L;split <;> simp [*]) hi _ g
      obtain ⟨u,m,rfl⟩ := List.mem_map.mp g
      exact (good _ m).move (f:=bump (i+1) L.length)
        (by intro x l;unfold bump;split <;> omega) (.inl (by unfold bump;split <;> omega))
        (by intro x l;unfold bump;split <;> omega)
    rw [Packets.attach,tr_add,show tr f (r::B)=mapRow f r::tr f B by rfl,Packets.attach,
      ←e,At.packet a (by omega : b≤ i+1) _ hi,show i+1+(f b-b)=i+(f b-b)+1 by omega,
      List.length_map,Nat.add_right_comm i (f b-b) 1,←rest]
    congr 1
    rw [tr,tr,List.map_map,List.map_map]
    exact List.map_congr_left fun _ hx=>At.bumpRow a hh hb (by omega) _ (good _ hx)

#print axioms Inside.faces
#print axioms At.renameZone
#print axioms At.packet
#print axioms At.bumpRow
#print axioms At.packets
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
