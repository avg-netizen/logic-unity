import LogicUnity.CrossRepo.WideBareWarmSource
import LogicUnity.CrossRepo.WideCleanupLocal

/-! The old boundary atom has a missing source name.
This fault survives arbitrary shifts of the atom's own
address, and all copies of a lone atom delete cleanly. -/
namespace LogicUnity.CrossRepo.WideBareWarmAtom

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideBareWarmSource WideBareWarmFan WideNativeWarmReduce
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeEchoSource WideNativeEchoComplete
open LogicUnity.CrossRepo.WideNativeTransfer WideNativeTransferReplay WideNativeAlternating
open LogicUnity.CrossRepo.WideCompletionWord WideXDrain WideNormalizationTrace WideCleanupLocal
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideArchiveStore

def atomAt (s t p H u v j : ℕ) : Row×ℕ := ([s,t,t+1,p,H,u,v,v+1,j,j+1],5)

theorem atom_eq (s t p H u v : ℕ) : atom s t p H u v=atomAt s t p H u v (v+2) := by
  simp [atom,WideWarmRibbon.evenHead,atomAt,List.range',Nat.add_assoc]

structure Fault (P : Pat) (s t p H : ℕ) where
  rows : Pat
  present : (⟨p,rows⟩ : Slice).Present P
  stopAt : p+rows.length=H
  bad : ℕ
  bad_after : t+1<bad
  bad_before : bad<p
  headSmall : s<t
  witness : ∃ r∈rows,bad∈r.1

def Fault.extend {P Q : Pat} {s t p H : ℕ} (B : Fault P s t p H) (pq : P<+:Q) :
    Fault Q s t p H := { B with present := B.present.extend pq }

theorem source_fault {u v : ℕ} (F : XFrame u v 0) {k : ℕ}
    (form : F.window=bodyAt u v F.owner (k+1)) :
    Nonempty (Fault (preRows F (k+1)) u v (F.owner+1) (echoLo F.owner (k+1))) := by
  let a := F.owner
  let n := k+1
  let R := source u v a n
  have e := transfer_source F form
  have keep : F.prefixRows.dropLast<+:preRows F n := by
    unfold preRows
    rw [corrected_drop F (show 0<n by dsimp [n]; omega)]
    exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)
  have stop : a+1+R.length=echoLo a n := by simp [R,source,repeatWord_length,echoLo]; omega
  have hit : ∃ r∈R,a∈r.1 := by
    let r := wideRequest (7+3*k)
    have mem : r∈repeatWord n := by
      unfold n
      rw [repeatWord_succ]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    refine ⟨mapRow (nativeAt u v a) r,List.mem_map.mpr ⟨r,List.mem_append_right _ mem,rfl⟩,?_⟩
    change a∈r.1.map (nativeAt u v a)
    have h : nativeAt u v a 3=a := by simp [nativeAt]
    exact List.mem_map.mpr ⟨3,by simp [r,wideRequest],h⟩
  exact ⟨⟨R,e.extend keep,stop,a,F.owner_lo,by omega,F.head_order,hit⟩⟩

theorem atom_deletes {P : Pat} {s t p H : ℕ} (B : Fault P s t p H)
    {u v j : ℕ} (ph : p≤H) (hu : H<u) (uv : u<v) (vj : v+1<j)
    (len : P.length≠1) : case (P++[atomAt s t p H u v j])=.del := by
  obtain ⟨L,D,start,whole⟩ := B.present
  change L.length+1=p at start
  change P=L++B.rows++D at whole
  rw [whole] at len ⊢
  have cuts : B.rows.length=H-p := by have := B.stopAt; omega
  obtain ⟨r,mem,bad⟩ := B.witness
  have st := B.headSmall
  have older := B.bad_after
  have upper := B.bad_before
  apply case_block_missing (by decide : 5+2≤10) start cuts
  · simpa only [List.length_append] using len
  · refine ⟨r,mem,B.bad,bad,?_,?_,?_⟩
    · change s≤B.bad
      omega
    · exact upper
    · simp only [atomAt,List.mem_cons,List.not_mem_nil,or_false]
      omega

def replicas (s t p H u v j : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => replicas s t p H u v j n++[atomAt s t p H u v (j+n)]

theorem replicas_return {P : Pat} {s t p H : ℕ} (B : Fault P s t p H)
    {u v j : ℕ} (ph : p≤H) (hu : H<u) (uv : u<v) (vj : v+1<j) (len : 2≤P.length) :
    ∀ q,Replay q (P++replicas s t p H u v j q) P
  | 0 => by simpa [replicas] using Replay.done P
  | q+1 => by
    rw [replicas,←List.append_assoc]
    have f := B.extend (List.prefix_append P (replicas s t p H u v j q))
    exact .remove (atom_deletes f ph hu uv (by omega)
      (by simp only [List.length_append]; omega))
      (by simpa only [List.dropLast_concat] using replicas_return B ph hu uv vj len q)

theorem replicas_layout {s t p H u v j : ℕ}
    (st : s<t) (tp : t+1<p) (ph : p≤H) (hu : H<u) (uv : u<v) (vj : v+1<j)
    (bound : ∀ r∈[atomAt s t p H u v j],∀ x∈r.1,x≤j+1)
    (q : ℕ) :
    (suffixLayout j [atomAt s t p H u v j] (by simp) bound).blocks j q=replicas s t p H u v j q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Layout.blocks,ih,replicas]
    change _++[mapRow (sh j (j+1*q-j)) (atomAt s t p H u v j)]=_
    have same (x : ℕ) (lo : x<j) : sh j (j+1*q-j) x=x := if_pos lo
    have slot : j+1*q-j=q := by omega
    simp only [mapRow,atomAt,List.map_cons,List.map_nil,same s (by omega),same t (by omega),
      same (t+1) (by omega),same p (by omega),same H (by omega),same u (by omega),
      same v (by omega),same (v+1) vj,slot]
    simp [sh,show ¬j+1<j by omega]
    omega

theorem lone_atom_rank {P : Pat} {s t p H : ℕ} (B : Fault P s t p H)
    {u v j : ℕ} (ph : p≤H) (hu : H<u) (uv : u<v) (vj : v+1<j)
    (addr : P.length+1=j) (baseP : base<+:P) {α : Ordinal.{0}} :
    HasRankRaw ((P++[atomAt s t p H u v j])++[nodeRow j (j+1)]) α ↔ HasRankRaw P α := by
  let W := [atomAt s t p H u v j]
  have st := B.headSmall
  have tp : t+1<p := B.bad_after.trans B.bad_before
  have nonempty : 0<W.length := by simp [W]
  have bound : ∀ r∈W,∀ x∈r.1,x≤j+W.length := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp only [atomAt,List.mem_cons,List.not_mem_nil,or_false] at hx
    simp only [W,List.length_cons,List.length_nil]
    omega
  have len : 2≤P.length := baseP.length_le
  have lim : case ((P++W)++[nodeRow j (j+1)])=.limit := by
    obtain ⟨D,eq⟩ := baseP.trans (List.prefix_append P W)
    rw [←eq,case_node]
    simp [show j≠0 by omega]
  have kids (m : ℕ) : E ((P++W)++[nodeRow j (j+1)]) (m+1)=
      some (P++replicas s t p H u v j (2^(m+1))) := by
    have h := E_suffix addr (show 3≤j by omega) nonempty bound (j+1) (m+1)
    have eq := replicas_layout st tp ph hu uv vj bound (2^(m+1))
    change E ((P++W)++[nodeRow j (j+1)]) (m+1)=some _ at h
    rw [eq] at h
    exact h
  rw [limit_rank_iff_replay lim kids (fun m=>replicas_return B ph hu uv vj len (2^(m+1)))]
  constructor
  · rintro ⟨f,hf,rfl⟩
    have e : (⨆ m,f m)=f 0 := le_antisymm
      (Ordinal.iSup_le (fun m=>(hasRankRaw_unique (hf m) (hf 0)).le)) (Ordinal.le_iSup f 0)
    rw [e]
    exact hf 0
  · intro h
    exact ⟨fun _=>α,fun _=>h,by simp⟩

end LogicUnity.CrossRepo.WideBareWarmAtom

#print axioms LogicUnity.CrossRepo.WideBareWarmAtom.source_fault
#print axioms LogicUnity.CrossRepo.WideBareWarmAtom.lone_atom_rank
