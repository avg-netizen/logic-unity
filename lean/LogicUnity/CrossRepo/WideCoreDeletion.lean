import LogicUnity.CrossRepo.WideCleanupRun

/-! When every warm packet has been removed, the surviving
long even row still misses a seam in an earlier literal
slice. Its copied siblings do not contribute ordinal gain. -/
namespace LogicUnity.CrossRepo.WideCoreDeletion

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideArchive WideAlternatingSeam WideAlternatingRun WideCleanupLocal
open LogicUnity.CrossRepo.WideNormalizationTrace WideCompletionWord

structure SeamRead (P : Pat) (p q : ℕ) : Prop where
  witnessed : ∃ S : Slice,S.start=p ∧ S.stop=q ∧ S.Present P ∧
    ∃ r∈S.rows,∃ z∈r.1,3<z ∧ z<p

theorem SeamRead.extend {P Q : Pat} {p q : ℕ} (S : SeamRead P p q) (pre : P<+:Q) :
    SeamRead Q p q := by
  obtain ⟨A,b,e,h,w⟩ := S.witnessed
  exact ⟨⟨A,b,e,h.extend pre,w⟩⟩

structure CoreHead (P : Pat) (u : ℕ) where
  p : ℕ
  q : ℕ
  ordered : p<q
  older : q<u
  read : SeamRead P p q

def CoreHead.extend {P Q : Pat} {u : ℕ} (H : CoreHead P u) (pre : P<+:Q) :
    CoreHead Q u := ⟨H.p,H.q,H.ordered,H.older,H.read.extend pre⟩

theorem seam_in_initial_site {k : ℕ} (C : Site (k+1)) (P : Pat)
    (cp : C.parent=3) (h : (oddSlice C).Present P) : SeamRead P C.start C.middleSeam := by
  refine ⟨⟨oddSlice C,rfl,odd_stop C,h,?_⟩⟩
  let y := Y C.parent C.seam C.start (C.start+C.spine.length+2+3*k+1)
  have hy : y∈(oddSlice C).rows := by
    change y∈readY C.spine C.parent C.seam C.start (k+1)
    simp only [readY,List.mem_append,tape]
    exact Or.inr (Or.inr (by simp [y,WideAlternatingSeam.word]))
  have alo := C.parent_before
  exact ⟨y,hy,C.seam,by simp [y,Y],by omega,C.seam_before⟩

def core (p q u v a : ℕ) : Row×ℕ :=
  ([0,1,2,3,p,q,u,v,v+1,v+2,a,a+1],6)

theorem core_rehead (f : ℕ → ℕ) (p q u v a u' v' a' : ℕ)
    (fixed : ∀ x<u,f x=x) (ulo : 3<u) (pq : p<q) (qu : q<u)
    (fu : f u=u') (fv : f v=v') (fv1 : f (v+1)=v'+1) (fv2 : f (v+2)=v'+2)
    (fa : f a=a') (fa1 : f (a+1)=a'+1) :
    mapRow f (core p q u v a)=core p q u' v' a' := by
  simp [mapRow,core,fixed 0 (by omega),fixed 1 (by omega),fixed 2 (by omega),
    fixed 3 ulo,fixed p (by omega),fixed q qu,fu,fv,fv1,fv2,fa,fa1]

theorem core_del {P : Pat} {p q u v a : ℕ} (read : SeamRead P p q)
    (pq : p<q) (qu : q<u) (uv : u<v) (av : v+2<a) (basePre : base<+:P) :
    case (P++[core p q u v a])=.del := by
  obtain ⟨S,b,e,h,r,hr,z,hz,z3,zp⟩ := read.witnessed
  obtain ⟨A,D,len,eq⟩ := h
  have sz : A.length+S.rows.length+D.length≠1 := by
    have two : 2≤P.length := basePre.length_le
    rw [eq,List.length_append,List.length_append] at two
    omega
  have len' : S.rows.length=q-p := by
    have h := e
    unfold Slice.stop at h
    omega
  have start : A.length+1=p := len.trans b
  rw [eq]
  apply case_block_missing (by simp [core] : 6+2≤(core p q u v a).1.length)
    (by simpa [core,fromEnd] using start) (by simpa [core,fromEnd] using len') sz
  refine ⟨r,hr,z,hz,by simp [core],by simpa [core,fromEnd] using zp,?_⟩
  simp only [core,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem core_shift (p q u v a d : ℕ) (pq : p<q) (qu : q<u) (uv : u<v) (av : v+2<a) :
    mapRow (sh a d) (core p q u v a)=core p q u v (a+d) := by
  have ha (z : ℕ) (h : z<a) : sh a d z=z := if_pos h
  have own : sh a d a=a+d := by simp [sh]
  have next : sh a d (a+1)=a+d+1 := by simp [sh]; omega
  simp [core,mapRow,ha 0 (by omega),ha 1 (by omega),ha 2 (by omega),
    ha 3 (by omega),ha p (by omega),ha q (by omega),ha u (by omega),ha v (by omega),
    ha (v+1) (by omega),ha (v+2) (by omega),own,next]

def cores (p q u v a : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => cores p q u v a n++[core p q u v (a+n)]

theorem erase_cores {P : Pat} {p q u v a : ℕ} (read : SeamRead P p q)
    (pq : p<q) (qu : q<u) (uv : u<v) (av : v+2<a) (b : base<+:P) :
    ∀ n,Replay n (P++cores p q u v a n) P
  | 0 => by simpa [cores] using Replay.done P
  | n+1 => by
    rw [cores,←List.append_assoc]
    have pref : P<+:P++cores p q u v a n := List.prefix_append ..
    exact .remove (core_del (read.extend pref) pq qu uv (by omega) (b.trans pref))
      (by simpa using erase_cores read pq qu uv av b n)

def loneCoreLimit (P : Pat) (p q u v a : ℕ) : Pat :=
  (P++[core p q u v a])++[nodeRow a (a+1)]

theorem lone_core_E (P : Pat) (p q u v a m : ℕ) (pre : P.length+1=a)
    (pq : p<q) (qu : q<u) (uv : u<v) (av : v+2<a) :
    E (loneCoreLimit P p q u v a) m=some (P++cores p q u v a (2^m)) := by
  let B := [core p q u v a]
  have pos : 0<B.length := by simp [B]
  have hb : ∀ r∈B,∀ z∈r.1,z≤a+B.length := by
    intro r hr z hz
    obtain rfl := List.mem_singleton.mp hr
    simp only [core,B,List.mem_cons,List.not_mem_nil,or_false,List.length_singleton] at hz ⊢
    omega
  let L := suffixLayout a B pos hb
  have width : L.width=1 := rfl
  have blocks : ∀ n,L.blocks a n=cores p q u v a n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Layout.blocks,cores,ih,width]
      change cores p q u v a n++[mapRow (sh a (a+1*n-a)) (core p q u v a)]=_
      rw [show a+1*n-a=n by omega,core_shift p q u v a n pq qu uv av]
  have move := E_suffix pre (by omega : 3≤a) pos hb (a+1) m
  change E (loneCoreLimit P p q u v a) m=some (P++L.blocks a (2^m)) at move
  rwa [blocks] at move

theorem lone_core_rank_iff {P : Pat} {p q u v a : ℕ} {α : Ordinal.{0}}
    (read : SeamRead P p q) (pre : P.length+1=a)
    (pq : p<q) (qu : q<u) (uv : u<v) (av : v+2<a) (b : base<+:P) :
    HasRankRaw (loneCoreLimit P p q u v a) α ↔ HasRankRaw P α := by
  have lim : case (loneCoreLimit P p q u v a)=.limit := by
    obtain ⟨D,e⟩ := b.trans (List.prefix_append P [core p q u v a])
    change case ((P++[core p q u v a])++[nodeRow a (a+1)])=.limit
    rw [←e,case_node]
    simp [show a≠0 by omega]
  rw [limit_rank_iff_replay (stop:=fun _=>P) lim
    (fun m=>lone_core_E P p q u v a (m+1) pre pq qu uv av)
    (fun m=>erase_cores read pq qu uv av b (2^(m+1)))]
  constructor
  · rintro ⟨f,hf,eq⟩
    have supEq : (⨆ m,f m)=f 0 :=
      le_antisymm (Ordinal.iSup_le (fun n=>(hasRankRaw_unique (hf n) (hf 0)).le)) (Ordinal.le_iSup f 0)
    rw [eq,supEq]
    exact hf 0
  · intro h
    exact ⟨fun _=>α,fun _=>h,by simp⟩

end LogicUnity.CrossRepo.WideCoreDeletion

#print axioms LogicUnity.CrossRepo.WideCoreDeletion.seam_in_initial_site
#print axioms LogicUnity.CrossRepo.WideCoreDeletion.lone_core_rank_iff
