import LogicUnity.CrossRepo.WideNativeHeadReduction

/-! The first fan of a single-head limit opens a literal
word of first-row copies. Its selected row returns through
the earlier first history. The next genuine limit reads
from the older anchor u, not the active head v. -/
namespace LogicUnity.CrossRepo.WideNativeHeadFan

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideFirstHistory WideWarmExit WideWarmRibbon WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.WideNativeEmptyDescent (headLimit)
open LogicUnity.CrossRepo.WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideArchive (Slice)

def replicas (s t u v : ℕ) : ℕ→Pat
  | 0 => []
  | d+1 => replicas s t u v d++[firstRow s t u (v+d)]

theorem replica_even (s t u v : ℕ) :
    ∀ d,∀ r∈replicas s t u v d,suitable r.1=false
  | 0 => by simp [replicas]
  | d+1 => by
    intro r hr
    rw [replicas] at hr
    rcases List.mem_append.mp hr with old|last
    · exact replica_even s t u v d r old
    · obtain rfl := List.mem_singleton.mp last
      simp [firstRow,X_head,suitable]

theorem replica_length (s t u v : ℕ) :
    ∀ d,(replicas s t u v d).length=d
  | 0 => rfl
  | d+1 => by simp [replicas,replica_length s t u v d]

theorem replicas_front (s t u v : ℕ) (d : ℕ) :
    replicas s t u v (d+1)=[firstRow s t u v]++replicas s t u (v+1) d := by
  induction d with
  | zero => simp [replicas]
  | succ d ih =>
    rw [replicas,ih,replicas]
    rw [show v+(d+1)=v+1+d by omega]
    simp only [List.append_assoc]

theorem first_shift {s t u v : ℕ} (st : s<t) (tu : t+2<u) (uv : u<v) (d : ℕ) :
    mapRow (sh v d) (firstRow s t u v)=firstRow s t u (v+d) := by
  have fix (x : ℕ) (lo : x<v) : sh v d x=x := if_pos lo
  have hi (x : ℕ) (lo : v≤x) : sh v d x=x+d := if_neg (not_lt.mpr lo)
  simp only [mapRow,firstRow,X_head,List.map_cons,List.map_nil,fix s (by omega),fix t (by omega),
    fix (t+1) (by omega),fix u uv,hi v le_rfl,hi (v+1) (by omega)]
  rw [show v+1+d=v+d+1 by omega]

theorem replica_layout {s t u v : ℕ} (st : s<t) (tu : t+2<u) (uv : u<v)
    (bd : ∀ r∈[firstRow s t u v],∀ x∈r.1,x≤v+[firstRow s t u v].length) (q : ℕ) :
    (suffixLayout v [firstRow s t u v] (by simp) bd).blocks v q=replicas s t u v q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Layout.blocks,ih,replicas]
    change _++[mapRow (sh v (v+1*q-v)) (firstRow s t u v)]=_
    rw [Nat.one_mul,Nat.add_sub_cancel_left,first_shift st tu uv]

theorem first_fan {P : Pat} {s t u v : ℕ} (st : s<t) (tu : t+2<u) (uv : u<v)
    (addr : P.length=v) (row : (⟨v,[firstRow s t u v]⟩ : Slice).Present P) (m : ℕ) :
    let d := WideNativePortWarmLanding.copies m
    let Q := P++replicas s t u (v+1) (d-1)
    E (P++[nodeRow v (v+1)]) (m+1)=some (Q++[firstRow s t u (v+d)]) ∧
      Q.length+1=v+d := by
  let d := WideNativePortWarmLanding.copies m
  let Q := P++replicas s t u (v+1) (d-1)
  have dp : 0<d := by
    unfold d WideNativePortWarmLanding.copies
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  have de : d+1=2^(m+1) := by
    unfold d WideNativePortWarmLanding.copies
    have := Nat.two_pow_pos (m+1)
    omega
  obtain ⟨A,B,pos,shape⟩ := row
  change A.length+1=v at pos
  change P=A++[firstRow s t u v]++B at shape
  have b0 : B=[] := by
    apply List.length_eq_zero_iff.mp
    rw [shape,List.length_append,List.length_append,List.length_singleton] at addr
    omega
  subst B
  rw [List.append_nil] at shape
  have bd : ∀ r∈[firstRow s t u v],∀ x∈r.1,x≤v+[firstRow s t u v].length := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp [firstRow,X_head] at hx
    simp
    omega
  have fan := E_suffix pos (by omega : 3≤v) (by simp : 0<[firstRow s t u v].length) bd (v+1) (m+1)
  rw [replica_layout st tu uv,←de,replicas] at fan
  have mid : replicas s t u v d=[firstRow s t u v]++replicas s t u (v+1) (d-1) := by
    conv_lhs => arg 5; rw [show d=(d-1)+1 by omega]
    exact replicas_front _ _ _ _ _
  rw [mid,←List.append_assoc,←shape,←List.append_assoc] at fan
  exact ⟨by simpa only [←shape,Q,d] using fan,by simp only [Q,List.length_append,replica_length,addr]; omega⟩

theorem child {P : Pat} {u v h : ℕ} (H : FirstHistory P u v h) (addr : P.length=v)
    (st : Stable P) (baseP : base<+:P) (m : ℕ) :
    ∃ Q A, E (P++[nodeRow v (v+1)]) (m+1)=some A ∧
      Replay h A (Q++[nodeRow u (v+WideNativePortWarmLanding.copies m)]) ∧
      Stable Q ∧ P<+:Q ∧ Q.length+1=v+WideNativePortWarmLanding.copies m ∧
      case (Q++[nodeRow u (v+WideNativePortWarmLanding.copies m)])=.limit := by
  let d := WideNativePortWarmLanding.copies m
  have limit_of (Q : Pat) (inc : P<+:Q) (up : 0<u) : case (Q++[nodeRow u (v+d)])=.limit := by
    obtain ⟨T,e⟩ := baseP.trans inc
    rw [←e,case_node]
    simp [up.ne']
  cases H with
  | native lo uv read =>
    let Q := P++replicas 0 1 u (v+1) (d-1)
    have r : (⟨v,[firstRow 0 1 u v]⟩ : Slice).Present P := read
    obtain ⟨e,a⟩ := first_fan (show (0:ℕ)<1 by decide) lo uv addr r m
    have eq : firstRow 0 1 u (v+d)=nodeRow u (v+d) := by simp [firstRow,X_head,nodeRow,show u≠0 by omega]
    rw [eq] at e
    have inc : P<+:Q := List.prefix_append ..
    exact ⟨Q,_,e,.done _,stable_even_suffix st (replica_even _ _ _ _ _),inc,a,limit_of Q inc (by omega)⟩
  | @shifted s t u v k prev lo uv read =>
    let Q := P++replicas s t u (v+1) (d-1)
    obtain ⟨e,a⟩ := first_fan prev.addresses.2 lo uv addr read m
    have inc : P<+:Q := List.prefix_append ..
    have ready := stable_even_suffix st (replica_even s t u (v+1) (d-1))
    have sz : Q.length≠1 := by have e : 2≤Q.length := (baseP.trans inc).length_le; omega
    have ret := (prev.extend inc).first_return u (v+d) (by omega) sz ready
    exact ⟨Q,_,e,ret,ready,inc,a,limit_of Q inc (by omega)⟩

theorem head_child {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (m : ℕ) :
    ∃ Q A,E (headLimit C) (m+1)=some A ∧
      Replay C.depth A (Q++[nodeRow C.u (C.v+WideNativePortWarmLanding.copies m)]) ∧
      Stable Q ∧ C.before<+:Q ∧ Q.length+1=C.v+WideNativePortWarmLanding.copies m ∧
      case (Q++[nodeRow C.u (C.v+WideNativePortWarmLanding.copies m)])=.limit := by
  have addr : C.before.length=C.v := by
    have h := C.addr
    omega
  simpa only [headLimit,adj] using child C.history addr C.stable C.base_in m

end LogicUnity.CrossRepo.WideNativeHeadFan

#print axioms LogicUnity.CrossRepo.WideNativeHeadFan.head_child
