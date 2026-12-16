import LogicUnity.CrossRepo.AppFiniteMTransport
import LogicUnity.CrossRepo.RawZeroPrefixRecovery

namespace LogicUnity.CrossRepo.AppSingleLevelPathBudget

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawCallOrder RawStableFrontier RawStablePrefixAccess RawPersistentPrefix
open CheckedRawCallOrder
open AppFiniteCriticalAction AppFiniteSourceSupply AppFiniteLimitTransport
open RawZeroPrefixRecovery (trim ZeroPath)

theorem shorten_one {K c x y n} (H : Lined K c (n+2) x y) (active : y<K) :
    Lined K c (n+1) x y := by
  obtain ⟨z',⟨z,H,a,ac,az,azz⟩,b,bc,bz,bzy⟩ := H
  let t := LTerm.dot b a
  have tz' : sigN K t = z' := by dsimp [t]; rw [sigN_app,ac,bz]
  have tz : actN K t z' = actN K b z := by
    rw [← bz]
    change actN K (.dot b a) (actN K b c) = _
    rw [actN_app,az]
  have ty : actN K t (actN K b z) = y := by
    change actN K (.dot b a) (actN K b z) = _
    rw [actN_app,azz,bzy]
  have tail : Lined K c (n+2) x y := ⟨z',⟨z,H,a,ac,az,azz⟩,b,bc,bz,bzy⟩
  have pre : Lined K c (n+1) x z' := ⟨z,H,a,ac,az,azz⟩
  have head : c<z := (AppFiniteLimitTransport.Lined.start H).trans_le (AppFiniteLimitTransport.Lined.le H)
  have zy : z ≤ y := by
    have z'z : z ≤ z' := by
      have e := actN_mono K a head.le
      rwa [az,azz] at e
    have z'y : z' ≤ y := by
      have hcz' := head.le.trans z'z
      have e := actN_mono K b hcz'
      rwa [bz,bzy] at e
    exact z'z.trans z'y
  have zz' : z < z' := by
    have lt := actN_strict_active (a:=a) head (az.symm ▸ zy.trans_lt active)
    rwa [az,azz] at lt
  have tf : actN K t z = z := actN_fix (tz'.symm ▸ zz')
  obtain ⟨w,hw⟩ := exact_composite K t a
  obtain ⟨q,hq⟩ := exact_composite K t w
  have qact : ∀ i ≤ K, actN K q i = actN K t (actN K t (actN K a i)) := by
    intro i hi
    rw [hq i hi,hw i hi]
  have qc : actN K q c = z := by
    rw [qact c (head.le.trans (zy.trans active.le)),az,tf,tf]
  have qz : actN K q z = y := by rw [qact z (zy.trans active.le),azz,tz,ty]
  have qcrit : sigN K q = c := by
    apply le_antisymm
    · by_contra! lt
      have e := actN_fix (a:=q) lt
      omega
    · by_contra! lt
      have e := qact (sigN K q) (sigN_le _ _)
      have f : actN K t (sigN K q) = sigN K q :=
        actN_fix (tz'.symm ▸ lt.trans (head.trans zz'))
      simp only [actN_fix (a:=a) (ac.symm ▸ lt),f] at e
      exact (actN_moves (lt.trans (head.trans_le (zy.trans active.le)))).ne e.symm
  exact ⟨z,H,q,qcrit,qc,qz⟩

theorem shorten {K c x y m B} (hm : 0<m) (mb : m≤B) (H : Lined K c B x y) (h : y<K) :
    Lined K c m x y := by
  induction B with
  | zero => omega
  | succ B ih =>
    rcases eq_or_lt_of_le mb with rfl|lt
    · exact H
    · have mB : m ≤ B := by omega
      cases B with
      | zero => omega
      | succ B => exact ih mB (shorten_one H h)

structure Chart (K B : ℕ) (P : Pat) where
  valid : Valid P
  theta : ℕ → ℕ
  good : Good K theta (P.length+1)
  words : List LTerm
  rows : Rows K theta P words
  word : LTerm
  last : words.getLast? = some word
  lined : Lined K (theta 0) B (theta 1) (theta 2)

def Chart.top {K B P} (C : Chart K B P) : ℕ := C.theta (P.length+1)

def Chart.key {K B P} (C : Chart K B P) : ℕ := 2^C.top + depth C.top C.word

theorem Chart.key_lt {K B P} (C : Chart K B P) : C.key < 2^(C.top+1) := by
  have pos := (evalL_range C.top C.word).1
  have bound := (evalL_range C.top C.word).2
  unfold Chart.key depth
  rw [pow_succ]
  omega

theorem Chart.key_lt_table {K B P} (C : Chart K B P) : C.key < 2^K :=
  C.key_lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt C.good.active))

theorem Chart.key_of_top_lt {K B P Q} (C : Chart K B P) (D : Chart K B Q)
    (h : D.top < C.top) : D.key < C.key :=
  D.key_lt.trans_le ((Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)).trans
    (Nat.le_add_right ..))

theorem Chart.length_le {K B P} (C : Chart K B P) : P.length+1 ≤ C.top := by
  have h : ∀ i ≤ P.length+1, i ≤ C.theta i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro bound
      have := ih (Nat.le_of_succ_le bound)
      have hh : C.theta i < C.theta i.succ := C.good.mono (Nat.lt_succ_self i) bound
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le bound)).trans_lt hh)
  exact h _ le_rfl

theorem rows_last_exists {K θ P words} (R : Rows K θ P words) (v : Valid P) :
    ∃ w, words.getLast? = some w := by
  cases e : words.getLast? with
  | some w => exact ⟨w,rfl⟩
  | none =>
    have h := List.getLast?_eq_none_iff.mp e
    have len := R.length_eq
    rw [h,List.length_nil] at len
    have := v.base_len
    omega

theorem make_rows {K θ P} (h : ∀ r∈P, ∃ w, Row K w (r.1.map θ) r.2) :
    ∃ ws, Rows K θ P ws := by
  induction P with
  | nil => exact ⟨[],.nil⟩
  | cons r p ih =>
    obtain ⟨w,hw⟩ := h r (by simp)
    obtain ⟨ws,rs⟩ := ih (fun a ha => h a (by simp [ha]))
    exact ⟨w::ws,.cons hw rs⟩

theorem initial {K B P} (v : Valid P) (hb : 0<B) (sep : evalL K (uL (B+P.length)) ≠ 2^K) :
    ∃ C : Chart K B P, C.top = rail K (B+P.length) := by
  obtain ⟨inc,band,all,line,cap⟩ := source_chart v hb sep
  obtain ⟨ws,rows⟩ := make_rows all
  obtain ⟨last,hw⟩ := rows_last_exists rows v
  exact ⟨⟨v,_,⟨fun ij jN => inc _ _ ij jN,band _ le_rfl⟩,ws,rows,last,hw,line⟩,cap⟩

theorem Chart.prefix {K B P Q} (C : Chart K B P) (pre : Q <+: P) (v : Valid Q) :
    ∃ D : Chart K B Q, D.top ≤ C.top ∧ D.key ≤ C.key := by
  rcases eq_or_lt_of_le pre.length_le with e|lt
  · cases pre.eq_of_length e
    exact ⟨C,le_rfl,le_rfl⟩
  · have t : P.take Q.length = Q := (List.prefix_iff_eq_take.mp pre).symm
    have R : Rows K C.theta Q (C.words.take Q.length) := by
      simpa only [t] using AppFiniteMTransport.take_rows C.rows pre.length_le
    obtain ⟨w,hw⟩ := rows_last_exists R v
    let D : Chart K B Q := ⟨v,C.theta,C.good.restrict (by omega),_,R,w,hw,C.lined⟩
    have down : D.top < C.top := C.good.mono (by omega) le_rfl
    exact ⟨D,down.le,(C.key_of_top_lt D down).le⟩

abbrev Move := AppDyadicBoundedPaths.Move

theorem Chart.edge {K B P Q} (C : Chart K B P) {j : ℕ}
    (run : rawStep P j = some Q) (fits : case P = .limit → j+1≤B) :
    ∃ D : Chart K B Q, D.top ≤ C.top ∧ D.key < C.key := by
  have vQ := raw_call_valid C.valid run
  have cut (eq : Q=P.dropLast) : ∃ D : Chart K B Q, D.top ≤ C.top ∧ D.key < C.key := by
    have pre : Q <+: P := eq.symm ▸ List.dropLast_prefix P
    have lt : Q.length < P.length := by
      have := C.valid.base_len
      rw [eq,List.length_dropLast]
      omega
    have t : P.take Q.length = Q := (List.prefix_iff_eq_take.mp pre).symm
    have R : Rows K C.theta Q (C.words.take Q.length) := by
      simpa only [t] using AppFiniteMTransport.take_rows C.rows pre.length_le
    obtain ⟨w,hw⟩ := rows_last_exists R vQ
    let D : Chart K B Q := ⟨vQ,C.theta,C.good.restrict (by omega),_,R,w,hw,C.lined⟩
    have down : D.top < C.top := C.good.mono (by omega) le_rfl
    exact ⟨D,down.le,C.key_of_top_lt D down⟩
  cases tag : case P with
  | zero => simp [rawStep,tag] at run
  | del =>
    exact cut ((show j=0 ∧ P.dropLast=Q by simpa [rawStep,tag] using run).2.symm)
  | successor =>
    exact cut ((show j=0 ∧ P.dropLast=Q by simpa [rawStep,tag] using run).2.symm)
  | limit =>
    have h2 : 2≤P.length+1 := by have := C.valid.base_len; omega
    have small := shorten (Nat.succ_pos j) (fits tag) C.lined
      ((C.good.le h2 le_rfl).trans_lt C.good.active)
    obtain ⟨Y,ψ,ws,q,l,prev,rc,g,v,rows,hw,keep,cap,_,app,d1,d2⟩ :=
      realize_limit_step C.valid tag C.rows C.good C.last small
    have eq : Y=Q := Option.some.inj (rc.symm.trans run)
    subst Y
    have lin : Lined K (ψ 0) B (ψ 1) (ψ 2) := by
      rw [keep 0 (by have := C.valid.base_len; omega),
        keep 1 (by have := C.valid.base_len; omega),
        keep 2 C.valid.base_len]
      exact C.lined
    let D : Chart K B Q := ⟨v,ψ,g,ws,rows,q,hw,lin⟩
    have ht : D.top = C.top := cap
    refine ⟨D,ht.le,?_⟩
    have dd : depth C.top D.word < depth C.top C.word := d1.trans d2
    unfold Chart.key
    rw [ht]
    exact Nat.add_lt_add_left dd _
  | M =>
    have cp := (show j=0 ∧ M P=some Q by simpa [rawStep,tag] using run).2
    obtain ⟨ψ,ws,q,g,v,rows,hw,cap,dd,keep,lin⟩ :=
      AppFiniteMTransport.realize_M C.valid C.rows C.good C.last cp C.lined
    let D : Chart K B Q := ⟨v,ψ,g,ws,rows,q,hw,lin⟩
    have ht : D.top = C.top := cap
    refine ⟨D,ht.le,?_⟩
    unfold Chart.key
    rw [ht]
    exact Nat.add_lt_add_left dd _

theorem Chart.move {K B P R} (C : Chart K B P) (move : Move B R P) :
    ∃ D : Chart K B R, D.top ≤ C.top ∧ D.key < C.key := by
  obtain ⟨j,Q,run,fits,pre,base⟩ := move
  obtain ⟨D,hT,hK⟩ := C.edge run fits
  have bp := List.prefix_of_prefix_length_le D.valid.starts pre (by simpa [Raw.base] using base)
  obtain ⟨E,hE,hK'⟩ := D.prefix pre (D.valid.prefix bp pre)
  exact ⟨E,hE.trans hT,hK'.trans_lt hK⟩

theorem Chart.path {K B} (w : ℕ → Pat) (C : Chart K B (w 0)) (n : ℕ)
    (edges : ∀ i<n, Move B (w (i+1)) (w i)) :
    ∃ D : Chart K B (w n), D.top ≤ C.top ∧ D.key+n ≤ C.key := by
  induction n with
  | zero => exact ⟨C,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨D,top,budget⟩ := ih (fun i hi => edges i (by omega))
    obtain ⟨E,t,k⟩ := D.move (edges n (by omega))
    exact ⟨E,t.trans top,by omega⟩

/-- All bounded E widths can vary independently along the path.
The certificate is one separation of one literal generator word. -/
theorem single_level_path_budget {K B : ℕ} (hB : 0<B) (w : ℕ → Pat) (v : Valid (w 0))
    (sep : evalL K (uL (B+(w 0).length)) ≠ 2^K) (n : ℕ)
    (edges : ∀ i<n, Move B (w (i+1)) (w i)) :
    (w n).length+1 ≤ rail K (B+(w 0).length) ∧ n < 2^K := by
  obtain ⟨C,top⟩ := initial v hB sep
  obtain ⟨D,t,k⟩ := C.path w n edges
  refine ⟨top ▸ D.length_le.trans t,?_⟩
  exact (show n≤C.key by omega).trans_lt C.key_lt_table

theorem Chart.acces {K B P} (C : Chart K B P) : Acc (Move B) P := by
  generalize eq : C.key = n
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    refine Acc.intro P ?_
    intro Q mv
    obtain ⟨D,_,dn⟩ := C.move mv
    exact ih D.key (eq ▸ dn) D rfl

theorem bounded_acc {K B P} (v : Valid P) (hB : 0<B)
    (sep : evalL K (uL (B+P.length)) ≠ 2^K) : Acc (Move B) P := by
  obtain ⟨C,_⟩ := initial v hB sep
  exact C.acces

/-- A genuinely infinite bounded-width path, were one to exist, would
force one specified generator word to be the identity at every stage. -/
theorem infinite_path_forces_identity {B : ℕ} (hB : 0<B) (w : ℕ → Pat) (v : Valid (w 0))
    (edges : ∀ i, Move B (w (i+1)) (w i)) :
    ∀ K, evalL K (uL (B+(w 0).length)) = 2^K := by
  intro K
  by_contra sep
  exact (Nat.lt_irrefl _) (single_level_path_budget hB w v sep (2^K) (fun i _ => edges i)).2

private theorem zero_required {P : Pat} (n : 2 < P.length) : needs P 0 := by
  have nonzero : case P ≠ .zero := by
    intro eq
    have size : P.length ≠ 2 := by omega
    unfold case at eq
    rw [if_neg size] at eq
    split at eq
    · contradiction
    unfold kind at eq
    rw [if_neg size] at eq
    cases last : P.getLast? with
    | none => simp [last] at eq
    | some r =>
      rcases r with ⟨t,step⟩
      simp only [last] at eq
      split at eq
      · contradiction
      · split at eq <;> contradiction
  cases c : case P <;> simp_all [needs]

theorem trim_chart {K : ℕ} {k : ℕ} (base : 2 ≤ k) :
    ∀ fuel (P : Pat) (C : Chart K 1 P), Stable P → k ≤ P.length →
      C.key ≤ fuel → trim k fuel P = some (P.take k) ∧
        ∃ n ≤ fuel, ZeroPath n P (P.take k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro P C st fit hf
    by_cases same : P.length = k
    · simp only [trim,same,if_true,List.take_of_length_le same.le]
      exact ⟨trivial,0,le_rfl,.nil P⟩
    · have lt : k < P.length := lt_of_le_of_ne fit (Ne.symm same)
      obtain ⟨Q,run,_⟩ := required_valid_call C.valid (zero_required (base.trans_lt lt))
      obtain ⟨D,_,key⟩ := C.edge run (fun _ => le_rfl)
      omega
  | succ fuel ih =>
    intro P C st fit hf
    by_cases same : P.length = k
    · simp only [trim,same,if_true,List.take_of_length_le same.le]
      exact ⟨trivial,0,zero_le,.nil P⟩
    · have lt : k < P.length := lt_of_le_of_ne fit (Ne.symm same)
      obtain ⟨Q,run,_⟩ := required_valid_call C.valid (zero_required (base.trans_lt lt))
      obtain ⟨D,_,key⟩ := C.edge run (fun _ => le_rfl)
      have keep := stable_step_prefix C.valid st ⟨0,run⟩
      have fitD : k ≤ P.dropLast.length := by rw [List.length_dropLast]; omega
      have eq : P.take k = Q.take k :=
        (prefix_take (List.dropLast_prefix P) fitD).symm.trans (prefix_take keep fitD)
      obtain ⟨ev,n,nle,path⟩ := ih Q D (raw_stable C.valid st ⟨0,run⟩)
        (fitD.trans keep.length_le) (by omega)
      have pre : P.take k <+: P := List.take_prefix ..
      rw [eq] at pre ⊢
      refine ⟨?_,n+1,Nat.succ_le_succ nle,.cons pre run path⟩
      simp [trim,same,run,ev]

/-- The earlier Total F hypothesis is wholly removed from the local
prefix recovery algorithm, not just from its fuel estimate. -/
theorem trim_one_level {K P k} (v : Valid P) (st : Stable P) (base : 2≤k)
    (fit : k≤P.length) (sep : evalL K (uL (1+P.length)) ≠ 2^K) :
    trim k (2^K) P = some (P.take k) ∧ ∃ n≤2^K, ZeroPath n P (P.take k) := by
  obtain ⟨C,_⟩ := initial v (by decide : 0<1) sep
  exact trim_chart base _ _ C st fit C.key_lt_table.le

end LogicUnity.CrossRepo.AppSingleLevelPathBudget

#print axioms LogicUnity.CrossRepo.AppSingleLevelPathBudget.shorten
#print axioms LogicUnity.CrossRepo.AppSingleLevelPathBudget.Chart.edge
#print axioms LogicUnity.CrossRepo.AppSingleLevelPathBudget.single_level_path_budget
#print axioms LogicUnity.CrossRepo.AppSingleLevelPathBudget.bounded_acc
#print axioms LogicUnity.CrossRepo.AppSingleLevelPathBudget.infinite_path_forces_identity
#print axioms LogicUnity.CrossRepo.AppSingleLevelPathBudget.trim_one_level

