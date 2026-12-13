import LogicUnity.Lanes.AstraA8.WideCopy
import LogicUnity.Lanes.AstraA8.HistoryExamples

/-! For every k ≥ 2 a ranked transient moves k names actually used
as sources, with a reusable certified output. -/
namespace LogicUnity.Lanes.AstraA8.Wide
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawMacroLeaves
open LogicUnity.Lanes.AstraA9 Transform.History
variable {P : Pat} {r : R} {i j k n : ℕ}

def spread (k : ℕ) : ℕ → Pat
  | 0 => H₃
  | n+1 => spread k n++[nodeRow (max 3 (n+4-k)) (n+4)]

def history (k : ℕ) := spread k (3*k-2)
def fan (k : ℕ) : R := (List.range' 3 (k+1)++List.range' (2*k+3) (k+1),k)

theorem spread_len (k n) : (spread k n).length=n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spread,ih]

theorem spread_built (h : 2≤k) (n) : Built (dense (n+3)) (spread k n) := by
  induction n with
  | zero => exact three
  | succ n ih =>
    rw [spread,show n+1+3=n+3+1 by omega,dense_succ (by omega),←spread_len k n]
    rw [←spread_len k n] at ih
    have s := ih.real.2
    have len := spread_len k n
    let p := max 3 (n+4-k)
    have a : 3≤p := le_max_left ..
    have b : p<n+4 := by unfold p;omega
    apply Built.line ih
    · rw [nodeRow,if_neg (by omega)]
      refine ⟨valid_snoc s.1 ?_,clean_app s.2.1 ?_,?_⟩
      · rw [len]
        exact ⟨by simp [Increasing,List.pairwise_cons];omega,by simp,rfl,rfl,
          show StepAllowed 6 3 by unfold StepAllowed;decide⟩
      · intro t m
        rw [List.mem_singleton] at m
        subst t;rw [len]
        exact .inr (.inl ⟨_,_,_,a,rfl⟩)
      intro t m
      rcases List.mem_append.mp m with m|m
      · exact s.2.2 _ m
      rw [List.mem_singleton] at m
      subst t;simp
    · intro t _ x _
      rw [dense_mem]
      by_cases e : n+4≤x
      · exact .inr (.inr (.inl (by omega)))
      exact (show x≤2 ∨ 3≤x ∧ x≤(spread k n).length by omega).imp_right Or.inl
    left
    rw [nodeRow,if_neg (by omega)]
    exact Nat.zero_lt_succ _

theorem spread_get (h : 4≤ i) (b : i≤n+3) :
    (spread k n).getD (i-1) ([],0)=nodeRow (max 3 (i-k)) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spread,List.getD_eq_getElem?_getD]
    by_cases e : i=n+4
    · subst i
      rw [show n+4-1=(spread k n).length by rw [spread_len];omega]
      simp
    rw [List.getElem?_append_left (by rw [spread_len];omega),←List.getD_eq_getElem?_getD]
    exact ih (by omega)

theorem fan_len (k) : (fan k).1.length=2*k+2 := by simp [fan];omega

theorem fan_first (a : j≤k) : (fan k).1.getD j 0=3+j := by
  rw [List.getD_eq_getElem _ _ (by rw [fan_len];omega)]
  simp only [fan,List.getElem_append_left (by simp;omega : j<(List.range' 3 (k+1)).length),
    List.getElem_range',one_mul]

theorem fan_last (a : j≤k) : (fan k).1.getD (k+1+j) 0=2*k+3+j := by
  rw [List.getD_eq_getElem _ _ (by rw [fan_len];omega)]
  simp only [fan,List.getElem_append_right (by simp : (List.range' 3 (k+1)).length≤k+1+j),
    List.length_range',List.getElem_range',one_mul,Nat.add_sub_cancel_left]

theorem fan_cuts (k) : cutLo (fan k)=k+3 ∧ cutHi (fan k)=2*k+3 ∧ hd (fan k)=3 := by
  simp only [cutLo,cutHi,hd,fromEnd,fan_len,head_getD,show (fan k).2=k from rfl]
  rw [show 2*k+2-(k+2)=k by omega,show 2*k+2-(k+1)=k+1+0 by omega,
    fan_first le_rfl,fan_last (Nat.zero_le k),fan_first (Nat.zero_le k)]
  omega

theorem fan_valid (h : 2≤k) : Valid (history k++[fan k]) := by
  apply valid_snoc (spread_built h _).real.2.1
  rw [spread_len]
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_lt_range',List.pairwise_lt_range',?_⟩
    intro x mx y my
    obtain ⟨a,e,rfl⟩ := List.mem_range'.mp mx
    obtain ⟨b,d,rfl⟩ := List.mem_range'.mp my
    omega
  · rw [fan_len];omega
  · rw [fromEnd,fan_len,show 2*k+2-2=k+1+(k-1) by omega,fan_last (by omega)];omega
  · rw [fromEnd,fan_len,show 2*k+2-1=k+1+k by omega,fan_last le_rfl];omega
  · rw [fan_len]
    change StepAllowed _ k
    unfold StepAllowed;omega

theorem fan_span (h : 2≤k) :
    r∈spanRows (history k) (fan k) ↔ ∃ j<k,r=nodeRow (3+j) (k+3+j) := by
  have l := (fan_cuts k).1
  have u := (fan_cuts k).2.1
  have size : (spanRows (history k) (fan k)).length=k := by
    rw [spanRows,List.length_take,List.length_drop,history,spread_len,l,u];omega
  have at_j (j) (m : j<(spanRows (history k) (fan k)).length) :
      (spanRows (history k) (fan k))[j]=nodeRow (3+j) (k+3+j) := by
    have g := spread_get (k:=k) (n:=3*k-2) (i:=k+3+j) (by omega) (by omega)
    rw [List.getD_eq_getElem _ _ (by rw [spread_len];omega),
      show max 3 (k+3+j-k)=3+j by omega] at g
    simp only [spanRows,history,l,List.getElem_take,List.getElem_drop] at m ⊢
    rw [←g]
    congr 1;omega
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j,m,rfl⟩
    exact ⟨j,by omega,at_j _ m⟩
  rintro ⟨j,m,rfl⟩
  exact ⟨j,by omega,at_j _ _⟩

theorem fan_action (h : 2≤k) (m : j<k) :
    apEntry (fan k).1 (fan k).2 (3+j)=some (if j=0 then k+3 else 2*k+2+j) := by
  have r := rowAt_last (fan_valid h)
  have ar : arity (fan k)=k := by rw [arity,fan_len,show (fan k).2=k from rfl];omega
  have b := (named r (j:=j) (by omega)).2.2.2.2.2.2
  rw [fan_first m.le,show (fan k).2=k from rfl] at b
  rw [show (fan k).2=k from rfl,b]
  split
  · subst j;rw [Nat.add_zero,fan_first le_rfl,add_comm]
  rw [show k+j=k+1+(j-1) by omega,fan_last (by omega)]
  congr 1;omega

theorem fan_ready (h : 2≤k) :
    Ready (dense (3*k-2+3)) (history k) (fan k) := by
  have row := rowAt_last (fan_valid h)
  obtain ⟨l,u,d⟩ := fan_cuts k
  refine ⟨fan_valid h,d.ge,?_,?_,?_⟩
  · intro r m x mx
    obtain ⟨j,e,rfl⟩ := (fan_span h).mp m
    simp [nodeRow] at mx
    by_cases low : x<3
    · exact (act_ren row d.ge).small x (by omega) (by omega)
    by_cases pre : x<cutLo (fan k)
    · rw [show x=3+j by omega];exact ⟨_,fan_action h e⟩
    exact ⟨_,(dispatch row).mpr ⟨⟨by omega,.inr (.inr (by omega))⟩,rfl⟩⟩
  · intro r m _
    obtain ⟨j,e,rfl⟩ := (fan_span h).mp m
    left;simp [hd,nodeRow]
  intro r m x mx hi lt
  obtain ⟨j,e,rfl⟩ := (fan_span h).mp m
  simp [nodeRow] at mx
  rw [show x=3+j by omega,act_eq row (fan_action h e),dense_mem]
  split <;> omega

theorem many_moves (h : 2≤k) :
    let P := history k
    let q := fan k
    let Y := P++(spanRows P q).map (mapRow (act q))
    Ranked (P++[q]) ∧ Raw.case (P++[q])=.M ∧ M (P++[q])=some Y ∧
    Built (dense (3*k-2+3)) Y ∧ q.1.length=2*k+2 ∧
      ∀ j<k, ∃ t∈spanRows P q, src t=3+j ∧ act q (src t)=(if j=0 then k+3 else 2*k+2+j) := by
  intro P q Y
  have b := spread_built h (3*k-2)
  have a := fan_ready h
  obtain ⟨v,d,f,z,t⟩ := a
  refine ⟨b.terminal (fan_ready h),high_case v d f,(wide b.real.1 b.real.2 v d f z t).2.1,
    b.copy (fan_ready h),fan_len _,?_⟩
  intro j e
  have eq : src (nodeRow (3+j) (k+3+j))=3+j := by simp [src,hd,nodeRow,fromEnd]
  exact ⟨_,(fan_span h).mpr ⟨j,e,rfl⟩,eq,by rw [eq];exact act_eq (rowAt_last v) (fan_action h e)⟩

#print axioms spread_len
#print axioms spread_built
#print axioms spread_get
#print axioms fan_len
#print axioms fan_first
#print axioms fan_last
#print axioms fan_cuts
#print axioms fan_valid
#print axioms fan_span
#print axioms fan_action
#print axioms fan_ready
#print axioms many_moves
end LogicUnity.Lanes.AstraA8.Wide
