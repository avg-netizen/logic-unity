import LogicUnity.CrossRepo.WideStemForest
import LogicUnity.CrossRepo.WideOuterHeadRank

/-! Literal encoding of ordered, repeatable stem forests.
Every row names only older history or its own tree, so
both an outer copy and an internal subtree copy preserve
the exact forest shape. -/
namespace LogicUnity.CrossRepo.WideStemForest

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideOuterHeadTail WideOuterHeadBody
open LogicUnity.CrossRepo.WideWarmExit (firstRow)
open LogicUnity.CrossRepo.WideWarmRibbon (X_head)
open LogicUnity.CrossRepo.WideNativeArchiveCarrier (lead)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

def leads (H : Head) (a c j : ℕ) : ℕ→Pat
  | 0 => []
  | k+1 => leads H a c j k++[lead H.g H.l H.p a c (j+k)]

def emit (H : Head) (a j : ℕ) : Wood→Pat
  | .nil => []
  | .snoc L k K =>
    let v := j+L.rows
    (emit H a j L++[firstRow H.s H.t a v]++leads H a v (v+1) k)++emit H v (v+1+k) K

theorem leads_length (H : Head) (a c j k : ℕ) : (leads H a c j k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [leads,ih]

theorem emit_length (H : Head) (a j : ℕ) (W : Wood) : (emit H a j W).length=W.rows := by
  induction W generalizing a j with
  | nil => rfl
  | snoc L k K ihL ihK =>
    simp only [emit,Wood.rows,List.length_append,List.length_singleton,leads_length,ihL,ihK]
    omega

theorem rows_append (A : Wood) : ∀ B,(A.append B).rows=A.rows+B.rows
  | .nil => by simp [Wood.append,Wood.rows]
  | .snoc L k K => by simp only [Wood.append,Wood.rows,rows_append,Nat.add_assoc]

theorem append_assoc (A B : Wood) : ∀ C,(A.append B).append C=A.append (B.append C)
  | .nil => rfl
  | .snoc L k K => by rw [Wood.append,Wood.append,Wood.append,append_assoc]

theorem append_nil_left : ∀ (W : Wood),Wood.nil.append W=W
  | .nil => rfl
  | .snoc L k K => by rw [Wood.append,append_nil_left]

theorem emit_append (H : Head) (a j : ℕ) (A B : Wood) :
    emit H a j (A.append B)=emit H a j A++emit H a (j+A.rows) B := by
  induction B with
  | nil => simp [Wood.append,emit]
  | snoc L k K ih =>
    simp only [Wood.append,emit,ih,rows_append,Nat.add_assoc,List.append_assoc]

theorem leads_even (H : Head) (a c j k : ℕ) :
    ∀ r∈leads H a c j k,suitable r.1=false := by
  induction k with
  | zero => simp [leads]
  | succ k ih =>
    intro r hr
    rw [leads] at hr
    rcases List.mem_append.mp hr with old|new
    · exact ih r old
    · obtain rfl := List.mem_singleton.mp new
      simp [lead,suitable]

theorem emit_even (H : Head) (a j : ℕ) (W : Wood) :
    ∀ r∈emit H a j W,suitable r.1=false := by
  induction W generalizing a j with
  | nil => simp [emit]
  | snoc L k K ihL ihK =>
    intro r hr
    simp only [emit,List.mem_append] at hr
    rcases hr with ((old|one)|stems)|inside
    · exact ihL a j r old
    · obtain rfl := List.mem_singleton.mp one
      simp [firstRow,X_head,suitable]
    · exact leads_even H _ _ _ _ r stems
    · exact ihK _ _ r inside

theorem emit_stable {P : Pat} (p : Stable P) (H : Head) (a j : ℕ) (W : Wood) :
    Stable (P++emit H a j W) := stable_even_suffix p (emit_even H a j W)

theorem lead_bounds (H : Head) {a c j k : ℕ} (aj : a≤j) (cj : c≤j) (old : H.p≤j) :
    ∀ r∈leads H a c j k,∀ x∈r.1,x≤j+k := by
  induction k with
  | zero => simp [leads]
  | succ k ih =>
    intro r hr x hx
    rw [leads] at hr
    rcases List.mem_append.mp hr with old'|new
    · exact (ih r old' x hx).trans (by omega)
    · obtain rfl := List.mem_singleton.mp new
      have A := H.leadOrder
      have B := H.leadCut
      simp only [lead,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega

theorem emit_bounds (H : Head) {a j : ℕ} (old : H.a≤a) (aj : a≤j) (W : Wood) :
    ∀ r∈emit H a j W,∀ x∈r.1,x≤j+W.rows := by
  induction W generalizing a j with
  | nil => simp [emit]
  | snoc L k K ihL ihK =>
    intro r hr x hx
    have bound := H.firstBelow
    have st := H.firstOrder
    have lp := H.leadBelow
    simp only [emit,List.mem_append] at hr
    rw [Wood.rows]
    rcases hr with ((before|one)|stems)|inside
    · have z := ihL old aj r before x hx
      omega
    · obtain rfl := List.mem_singleton.mp one
      simp only [firstRow,X_head,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega
    · have z := lead_bounds H (a:=a) (c:=j+L.rows) (j:=j+L.rows+1) (k:=k)
        (by omega) (by omega) (by omega) r stems x hx
      omega
    · have z := ihK (by omega : H.a≤j+L.rows) (by omega : j+L.rows≤j+L.rows+1+k) r inside x hx
      omega

theorem first_emit_shift (H : Head) {a c j : ℕ} (hc : H.a≤c) (cj : c≤j) (e : ℕ) :
    mapRow (sh c e) (firstRow H.s H.t a j)=firstRow H.s H.t (sh c e a) (j+e) := by
  have st := H.firstOrder
  have below := H.firstBelow
  have low : ∀ {x},x<c→sh c e x=x := fun h=>if_pos h
  have high : ∀ {x},c≤x→sh c e x=x+e := fun h=>if_neg (not_lt.mpr h)
  simp only [mapRow,firstRow,X_head,List.map_cons,List.map_nil,low (show H.s<c by omega),
    low (show H.t<c by omega),low (show H.t+1<c by omega),high cj,
    high (show c≤j+1 by omega),show j+1+e=j+e+1 by omega]

theorem leads_shift (H : Head) {a b c j : ℕ} (hc : H.a≤c) (cj : c≤j) (e k : ℕ) :
    (leads H a b j k).map (mapRow (sh c e))=leads H (sh c e a) (sh c e b) (j+e) k := by
  have gl := H.leadOrder
  have lp := H.leadCut
  have pa := H.leadBelow
  have low : ∀ {x},x<c→sh c e x=x := fun h=>if_pos h
  have high : ∀ {x},c≤x→sh c e x=x+e := fun h=>if_neg (not_lt.mpr h)
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [leads,List.map_append,List.map_singleton,ih]
    simp only [mapRow,lead,List.map_cons,List.map_nil,low (show H.g<c by omega),
      low (show H.l<c by omega),low (show H.l+1<c by omega),low (show H.p<c by omega),
      high (show c≤j+k by omega),high (show c≤j+k+1 by omega),
      show j+k+e=j+e+k by omega,show j+k+1+e=j+e+k+1 by omega]

theorem emit_shift (H : Head) {a c j : ℕ} (hc : H.a≤c) (cj : c≤j) (e : ℕ) (W : Wood) :
    (emit H a j W).map (mapRow (sh c e))=emit H (sh c e a) (j+e) W := by
  induction W generalizing a j with
  | nil => rfl
  | snoc L k K ihL ihK =>
    simp only [emit,List.map_append,List.map_singleton,ihL cj,
      first_emit_shift H hc (show c≤j+L.rows by omega),
      leads_shift H hc (show c≤j+L.rows+1 by omega),
      ihK (show c≤j+L.rows+1+k by omega),
      show sh c e (j+L.rows)=j+L.rows+e by exact if_neg (by omega),
      show j+L.rows+e=j+e+L.rows by omega,
      show j+L.rows+1+e=j+e+L.rows+1 by omega,
      show j+L.rows+1+k+e=j+e+L.rows+1+k by omega]

theorem leads_head_shift (H : Head) (s a c j k : ℕ) :
    leads (H.shift s) a c j k=leads H a c j k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [leads,leads,ih]; rfl

theorem emit_head_shift (H : Head) (s a j : ℕ) (W : Wood) :
    emit (H.shift s) a j W=emit H a j W := by
  induction W generalizing a j with
  | nil => rfl
  | snoc L k K ihL ihK => simp only [emit,ihL,ihK,leads_head_shift]; rfl

end LogicUnity.CrossRepo.WideStemForest
