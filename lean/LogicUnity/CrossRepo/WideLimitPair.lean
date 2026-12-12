import LogicUnity.CrossRepo.WideNormalizationTrace

/-! The next limit after cleanup has two ordinary child rows.
The first E repeats one child. The following E reads the
older caller and its complete retained tape, not only those
ordinary children. -/
namespace LogicUnity.CrossRepo.WideLimitPair

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6.BlockAmplification

def children (a j : ℕ) : ℕ → Pat
  | 0 => []
  | k+1 => children a j k ++ [nodeRow a (j+k)]

theorem children_length (a j k : ℕ) : (children a j k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [children,ih]

theorem children_bound {a j k : ℕ} (ha : a<j) :
    ∀ r∈children a j k, ∀ x∈r.1, x≤j+k := by
  induction k with
  | zero => simp [children]
  | succ k ih =>
    intro r hr x hx
    rcases List.mem_append.mp hr with old|new
    · exact (ih _ old _ hx).trans (by omega)
    · rw [List.mem_singleton.mp new] at hx
      by_cases za : a=0
      · simp [nodeRow,za] at hx; omega
      · simp [nodeRow,za] at hx; omega

private def childLayout (a j : ℕ) (ha : a<j) (_jt : 3≤j) : Layout :=
  suffixLayout j [nodeRow a j] (by simp)
    (by simpa [children] using children_bound (k:=1) ha)

private theorem childLayout_blocks (a j : ℕ) (ha : a<j) (jt : 3≤j) (k : ℕ) :
    (childLayout a j ha jt).blocks j k=children a j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Layout.blocks,children,ih]
    have pre : sh j k a=a := by simp [sh,ha]
    have o : sh j k 0=0 := by simp [sh,show 0<j by omega]
    have u : sh j k 1=1 := by simp [sh,show 1<j by omega]
    have d : sh j k 2=2 := by simp [sh,show 2<j by omega]
    have jj : sh j k j=j+k := by simp [sh]
    have js : sh j k (j+1)=j+k+1 := by simp [sh]; omega
    change children a j k ++
      [mapRow (sh j (j+1*k-j)) (nodeRow a j)] =
        children a j k ++ [nodeRow a (j+k)]
    rw [show j+1*k-j=k by omega]
    by_cases za : a=0 <;> simp [nodeRow,za,mapRow,o,u,d,pre,jj,js]

def paired (P : Pat) (a j : ℕ) : Pat :=
  (P++[nodeRow a j])++[nodeRow j (j+1)]

theorem first_E (P : Pat) (a j m : ℕ) (pre : P.length+1=j) (ha : a<j) (jt : 3≤j) :
    E (paired P a j) m=some (P++children a j (2^m)) := by
  have bound : ∀ r∈[nodeRow a j], ∀ x∈r.1, x≤j+[nodeRow a j].length := by
    simpa [children] using children_bound (k:=1) ha
  have eq := E_suffix (h:=j) (U:=P) (B:=[nodeRow a j]) pre jt (by simp) bound (j+1) m
  change E (paired P a j) m=some (P++(childLayout a j ha jt).blocks j (2^m)) at eq
  rwa [childLayout_blocks] at eq

def between (W : Pat) (a j k : ℕ) : Pat := W++children a j k

theorem between_bound (W : Pat) (a j k : ℕ)
    (len : a+W.length=j) (ha : a<j)
    (bound : ∀ r∈W, ∀ x∈r.1, x≤j) :
    ∀ r∈between W a j k, ∀ x∈r.1, x≤a+(between W a j k).length := by
  intro r hr x hx
  simp only [between,List.length_append,children_length,←Nat.add_assoc,len]
  rcases List.mem_append.mp hr with old|fresh
  · exact (bound _ old _ hx).trans (by omega)
  · exact children_bound ha _ fresh _ hx

theorem between_nonempty (W : Pat) (a j k : ℕ)
    (len : a+W.length=j) (ha : a<j) : 0<(between W a j k).length := by
  simp [between,children_length]
  omega

def transported (W : Pat) (a j k m : ℕ)
    (len : a+W.length=j) (ha : a<j)
    (bound : ∀ r∈W, ∀ x∈r.1, x≤j) : Pat :=
  (suffixLayout a (between W a j k) (between_nonempty W a j k len ha)
    (between_bound W a j k len ha bound)).blocks a (2^m)

/-- All grandchildren of the paired terminal have a fixed earlier
window followed by the first k−1 siblings in each repeated block.
The returned equation identifies the rows and not just the length. -/
theorem second_E (U W : Pat) (a j k m : ℕ)
    (pre : U.length+1=a) (alt : 3≤a) (len : a+W.length=j) (ha : a<j)
    (bound : ∀ r∈W, ∀ x∈r.1, x≤j) :
    E ((U++W)++children a j (k+1)) m =
      some (U++transported W a j k m len ha bound) := by
  unfold transported
  simpa only [children,between,List.append_assoc] using
    E_suffix pre alt (between_nonempty W a j k len ha)
      (between_bound W a j k len ha bound) (j+k) m

theorem transported_length (W : Pat) (a j k m : ℕ)
    (len : a+W.length=j) (ha : a<j)
    (bound : ∀ r∈W, ∀ x∈r.1, x≤j) :
    (transported W a j k m len ha bound).length=(W.length+k)*2^m := by
  unfold transported
  rw [Layout.blocks_len (a:=a) _ (by rfl)]
  simp [suffixLayout,between,children_length]

end LogicUnity.CrossRepo.WideLimitPair

#print axioms LogicUnity.CrossRepo.WideLimitPair.first_E
#print axioms LogicUnity.CrossRepo.WideLimitPair.second_E
