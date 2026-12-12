import LogicUnity.Lanes.AstraA7.Band

/-! Sweeping a copied block using the old prefix. Each image expands
to a packet of faces. Pointers in the remaining packets to this image
keep the first address, even when the number of faces changes. -/
namespace LogicUnity.Lanes.AstraA7.Packets
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawCompletionLocality RawCompletionPrefix Band

def faces (w : R) (i : ℕ) (T : Row) : Pat :=
  if T=[] then [w] else compBlock w i (T.insertionSort (·≤·))

def attach (f : ℕ → R → Row) : ℕ → Pat → Pat
  | _, [] => []
  | i, w::B =>
    let T := if suitable w.1 then f i w else []
    faces w (i+1) T ++ (attach f (i+1) B).map (laterRow (i+1) T.length)

def plan (Z : Pat) (t : R) (i : ℕ) (w : R) : Row :=
  let r := Z.getD (cutLo t-1+(i-Z.length)) ([],0)
  if moved t (gapHi r) then inserted Z (gapLo w) (gapHi w) else []

private def sweep (Q : Pat) (ks : List ℕ) (P : Pat) :=
  (ks.reverse.filter (fun k => suitable (Q.getD k ([],0)).1)).foldl
    (fun acc k => fullcomp acc (k+1)) P

private theorem here (H D : Pat) (w : R) : (H++w::D).getD H.length ([],0)=w := by
  simp [List.getD_eq_getElem?_getD]

private theorem act (H D : Pat) (w : R) (T : Row)
    (e : inserted (H++w::D) (gapLo w) (gapHi w)=T) :
    fullcomp (H++w::D) (H.length+1)=
      H++faces w (H.length+1) T++D.map (laterRow (H.length+1) T.length) := by
  have atW : (H++w::D)[H.length]?=some w := by simp
  unfold fullcomp
  rw [Nat.add_sub_cancel,atW]
  change comp _ _ (inserted _ (gapLo w) (gapHi w))=_
  rw [e]
  by_cases z : T=[]
  · simp [z,comp,faces,later_zero]
  rw [splice_relation _ atW z,faces,if_neg z,splice]
  simp


private theorem render (f : ℕ→R→Row) (H B : Pat)
    (v : Valid (H++B)) (vh : Valid H)
    (work : ∀ k w, B[k]?=some w → suitable w.1=true →
      inserted (H++B) (gapLo w) (gapHi w)=f (H.length+k) w) :
    sweep (H++B) (List.range' H.length B.length) (H++B) =
      H++attach f H.length B := by
  induction B generalizing H with
  | nil => simp [sweep,attach]
  | cons w B ih =>
    have eq : H++w::B=H++[w]++B := by simp
    have len : (H++[w]).length=H.length+1 := by simp
    have vw : Valid (H++[w]) :=
      (eq ▸ v : Valid (H++[w]++B)).prefix (vh.starts.trans (List.prefix_append ..))
        (List.prefix_append ..)
    have rest := ih (H++[w]) (eq ▸ v) vw (by
      intro k u hk su
      rw [←eq,len,show H.length+1+k=H.length+(k+1) by omega]
      exact work (k+1) u hk su)
    rw [←eq,len] at rest
    unfold sweep at rest ⊢
    rw [List.length_cons,List.range'_succ,List.reverse_cons,List.filter_append,
      List.foldl_append,rest,List.filter_cons,here,attach]
    by_cases su : suitable w.1=true
    · let D := attach f (H.length+1) B
      have fit : gapHi w≤H.length := Nat.le_of_lt_succ (gap_bounds (rowAt_last vw) su).2.1
      have e := work 0 w rfl su
      rw [←inserted_prefix vh (List.prefix_append ..) fit,Nat.add_zero] at e
      have e' : inserted (H++w::D) (gapLo w) (gapHi w)=f H.length w :=
        (inserted_prefix vh (List.prefix_append ..) fit).symm.trans e
      simp only [su,if_true,List.filter_nil,List.foldl_cons,
        List.foldl_nil,List.append_assoc,List.singleton_append]
      rw [act H D w _ e',List.append_assoc]
    · simp [su,faces,later_zero]

private theorem prior (Z B D : Pat) (st : Stable Z) :
    sweep (Z++B) (List.range Z.length) (Z++D)=Z++D := by
  unfold sweep
  generalize eq : (List.range Z.length).reverse.filter _ = ks
  have good : ∀ k∈ks, k<Z.length ∧ suitable ((Z++B).getD k ([],0)).1=true := by
    rw [←eq]
    simp only [List.mem_filter,List.mem_reverse,List.mem_range,imp_self,implies_true]
  clear eq
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨lt,su⟩ := good k (by simp)
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left lt,List.getElem?_eq_getElem lt] at su
    have h : (Z++D)[k]?=some Z[k] := by rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
    rw [List.foldl_cons,fullcomp_triv h (st D _ (List.getElem_mem _) su)]
    exact ih (fun j hj=>good j (by simp [hj]))

/-- A whole-block attaching rule for M. All chains are recomputed in Z.
The original positions in B are used throughout the recursion. -/
theorem M_attach {Z B : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable Z)
    (cp : copied (Z++[t])=some (Z++B)) :
    M (Z++[t])=some (Z++attach (plan Z t) Z.length B) := by
  obtain ⟨B',eq,_,h⟩ := copy_schedule v st cp
  have eb := List.append_cancel_left eq
  subst B'
  have big : 2<(Z++[t]).length := by
    have := v.base_len
    by_contra bad
    rw [copied,if_pos (by omega)] at cp
    contradiction
  have vz := v.dropLast big
  rw [List.dropLast_concat] at vz
  have run := render (plan Z t) Z B (copied_valid v cp) vz (by
    intro k w wk su
    obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp wk
    obtain ⟨rem,calcT⟩ := h k hk
    unfold remap at rem
    obtain ⟨u,hu,eu⟩ := Option.map_eq_some_iff.mp rem
    rw [←eu] at su
    have old := ap_length hu
    simp only [suitable,←old] at su
    simp only [plan,Nat.add_sub_cancel_left]
    exact calcT su)
  rw [M,cp,Option.map_some]
  congr 1
  change sweep (Z++B) (List.range (Z++B).length) (Z++B)=_
  rw [List.length_append,List.range_add,←List.range'_eq_map_range]
  unfold sweep at run ⊢
  rw [List.reverse_append,List.filter_append,List.foldl_append,run]
  exact prior _ _ _ st
#print axioms M_attach

def inert (A : Pat) : Prop := ∀ r∈A, suitable r.1=false

private theorem skip (f : ℕ→R→Row) (i : ℕ) {A : Pat} (h : inert A) (D : Pat) :
    attach f i (A++D) = A ++ attach f (i+A.length) D := by
  induction A generalizing i with
  | nil => simp
  | cons a A ih =>
    simp only [List.cons_append,attach,h a (by simp),Bool.false_eq_true,if_false,
      faces,if_true,List.length_nil,later_zero,List.map_id,List.nil_append,
      ih (i+1) (fun r hr=>h r (by simp [hr])),List.length_cons,show i+1+A.length=i+(A.length+1) by omega]

theorem single {Z A D : Pat} {t w : R} (v : Valid (Z++[t])) (st : Stable Z)
    (cp : copied (Z++[t])=some (Z++(A++w::D)))
    (left : inert A) (right : inert D) (su : suitable w.1=true) :
    let i := Z.length+A.length
    let T := plan Z t i w
    M (Z++[t])=some (Z++A++faces w (i+1) T++D.map (laterRow (i+1) T.length)) := by
  intro i T
  have e : attach (plan Z t) (i+1) D=D := by
    simpa [attach] using skip (plan Z t) (i+1) right []
  rw [M_attach v st cp, skip _ _ left,attach,if_pos su,e]
  simp only [i,T,List.append_assoc]
#print axioms single
end LogicUnity.Lanes.AstraA7.Packets
