import LogicUnity.CrossRepo.DotCrossRootZeroOneReset
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal

/-- The embedding of live row names can leave arbitrary holes.
The forced last entry is repaired to the physical successor of
the live own address, NOT mapped by the embedding. -/
def padEntries (f : ℕ → ℕ) (i : ℕ) (s : Row) : Row :=
  s.dropLast.map f ++ [f i+1]
def padRow (f : ℕ → ℕ) (i : ℕ) (r : Row×ℕ) : Row×ℕ :=
  (padEntries f i r.1,r.2)

/-- Live embedding after replacing a copy tag at i by the
interval [a,b): old prefix then translated interval, with holes
duplicated, including the next physical address. -/
def copyEmbedding (f : ℕ → ℕ) (a i x : ℕ) : ℕ :=
  if x < i then f x else f i + f (a+(x-i))-f a

theorem pad_len {s : Row} (ne : 0 < s.length) (f : ℕ → ℕ) (i : ℕ) :
    (padEntries f i s).length=s.length := by
  simp [padEntries,List.length_dropLast];omega

theorem pad_getD {s : Row} {k : ℕ} (fit : k+1 < s.length) (f : ℕ → ℕ) (i : ℕ) :
    (padEntries f i s).getD k 0=f (s.getD k 0) := by
  have hk : k < s.dropLast.length := by simp [List.length_dropLast];omega
  have hd : k < (padEntries f i s).length := by rw [pad_len (by omega)];omega
  rw [List.getD_eq_getElem _ _ hd,List.getD_eq_getElem _ _ (by omega : k < s.length)]
  unfold padEntries
  rw [List.getElem_append_left (by simpa using hk),List.getElem_map,List.getElem_dropLast]

theorem pad_fromEnd {s : Row} {k : ℕ} (lo : 2 ≤ k) (fit : k ≤ s.length) (f : ℕ → ℕ) (i : ℕ) :
    fromEnd (padEntries f i s) k=f (fromEnd s k) := by
  unfold fromEnd
  rw [pad_len (by omega)]
  exact pad_getD (by omega) f i

theorem pad_head {s : Row} (lo : 2 ≤ s.length) (f : ℕ → ℕ) (i : ℕ) :
    (padEntries f i s).headD 0=f (s.headD 0) := by
  simp only [head_getD]
  exact pad_getD (by omega) f i

theorem idx_map_inj (f : ℕ → ℕ) (inj : Function.Injective f) (s : Row) (x : ℕ) :
    (s.map f).idxOf (f x)=s.idxOf x := by
  induction s with
  | nil=>rfl
  | cons y s ih=>
    by_cases e : x=y
    · subst y;simp [List.idxOf_cons]
    · have n : y≠x := Ne.symm e
      have m : f y≠f x := fun h=>n (inj h)
      simp [List.idxOf_cons,n,m,ih]

theorem idx_append_mem (L R : Row) {x : ℕ} (m : x ∈ L) :
    (L++R).idxOf x=L.idxOf x := by
  induction L with
  | nil=>contradiction
  | cons y L ih=>
    by_cases e : x=y
    · subst y;simp [List.idxOf_cons]
    · have m' : x ∈ L := (List.mem_cons.mp m).resolve_left e
      simp [List.idxOf_cons,Ne.symm e,ih m']

theorem row_split {s : Row} (ne : s≠[]) : s.dropLast++[s.getLastD 0]=s := by
  cases s using List.reverseRecOn with
  | nil=>contradiction
  | append_singleton s x=>simp

theorem lastD_getD (s : Row) :
    s.getLastD 0=s.getD (s.length-1) 0 := by
  induction s using List.reverseRecOn with
  | nil=>rfl
  | append_singleton s x ih=>
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem mem_dropLast_of_le {r : Row×ℕ} {i x : ℕ} (v : RowAt i r) (le : x ≤ i)
    (m : x ∈ r.1) : x ∈ r.1.dropLast := by
  have ne : r.1≠[] := by intro e;have:=v.nontrivial;simp [e] at this
  have last : r.1.getLastD 0=i+1 := by
    have q := v.next
    change r.1.getD (r.1.length-1) 0=i+1 at q
    rw [←lastD_getD] at q
    exact q
  rw [←row_split ne] at m
  rcases List.mem_append.mp m with m|m
  · exact m
  · rw [List.mem_singleton,last] at m;omega

theorem pad_mem {f : ℕ → ℕ} (inc : StrictMono f) {i x : ℕ} {r : Row×ℕ}
    (v : RowAt i r) (le : x ≤ i) :
    f x ∈ padEntries f i r.1 ↔ x ∈ r.1 := by
  constructor
  · intro m
    unfold padEntries at m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨y,hy,e⟩ := List.mem_map.mp m
      obtain rfl := inc.injective e
      exact List.mem_of_mem_dropLast hy
    · rw [List.mem_singleton] at m
      have z := inc.monotone le
      omega
  · intro m
    exact List.mem_append_left _ (List.mem_map.mpr ⟨x,mem_dropLast_of_le v le m,rfl⟩)

theorem pad_idx {f : ℕ → ℕ} (inc : StrictMono f) {i x : ℕ} {r : Row×ℕ}
    (v : RowAt i r) (le : x ≤ i) (m : x ∈ r.1) :
    (padEntries f i r.1).idxOf (f x)=r.1.idxOf x := by
  have md := mem_dropLast_of_le v le m
  have ne : r.1≠[] := by intro e;have:=v.nontrivial;simp [e] at this
  unfold padEntries
  rw [idx_append_mem _ _ (List.mem_map.mpr ⟨x,md,rfl⟩),idx_map_inj f inc.injective]
  conv_rhs => rw [←row_split ne]
  exact (idx_append_mem _ _ md).symm

theorem middle_dst {i : ℕ} {r : Row×ℕ} (v : RowAt i r) {x : ℕ}
    (m : x ∈ r.1) (lo : x < cutLo r) :
    r.1.idxOf x+r.2+1 < r.1.length ∧ r.1.getD (r.1.idxOf x+r.2) 0 < i := by
  let j := r.1.length-(r.2+2)
  let k := r.1.length-2
  have jt : j < r.1.length := by dsimp [j];have:=v.step_fits;omega
  have kt : k < r.1.length := by dsimp [k];have:=v.nontrivial;omega
  have eA : cutLo r=r.1[j]'jt := by unfold cutLo fromEnd;rw [List.getD_eq_getElem _ _ jt]
  have eK : i=r.1[k]'kt := by
    have z := v.own
    unfold fromEnd at z
    rw [List.getD_eq_getElem _ _ kt] at z
    exact z.symm
  have it : r.1.idxOf x < r.1.length := List.idxOf_lt_length_iff.mpr m
  have eu : r.1[r.1.idxOf x]'it=x := List.getElem_idxOf it
  have before : r.1.idxOf x < j := by
    by_contra! bad
    have ord := List.pairwise_iff_getElem.mp v.increasing
    rcases eq_or_lt_of_le bad with e|b
    · have e' : r.1[j]'jt=x := by simpa only [e] using eu
      omega
    · have q := ord j (r.1.idxOf x) jt it b
      rw [eu,←eA] at q
      omega
  have dst : r.1.idxOf x+r.2 < k := by dsimp [j,k] at *;have:=v.step_fits;omega
  refine ⟨by dsimp [k] at dst;omega,?_⟩
  rw [List.getD_eq_getElem _ _ (dst.trans kt),eK]
  exact List.pairwise_iff_getElem.mp v.increasing _ _ _ _ dst

/-- Actual row-level ap transport for an arbitrary NONAFFINE
live embedding. The target tag has repaired next address. The
upper affine branch duplicates the exact holes of the copied span. -/
theorem pad_apEntry {f : ℕ → ℕ} (inc : StrictMono f) {i : ℕ} {t : Row×ℕ} (v : RowAt i t)
    (x : ℕ) (fit : x ≤ i) :
    apEntry (padRow f i t).1 t.2 (f x)=
      (apEntry t.1 t.2 x).map (copyEmbedding f (cutLo t) i) := by
  have sz := v.step_fits
  have st := v.step_pos
  have nt := v.nontrivial
  have own := v.own
  have hlt : t.1.headD 0 < i := by
    have z := fromEnd_strict v.increasing (by decide : 0 < 2) (by decide : 2 < 3) nt
    rw [own] at z
    have b := head_le_cut v.increasing (show 1+2 ≤ t.1.length by omega)
    exact lt_of_le_of_lt b z
  change apEntry (padEntries f i t.1) t.2 (f x)=_
  unfold apEntry
  rw [pad_fromEnd (by omega : 2 ≤ t.2+1) (by omega),
      pad_head (by omega),pad_fromEnd (by omega : 2 ≤ t.2+2) sz,pad_fromEnd (by omega : 2 ≤ 2) (by omega)]
  rw [own]
  change (if f (cutHi t) < f x then none else if f x < f (t.1.headD 0) then some (f x) else
      if f x < f (cutLo t) then
        (if f x ∈ padEntries f i t.1 then some ((padEntries f i t.1).getD ((padEntries f i t.1).idxOf (f x)+t.2) 0) else none)
      else some (f i+f x-f (cutLo t)))=
      (if cutHi t < x then none else if x < t.1.headD 0 then some x else
        if x < cutLo t then (if x ∈ t.1 then some (t.1.getD (t.1.idxOf x+t.2) 0) else none) else some (i+x-cutLo t)).map (copyEmbedding f (cutLo t) i)
  simp only [inc.lt_iff_lt,pad_mem inc v fit]
  split_ifs with hi hd low mem <;> try rfl
  · simp [copyEmbedding,show x < i by omega]
  · obtain ⟨k,d⟩ := middle_dst v mem low
    rw [pad_idx inc v fit mem,pad_getD k]
    simp only [Option.map_some,copyEmbedding,if_pos d]
  · have cl : cutLo t ≤ x := by omega
    have ar : cutLo t+(i+x-cutLo t-i)=x := by omega
    simp [copyEmbedding,show ¬i+x-cutLo t < i by omega,ar]

#print axioms pad_apEntry
end LogicUnity.CrossRepo.DotCrossRootMJunk
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal

theorem dropLast_le_own {i x : ℕ} {s : Row×ℕ} (v : RowAt i s) (m : x ∈ s.1.dropLast) : x ≤ i := by
  obtain ⟨j,jf,e⟩ := List.getElem_of_mem m
  have fit : j < s.1.length := by simp [List.length_dropLast] at jf;omega
  have jle : j ≤ s.1.length-2 := by simp [List.length_dropLast] at jf;omega
  rw [List.getElem_dropLast] at e
  have kf : s.1.length-2 < s.1.length := by have:=v.nontrivial;omega
  have own := v.own
  unfold fromEnd at own
  rw [List.getD_eq_getElem _ _ kf] at own
  rcases eq_or_lt_of_le jle with eq|lt
  · have q : s.1[s.1.length-2]'kf=x := by simpa only [←eq] using e
    omega
  · have q := List.pairwise_iff_getElem.mp v.increasing j (s.1.length-2) fit kf lt
    rw [e,own] at q
    omega

theorem padRow_valid {f : ℕ → ℕ} (inc : StrictMono f) {i : ℕ} {s : Row×ℕ} (v : RowAt i s) :
    RowAt (f i) (padRow f i s) := by
  have nt := v.nontrivial
  have len := pad_len (show 0 < s.1.length by omega) f i
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold padRow padEntries Increasing
    apply List.pairwise_append.mpr
    refine ⟨List.Pairwise.map _ (fun x y h=>inc h) (v.increasing.sublist (List.dropLast_sublist _)),by simp,?_⟩
    intro x mx y my
    obtain rfl := List.mem_singleton.mp my
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
    have z := inc.monotone (dropLast_le_own v mz)
    omega
  · simpa only [padRow,len] using nt
  · change fromEnd (padEntries f i s.1) 2=f i
    rw [pad_fromEnd (by decide) (by omega),v.own]
  · change fromEnd (padEntries f i s.1) 1=f i+1
    simp [fromEnd,padEntries,List.getD_eq_getElem?_getD,List.getElem?_append_right]
  · simpa only [padRow,StepAllowed,len] using v.step

theorem ap_affine_at {i : ℕ} {t : Row×ℕ} (v : RowAt i t) {x : ℕ}
    (lo : cutLo t ≤ x) (hi : x ≤ cutHi t) :
    apEntry t.1 t.2 x=some (i+x-cutLo t) := by
  have hh := head_le_cut v.increasing v.step_fits
  change (if cutHi t<x then none else if x<t.1.headD 0 then some x else if x<cutLo t then _ else some (fromEnd t.1 2+x-cutLo t))=_
  rw [if_neg (not_lt.mpr hi),if_neg (by change t.1.headD 0≤cutLo t at hh;omega),if_neg (not_lt.mpr lo),v.own]

theorem optMap_transport_mem {α β α' β' : Type} (f : α → α') (g : β → β')
    (p : α → Option β) (q : α' → Option β') (L : List α)
    (h : ∀ x ∈ L,q (f x)=(p x).map g) :
    optMap q (L.map f)=(optMap p L).map (List.map g) := by
  induction L with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.map_cons,optMap,h x (by simp),ih (fun y m=>h y (by simp [m]))]
    cases p x <;> cases optMap p xs <;> rfl

theorem optMap_append_some {α β : Type} (f : α → Option β) (L : List α) (x : α) (y : β)
    (h : f x=some y) :
    optMap f (L++[x])=(optMap f L).map (fun s=>s++[y]) := by
  induction L with
  | nil=>simp [optMap,h]
  | cons z zs ih=>
    simp only [List.cons_append,optMap,ih]
    cases f z <;> cases optMap f zs <;> rfl

theorem pad_cutLo {f : ℕ → ℕ} {i : ℕ} {t : Row×ℕ} (v : RowAt i t) :
    cutLo (padRow f i t)=f (cutLo t) :=
  pad_fromEnd (by have:=v.step_pos;omega) v.step_fits f i
theorem pad_cutHi {f : ℕ → ℕ} {i : ℕ} {t : Row×ℕ} (v : RowAt i t) :
    cutHi (padRow f i t)=f (cutHi t) := by
  change fromEnd (padEntries f i t.1) (t.2+1)=_
  exact pad_fromEnd (by have:=v.step_pos;omega) (by have:=v.step_fits;omega) f i

theorem copyEmbedding_affine {f : ℕ → ℕ} {a i j : ℕ} (lo : a ≤ j) :
    copyEmbedding f a i (i+j-a)=f i+f j-f a := by
  unfold copyEmbedding
  rw [if_neg (by omega),show a+(i+j-a-i)=j by omega]

/-- Exact remap of a real copied row, including its corrected
physical next address. A hole in the source interval is reproduced
in the target interval, not silently collapsed by ap. -/
theorem pad_remap {f : ℕ → ℕ} (inc : StrictMono f) {i j : ℕ} {t s : Row×ℕ}
    (vt : RowAt i t) (vs : RowAt j s) (pos : 0 < cutLo t)
    (lo : cutLo t ≤ j) (hi : j < cutHi t) (bound : j+1 ≤ i) :
    remap (padRow f i t) (padRow f j s)=
      (remap t s).map (padRow (copyEmbedding f (cutLo t) i) (i+j-cutLo t)) := by
  let a := cutLo t
  let b := cutHi t
  let g := copyEmbedding f a i
  let k := i+j-a
  have validT := padRow_valid inc vt
  have fa : cutLo (padRow f i t)=f a := pad_cutLo vt
  have fb : cutHi (padRow f i t)=f b := pad_cutHi vt
  have fpos : 0 < f a := by have z := inc (show 0 < a from pos);omega
  have jnext : j+1 ≤ b := by omega
  have nx := vs.next
  unfold fromEnd at nx
  rw [←lastD_getD] at nx
  have ne : s.1≠[] := by intro e;have:=vs.nontrivial;simp [e] at this
  have e : s.1.dropLast++[j+1]=s.1 := by rw [←nx];exact row_split ne
  have z := ap_affine_at vt (show a ≤ j+1 by omega) jnext
  have zz : apEntry (padRow f i t).1 t.2 (f j+1)=some (f i+f j+1-f a) := by
    rw [←fa]
    change apEntry (padRow f i t).1 (padRow f i t).2 (f j+1)=_
    apply ap_affine_at validT
    · rw [fa];have q : f a≤f j := inc.monotone lo;omega
    · rw [fb];have q : f j<f b := inc hi;omega
  have ar : f i+f j+1-f a=g k+1 := by
    dsimp [g,k];rw [copyEmbedding_affine lo]
    change f i+f j+1-f (cutLo t)=f i+f j-f (cutLo t)+1
    have q : f (cutLo t)≤f j := inc.monotone lo;omega
  have tr := optMap_transport_mem f g (apEntry t.1 t.2) (apEntry (padRow f i t).1 t.2) s.1.dropLast
    (fun x m=>pad_apEntry inc vt x ((dropLast_le_own vs m).trans (by omega)))
  have sg : t.2+2 ≤ t.1.length := vt.step_fits
  have sx : (padRow f i t).1.length=t.1.length := pad_len (by have:=vt.nontrivial;omega) f i
  unfold remap ap
  rw [if_neg (by rw [sx];change ¬(t.1.length < t.2+2 ∨ cutLo (padRow f i t)=0);rw [fa];omega),
      if_neg (by change ¬(t.1.length < t.2+2 ∨ cutLo t=0);omega)]
  change (optMap (apEntry (padRow f i t).1 t.2) (s.1.dropLast.map f++[f j+1])).map (fun q=>(q,s.2))=_
  rw [optMap_append_some _ _ _ _ zz,tr]
  conv_rhs => rw [←e,optMap_append_some _ _ _ _ z]
  cases q : optMap (apEntry t.1 t.2) s.1.dropLast with
  | none=>rfl
  | some L=>
    have zz' : i+j+1-cutLo t=k+1 := by dsimp [k,a];omega
    simp only [Option.map_some,padRow,padEntries,List.dropLast_concat,zz',ar]
    rfl

/-- Inert row: it is never itself a copy tag, and a high-headed
tag leaves its zero untouched. This proves that an actual M copy
of a deleted row is again a deletion row, including its new index. -/
def junkRow (i : ℕ) : Row×ℕ := ([0,i,i+1],1)

theorem remap_junk {i j : ℕ} {t : Row×ℕ} (v : RowAt i t) (head : 0 < t.1.headD 0)
    (lo : cutLo t ≤ j) (hi : j < cutHi t) :
    remap t (junkRow j)=some (junkRow (i+j-cutLo t)) := by
  have a : 0 < cutLo t := lt_of_lt_of_le head (head_le_cut v.increasing v.step_fits)
  have b : apEntry t.1 t.2 0=some 0 := by
    unfold apEntry
    rw [if_neg (by omega),if_pos head]
  have c := ap_affine_at v lo (by omega : j ≤ cutHi t)
  have d := ap_affine_at v (by omega : cutLo t ≤ j+1) (by omega : j+1 ≤ cutHi t)
  unfold remap ap junkRow
  rw [if_neg (by change ¬(t.1.length < t.2+2 ∨ cutLo t=0);have:=v.step_fits;omega)]
  simp [optMap,b,c,d] <;> omega

#print axioms padRow_valid
#print axioms pad_remap
#print axioms remap_junk
end LogicUnity.CrossRepo.DotCrossRootMJunk
