import LogicUnity.CrossRepo.RawPairEncoding
import LogicUnity.CrossRepo.RawCompletionPrefix

/-! A completion schedule for arbitrary successful copies on stable prefixes.
A copied suitable row can require work only if its upper gap endpoint is
in the moved band. All such work reads the old prefix. -/
namespace LogicUnity.Lanes.AstraA7.Band

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawCompletionPrefix

abbrev R := Row×ℕ

private theorem ap_get {s u z : Row} {l k : ℕ} (cp : ap s u l=some z) (fit : k<s.length) :
    apEntry u l (s.getD k 0)=some (z.getD k 0) := by
  have fit' : k<z.length := (ap_length cp) ▸ fit
  rw [List.getD_eq_getElem _ _ fit,List.getD_eq_getElem _ _ fit']
  exact (ap_rel cp).get fit fit'

private theorem gaps {r t w : R} {i : ℕ} (hr : RowAt i r)
    (cp : remap t r=some w) :
    apEntry t.1 t.2 (gapLo r)=some (gapLo w) ∧
    apEntry t.1 t.2 (gapHi r)=some (gapHi w) := by
  unfold remap at cp
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp cp
  have fit := hr.step_fits
  exact ⟨ap_get hz (by omega : r.2-1<r.1.length),ap_get hz (by omega : r.2<r.1.length)⟩

/-- The copy and the old pattern have corresponding predecessor edges
for every point of the copied interval. -/
private theorem edge {Z B : Pat} {t : R} (v : Valid Z) (pos : 0<cutLo t)
    (len : B.length=cutHi t-cutLo t) (hi : cutHi t≤Z.length+1)
    (cp : ∀ k (hk : k<B.length),
      remap t (Z.getD (cutLo t-1+k) ([],0))=some B[k])
    {x : ℕ} (a : cutLo t≤x) (b : x<cutHi t) :
    apEntry t.1 t.2 (predecessor Z x)=
      some (predecessor (Z++B) (Z.length+1+x-cutLo t)) := by
  have k : x-cutLo t<B.length := by omega
  have m := cp _ k
  rw [show cutLo t-1+(x-cutLo t)=x-1 by omega] at m
  have ix : x-1<Z.length := by omega
  have dest : Z.length+1+x-cutLo t-1=Z.length+(x-cutLo t) := by omega
  unfold predecessor
  rw [dest,List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ k]
  unfold remap at m
  rw [List.getD_eq_getElem _ _ ix] at m ⊢
  obtain ⟨u,hu,e⟩ := Option.map_eq_some_iff.mp m
  rw [←e]
  exact ap_fromEnd hu (by decide) (v.rows _ ix).nontrivial

def moved (t : R) (x : ℕ) : Prop := t.1.headD 0 ≤ x ∧ x < cutLo t

instance (t : R) (x : ℕ) : Decidable (moved t x) := by unfold moved; infer_instance

private theorem schedule {Z B : Pat} {t : R} (v : Valid Z) (st : Stable Z)
    (tag : RowAt (Z.length+1) t) (pos : 0<cutLo t)
    (len : B.length=cutHi t-cutLo t)
    (cp : ∀ k (hk : k<B.length),
      remap t (Z.getD (cutLo t-1+k) ([],0))=some B[k])
    (k : ℕ) (hk : k<B.length) :
    let r := Z.getD (cutLo t-1+k) ([],0)
    let w := B[k]
    suitable r.1=true →
    inserted (Z++B) (gapLo w) (gapHi w) =
      if moved t (gapHi r) then inserted Z (gapLo w) (gapHi w) else [] := by
  intro r w su
  obtain ⟨ab,hi⟩ := cuts tag
  have ix : cutLo t-1+k<Z.length := by omega
  have hr : RowAt (cutLo t-1+k+1) r := by
    unfold r
    rw [List.getD_eq_getElem _ _ ix]
    exact v.rows _ ix
  have mem : r∈Z := by unfold r; rw [List.getD_eq_getElem _ _ ix]; exact List.getElem_mem _
  obtain ⟨lt,bd,_,_⟩ := gap_bounds hr su
  have bd' : gapHi r<cutHi t := by omega
  have ht : Triv Z r := by simpa using st [] r mem su
  have stop := (triv_iff_predecessor v lt (by omega : gapHi r≤Z.length)).mp ht
  have cl : apEntry t.1 t.2 (gapLo r)=some (gapLo w) := (gaps hr (cp k hk)).1
  have ch : apEntry t.1 t.2 (gapHi r)=some (gapHi w) := (gaps hr (cp k hk)).2
  have lt' := apEntry_strict tag.increasing tag.step_pos tag.step_fits lt cl ch
  by_cases low : gapHi r<cutLo t
  · have atCut : apEntry t.1 t.2 (cutLo t)=some (Z.length+1) := by
      unfold cutLo
      rw [entry_affine tag.increasing tag.step_fits le_rfl ab.le,tag.own,Nat.add_sub_cancel]
    have old := apEntry_strict tag.increasing tag.step_pos tag.step_fits low ch atCut
    rw [←inserted_prefix v (List.prefix_append Z B) (by omega : gapHi w≤Z.length)]
    by_cases m : moved t (gapHi r)
    · rw [if_pos m]
    rw [if_neg m]
    have small : gapHi r<t.1.headD 0 := by unfold moved at m; omega
    have fixed (x : ℕ) (le : x≤gapHi r) : apEntry t.1 t.2 x=some x := by
      unfold apEntry
      unfold cutHi at bd'
      rw [if_neg (not_lt.mpr (le.trans bd'.le)),if_pos (le.trans_lt small)]
    rw [←Option.some.inj ((fixed _ lt.le).symm.trans cl),
        ←Option.some.inj ((fixed _ le_rfl).symm.trans ch)]
    exact ht
  · rw [if_neg (show ¬moved t (gapHi r) from fun z=>low z.2)]
    apply triv_of_predecessor lt'
    have a := le_of_not_gt low
    have pe := edge v pos len hi cp a bd'
    rw [entry_affine tag.increasing tag.step_fits a bd'.le,tag.own] at ch
    rw [←Option.some.inj ch]
    rcases lt_or_eq_of_le stop with lt₀|eq
    · exact (apEntry_strict tag.increasing tag.step_pos tag.step_fits lt₀ pe cl).le
    · rw [eq,cl] at pe
      exact (Option.some.inj pe).symm.le

/-- All chains for a successful copy, computed from the old prefix alone. -/
theorem copy_schedule {Z Q : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable Z)
    (run : copied (Z++[t])=some Q) :
    ∃ B : Pat, Q=Z++B ∧ B.length=cutHi t-cutLo t ∧
      ∀ k (hk : k<B.length),
        let r := Z.getD (cutLo t-1+k) ([],0)
        let w := B[k]
        remap t r=some w ∧ (suitable r.1=true →
          inserted Q (gapLo w) (gapHi w) =
            if moved t (gapHi r) then inserted Z (gapLo w) (gapHi w) else []) := by
  have tag := rowAt_last v
  have big : 2<(Z++[t]).length := by
    have h := v.base_len
    by_contra bad
    rw [copied,if_pos (by omega)] at run
    contradiction
  have vz := v.dropLast big
  rw [List.dropLast_concat] at vz
  have hb := vz.base_len
  obtain ⟨s,l⟩ := t
  let t : R := (s,l)
  rw [copied_concat (by omega)] at run
  change (if s.length<l+2 ∨ cutLo t<1 then none else
    (optMap (remap t) (spanRows (Z++[t]) t)).map ((Z++[t]).dropLast++·))=some Q at run
  split at run
  · contradiction
  rename_i ok
  have pos : 0<cutLo t := by omega
  obtain ⟨ab,hi⟩ := cuts tag
  rw [List.dropLast_concat,span_snoc pos ab hi] at run
  obtain ⟨B,hB,rfl⟩ := Option.map_eq_some_iff.mp run
  have rel := optMap_rel _ hB
  have len : B.length=cutHi t-cutLo t := by
    change cutHi t≤Z.length+1 at hi
    rw [←rel.length_eq,spanRows,List.length_take,List.length_drop]; omega
  have cp (k : ℕ) (hk : k<B.length) :
      remap t (Z.getD (cutLo t-1+k) ([],0))=some B[k] := by
    have ks : k<(spanRows Z t).length := by rw [rel.length_eq]; exact hk
    obtain ⟨ki,se⟩ := span_get k ks
    rw [List.getD_eq_getElem _ _ ki,←se]
    exact rel.get ks hk
  exact ⟨B,rfl,len,fun k hk=>⟨cp k hk,schedule vz st tag pos len cp k hk⟩⟩

#print axioms copy_schedule

open RawPairEncoding

private theorem pred_le {Z : Pat} {r : R} {a b n : ℕ}
    (v : Valid Z) (pos : 0<a) (an : a<n) (fit : a≤Z.length)
    (cp : remap ([b,a,n,n+1],1) (Z.getD (a-1) ([],0))=some r) :
    predecessor Z a ≤ b := by
  by_contra bad
  have lt := predecessor_lt v pos fit
  unfold remap at cp
  obtain ⟨u,hu,_⟩ := Option.map_eq_some_iff.mp cp
  have len : 3≤(Z.getD (a-1) ([],0)).1.length := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (v.rows _ _).nontrivial
  have e := ap_fromEnd hu (by decide : 0<3) len
  change apEntry [b,a,n,n+1] 1 (predecessor Z a)=some _ at e
  rw [apEntry_pair_none an (by omega) lt] at e
  contradiction

private theorem lo_pos {i : ℕ} {r : R} (v : RowAt i r) (su : suitable r.1=true) :
    0<gapLo r := by
  obtain ⟨sz,two⟩ := suitable_size v su
  have h : r.2-1<r.1.length := by omega
  have z := List.pairwise_iff_getElem.mp v.increasing 0 _ (by omega) h (by omega)
  rw [gapLo,List.getD_eq_getElem _ _ h]
  omega

private theorem one_chain {Z : Pat} {a : ℕ} (v : Valid Z) (a3 : 3≤a)
    (bd : predecessor Z a≤2) :
    inserted Z 1 a=if predecessor Z a=2 then [2] else [] := by
  unfold inserted
  rw [chain_head Z (by omega : 1<a)]
  change (chainXs Z 1 (a-1) (predecessor Z a)).dropLast=_
  have e : a-1=a-3+1+1 := by omega
  have two : predecessor Z 2=1 := by
    obtain ⟨X,eq⟩ := v.starts
    rw [←eq]; rfl
  rw [e]
  split
  · rename_i eq
    rw [eq,chainXs,if_pos (by decide)]
    change (2::chainXs Z 1 (a-3+1) (predecessor Z 2)).dropLast=[2]
    rw [two,chainXs,if_neg (by decide)]
    rfl
  · rw [chainXs,if_neg (by omega)]
    rfl

/-- Every suitable row of every successful (2,a,n,n+1) suffix copy.
The only possible nonempty packet inserts exactly the name 2. -/
theorem two_schedule {Z Q : Pat} {a n : ℕ} (hn : Z.length+1=n) (a3 : 3≤a) (an : a<n)
    (v : Valid (Z++[([2,a,n,n+1],1)])) (st : Stable Z)
    (run : copied (Z++[([2,a,n,n+1],1)])=some Q) :
    ∃ B : Pat, Q=Z++B ∧ B.length=n-a ∧
      ∀ k (hk : k<B.length),
        let r := Z.getD (a-1+k) ([],0)
        let w := B[k]
        suitable r.1=true →
          inserted Q (gapLo w) (gapHi w) =
            if gapHi r=2 ∧ predecessor Z a=2 then [2] else [] := by
  obtain ⟨B,eq,len,cp⟩ := copy_schedule v st run
  change B.length=n-a at len
  have vz := v.dropLast (by rw [List.length_append,List.length_singleton]; omega)
  rw [List.dropLast_concat] at vz
  have cap := pred_le vz (by omega : 0<a) an (by omega) (cp 0 (by omega)).1
  refine ⟨B,eq,len,?_⟩
  intro k hk r w su
  have ix : a-1+k<Z.length := by omega
  have hr : RowAt (a-1+k+1) r := by
    unfold r
    rw [List.getD_eq_getElem _ _ ix]
    exact vz.rows _ ix
  have lp := lo_pos hr su
  have gl := (gap_bounds hr su).1
  have e : inserted Q (gapLo w) (gapHi w) =
      if 2≤gapHi r ∧ gapHi r<a then inserted Z (gapLo w) (gapHi w) else [] :=
    (cp k hk).2 su
  rw [e]
  split
  · rename_i m
    obtain ⟨lo,hi⟩ := gaps hr (cp k hk).1
    change apEntry [2,a,n,n+1] 1 (gapLo r)=some (gapLo w) at lo
    change apEntry [2,a,n,n+1] 1 (gapHi r)=some (gapHi w) at hi
    have gh : gapHi r=2 := by
      by_contra bad
      rw [apEntry_pair_none an (by omega) m.2] at hi
      contradiction
    have low : gapLo r=1 := by omega
    rw [gh,apEntry_pair_keep (by omega) an (by omega) (.inl le_rfl)] at hi
    rw [low,apEntry_pair_keep (by omega) an (by omega) (.inl (by omega))] at lo
    have hi' : a=gapHi w := by
      simpa [RawPairWords.att,show 2<a by omega] using Option.some.inj hi
    have lo' : 1=gapLo w := Option.some.inj lo
    rw [←hi',←lo',one_chain vz a3 cap,gh]
    simp
  · rw [if_neg (by omega)]

#print axioms two_schedule

/-- Stop when the predecessor leaves the open gap. -/
def nextIn (P : Pat) (l x : ℕ) : Option ℕ :=
  if l<predecessor P x then some (predecessor P x) else none

private theorem recur {P : Pat} (v : Valid P) {l h : ℕ} (lh : l<h) (hp : h≤P.length) :
    inserted P l h =
      if l<predecessor P h then predecessor P h::inserted P l (predecessor P h) else [] := by
  let p := predecessor P h
  have lt : p<h := predecessor_lt v (by omega) hp
  have fuel : chainXs P l (h-1) p=chainXs P l p p := by
    simpa using RawCompletionTransport.chain_transport (Q:=P) v id strictMono_id
      (fun _ _ _=>rfl) l p (by omega) (h-1) p (by omega) le_rfl
  unfold inserted
  rw [chain_head P lh]
  change (chainXs P l (h-1) p).dropLast=if l<p then p::((chainXs P l p p).drop 1).dropLast else []
  rw [fuel]
  by_cases live : l<p
  · rw [if_pos live,chain_head P live]
    have ne := chain_nonempty P l (p-1) (predecessor P p)
    rw [show p::chainXs P l (p-1) (predecessor P p)=[p]++chainXs P l (p-1) (predecessor P p)
      from rfl,List.dropLast_append_of_ne_nil ne]
    rfl
  · rw [if_neg live]
    exact congrArg List.dropLast (chainXs_stop P live p)

/-- Exact test for a single chain. No order or injectivity hypothesis on
f away from the two endpoints. Only the observed next links matter. -/
theorem mirror_iff {P Q : Pat} (v : Valid P) (u : Valid Q) (f : ℕ→ℕ)
    {l h : ℕ} (lh : l<h) (hp : h≤P.length) (up : f l<f h) (hq : f h≤Q.length) :
    (inserted P l h).map f=inserted Q (f l) (f h) ↔
      ∀ x∈h::inserted P l h, (nextIn P l x).map f=nextIn Q (f l) (f x) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have less := predecessor_lt v (by omega : 0<h) hp
    have less' := predecessor_lt u (by omega : 0<f h) hq
    rw [recur v lh hp,recur u up hq,List.forall_mem_cons]
    unfold nextIn
    by_cases a : l<predecessor P h <;> by_cases b : f l<predecessor Q (f h)
    · rw [if_pos a,if_pos b,if_pos a,if_pos b,List.map_cons,List.cons.injEq,
        Option.map_some,Option.some.injEq]
      apply and_congr_right
      intro eq
      rw [←eq]
      exact ih _ less a (by omega) (by omega) (by omega)
    · simp [a,b]
    · simp [a,b]
    · simp [a,b]

#print axioms mirror_iff

/-! Even with both inputs stable, an internal pair step can see the
context through the insertion chain. -/
def context : Pat := base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3)]
def tailRows : Pat :=
  [([0,1,5,6],1),([2,4,6,7],1),([0,1,5,7,8],2),([5,6,8,9],1)]
def src := context++tailRows
def dst := context++[([0,1,2,5,6],2)]++
  tailRows.map (mapRow (RawPairWords.att 4 5 1))

private theorem valid_both : Valid src ∧ Valid dst := by
  have dstEq : dst = context++[([0,1,2,5,6],2),([0,1,6,7],1),([2,5,7,8],1),
    ([0,1,6,8,9],2),([6,7,9,10],1)] := rfl
  rw [dstEq]
  constructor
  all_goals
    refine ⟨?_,?_⟩
    · simp only [src,context,List.append_assoc]
      exact List.prefix_append ..
    · intro i hi
      simp [src,tailRows,context,base] at hi
      interval_cases i <;> constructor <;>
        norm_num [src,tailRows,context,base,Increasing,List.pairwise_cons,StepAllowed,fromEnd]

private theorem stable_both : Stable src ∧ Stable dst := by
  have dstEq : dst = context++[([0,1,2,5,6],2),([0,1,6,7],1),([2,5,7,8],1),
    ([0,1,6,8,9],2),([6,7,9,10],1)] := rfl
  rw [dstEq]
  constructor
  all_goals
    intro D r hr su
    simp [src,context,tailRows,base] at hr
  · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | contradiction | exact triv_of_predecessor (by decide) le_rfl
  · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | contradiction | exact triv_of_predecessor (by decide) le_rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem attachment_obstruction :
    Valid src ∧ Valid dst ∧ Stable src ∧ Stable dst ∧
    case src=.M ∧ case dst=.M ∧
    (copied src).map List.length=some 9 ∧ (copied dst).map List.length=some 10 ∧
    (M src).map List.length=some 12 ∧ (M dst).map List.length=some 12 := by
  exact ⟨valid_both.1,valid_both.2,stable_both.1,stable_both.2,by decide⟩

#print axioms attachment_obstruction
end LogicUnity.Lanes.AstraA7.Band
