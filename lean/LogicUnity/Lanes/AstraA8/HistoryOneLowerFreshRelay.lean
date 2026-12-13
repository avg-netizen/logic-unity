import LogicUnity.Lanes.AstraA8.HistoryUnboundedPassiveOldRead

/-! With one earlier receipt, the only moving old
exit from a width-six step-three caller has that
earlier head and the original head as source.
The six-wide case has its two receiver cuts in the
new tile, independently of how its row was reminted. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {P K V : Pat} {q t : R} {g : ℕ→ℕ} {a m : ℕ}

def OneLowerSave (Γ : List ℕ) (a b : ℕ) : Prop :=
  a∈Γ ∧ a<b ∧ ∀ x∈Γ,x<b → x=a

private theorem step_three_head_lt {i : ℕ} (row : RowAt i q)
    (w : q.1.length=6) (s : q.2=3) : hd q<cutLo q := by
  have eq : arity q=1 := by unfold arity;omega
  have e := (named row (j:=0) (by omega : 0<arity q)).2.1
  rwa [←head_getD] at e

/-- The source movements are already all paid, even
if a genuine earlier moving exit exists. -/
theorem step_three_old_images_paid (world : Unbounded.Real Γ P)
    (row : RowAt (P.length+1) q) (width : q.1.length=6) (step : q.2=3)
    (head : hd q∈Γ) (cut : cutLo q∈Γ) (recv : History.receiving q∈Γ)
    {x : ℕ} (sup : available P q x) (old : x<cutLo q) :
    act q x≤2 ∨ act q x∈Γ := by
  obtain ⟨cap,eq⟩ := step_three_old_read row width step old sup.1
  rw [eq]
  rcases cap.eq_or_lt with same|earlier
  · exact .inr (by rwa [replaceHead,if_pos same])
  rw [replaceHead,if_neg earlier.ne]
  exact saved_of_supported_strict_left world head cut (step_three_head_lt row width step) sup earlier

/-- The extra saved head slot gives the whole high
old alphabet. Every other high supported name before
the old cut is excluded by the Real certificate and
the one-input copy shape. -/
theorem one_lower_saved_old_alphabet (world : Unbounded.Real Γ P)
    (row : RowAt (P.length+1) q) (width : q.1.length=6) (step : q.2=3)
    (head : hd q∈Γ) (cut : cutLo q∈Γ) (one : OneLowerSave Γ a (hd q))
    {x : ℕ} (sup : available P q x) (old : x<cutLo q) :
    x≤2 ∨ x=a ∨ x=hd q := by
  have cap := (step_three_old_read row width step old sup.1).1
  rcases cap.eq_or_lt with eq|earlier
  · exact .inr (.inr eq)
  rcases saved_of_supported_strict_left world head cut
    (step_three_head_lt row width step) sup earlier with small|paid
  · exact .inl small
  exact .inr (.inl (one.2.2 _ paid earlier))

/-- In every sparse tested genuine moving exit, the
source/head pair and arity are forced, not just the
pair from a literal original donor. -/
theorem one_lower_sparse_exit_shape
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3)
    (head : hd q∈Γ) (cut : cutLo q∈Γ) (one : OneLowerSave Γ a (hd q))
    (sup : OnRows (available P q) (V++[t]))
    (move : SparseMove Γ (P.length+1) ((V++[t]).map (mapRow (act q))) g)
    (actual : RowAt m (mapRow (g∘act q) t))
    (high : 3≤hd (mapRow (g∘act q) t))
    (moving : hd (mapRow (g∘act q) t)<src (mapRow (g∘act q) t))
    (old : src t<cutLo q) :
    hd t=a ∧ src t=hd q ∧ hd (mapRow (g∘act q) t)=g a ∧
      src (mapRow (g∘act q) t)=g (History.receiving q) ∧
      arity (mapRow (g∘act q) t)≤1 := by
  have h0 := (world.bound head).1
  have pin : g (P.length+1)-1+1=g (P.length+1) := by have := move.nonshrinking;omega
  have ren : Ren (cutLo q-1) P.length (available P q) (act q) := by
    have f := act_ren row h0
    exact ⟨f.baseLen,f.le,fun x e=>⟨f.small x e,.inl e⟩,f.fix,
      fun x e=>⟨f.high x e,.inr (.inr (by omega))⟩,f.shift,
      fun a b e=>f.lt a.1 b.1 e⟩
  have F := move.ren_comp pin ren
  have on : ∀ x∈t.1, Keep Γ P.length (V++[t]) (available P q) (act q) x :=
    mapped_keep (Γ:=Γ) (n:=P.length) (f:=act q) sup _ (by simp)
  have len := actual.nontrivial
  have fits := actual.step_fits
  simp only [mapRow,List.length_map] at len fits
  have tm : hd t∈t.1 := by
    unfold hd
    rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have sm : src t∈t.1 := by
    unfold src cutLo fromEnd
    split <;> rw [List.getD_eq_getElem _ _ (by omega)] <;> exact List.getElem_mem _
  have th := on _ tm
  have ts := on _ sm
  have highNative : 3≤hd t := by
    by_contra! low
    rw [F.head,F.fix _ (by omega)] at high
    omega
  have mov : hd t<src t := by
    rw [F.head,F.src _ th] at moving
    exact (F.cmp th ts).mp moving
  have alphH := one_lower_saved_old_alphabet world row width step head cut one th.1 (mov.trans old)
  have alphS := one_lower_saved_old_alphabet world row width step head cut one ts.1 old
  have hh : hd t=a := by
    rcases alphH with small|ok|eq
    · omega
    · exact ok
    have al := one.2.1
    rcases alphS with sm|eqS|eqS <;> omega
  have ss : src t=hd q := by
    rcases alphS with small|eq|ok
    · omega
    · omega
    exact ok
  have hhImg : hd (mapRow (g∘act q) t)=g a := by
    rw [F.head,hh]
    change g (act q a)=g a
    rw [Loose.fix row one.2.1]
  have ssImg : src (mapRow (g∘act q) t)=g (History.receiving q) := by
    rw [F.src _ th,ss]
    change g (act q (hd q))=g (History.receiving q)
    have e := (step_three_old_read row width step (by rwa [ss] at old) (ss ▸ ts.1.1)).2
    rw [e,replaceHead,if_pos rfl]
  refine ⟨hh,ss,hhImg,ssImg,?_⟩
  let R' := mapRow (g∘act q) t
  change 3≤hd R' at high
  have mono : ∀ x∈inputs R',x=g a := by
    intro x mx
    have info := inputs_between actual mx
    have sx : src R'=cutLo R' := if_neg (by omega)
    have upper : x<src R' := sx.symm ▸ info.2
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take mx)
    have my0 := on _ my
    rw [F.src _ th] at upper
    have lower : 3≤y := by
      by_contra! ls
      have hh := info.1
      change hd R'≤(g∘act q) y at hh
      rw [F.fix _ (by omega)] at hh
      omega
    have ub := (F.cmp my0 ts).mp upper
    have f := one_lower_saved_old_alphabet world row width step head cut one my0.1 (ub.trans old)
    rcases f with small|eq|too
    · omega
    · change g (act q y)=g a
      rw [eq,Loose.fix row one.2.1]
    omega
  have card : (inputs R').toFinset⊆{g a} := by
    intro x mx
    exact Finset.mem_singleton.mpr (mono _ (List.mem_toFinset.mp mx))
  have nd : (inputs R').Nodup :=
    (actual.increasing.sublist (List.take_sublist _ _)).imp (fun x=>x.ne)
  have bound := Finset.card_le_card card
  rw [List.toFinset_card_of_nodup nd,(lengths actual).1,Finset.card_singleton] at bound
  exact bound

/-- With width six the unique moving exit is itself
step three, and its two stages are born strictly
inside the written tile, not in the unrelated older
receiving archive. -/
theorem one_lower_six_exit_has_generated_cuts
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3)
    (head : hd q∈Γ) (cut : cutLo q∈Γ) (recv : History.receiving q∈Γ)
    (one : OneLowerSave Γ a (hd q)) (sup : OnRows (available P q) (V++[t]))
    (move : SparseMove Γ (P.length+1) ((V++[t]).map (mapRow (act q))) g)
    (actual : RowAt m (mapRow (g∘act q) t))
    (high : 3≤hd (mapRow (g∘act q) t))
    (moving : hd (mapRow (g∘act q) t)<src (mapRow (g∘act q) t))
    (old : src t<cutLo q) (six : (mapRow (g∘act q) t).1.length=6) :
    let R' := mapRow (g∘act q) t
    R'.2=3 ∧ hd R'=g a ∧ src R'=g (History.receiving q) ∧
      hd R'∈Γ.map g ∧ cutLo R'∈Γ.map g ∧ (∀ x∈Γ.map g,hd R'≤x) ∧
      g (P.length+1)≤cutHi R' ∧ cutHi R'<History.receiving R' ∧
      History.receiving R'<m ∧ Saved (Γ.map g) R' ∧ Horizon (Γ.map g) R' := by
  intro R'
  change 3≤hd R' at high
  obtain ⟨th,ts,hh,ss,arityOne⟩ :=
    one_lower_sparse_exit_shape world row width step head cut one sup move actual high moving old
  have legal := actual.step
  have stepR : R'.2=3 := by
    change StepAllowed R'.1.length R'.2 at legal
    change arity R'≤1 at arityOne
    change R'.1.length=6 at six
    unfold StepAllowed arity at *
    omega
  have rc : src R'=cutLo R' := if_neg (by omega)
  have aPaid : hd R'∈Γ.map g := hh ▸ List.mem_map_of_mem one.1
  have bPaid : cutLo R'∈Γ.map g := rc ▸ (ss ▸ List.mem_map_of_mem recv)
  have least : ∀ x∈Γ.map g,hd R'≤x := by
    intro x mx
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
    rw [hh]
    by_cases same : y=a
    · rw [same]
    have above : a<y := by
      by_contra! notLt
      exact same (one.2.2 _ my (by have := one.2.1;omega))
    exact (move.lt (.inr (.inl one.1)) (.inr (.inl my)) above).le
  have upper := History.step_three_upper actual six stepR high
  have zero : (g∘act q) 0=0 := by
    change g (act q 0)=0
    rw [(act_ren row (world.bound head).1).fix 0 (by decide),move.fix 0 (by decide)]
  let N := P.length+1
  have pin : g N-1+1=g N := Nat.sub_add_cancel
    ((show 1≤N by dsimp [N];omega).trans move.nonshrinking)
  have F := move.ren_comp pin (act_ren row (world.bound head).1)
  have on : ∀ x∈t.1,Keep Γ P.length (V++[t]) (Dom q) (act q) x :=
    mapped_keep (Γ:=Γ) (n:=P.length) (f:=act q) (fun r m x mx=>(sup _ m _ mx).1) _ (by simp)
  have sm : src t∈t.1 := by
    have len := actual.nontrivial
    have ft := actual.step_fits
    simp only [mapRow,List.length_map] at len ft
    unfold src cutLo fromEnd
    split <;> rw [List.getD_eq_getElem _ _ (by omega)] <;> exact List.getElem_mem _
  have hm : hd t∈t.1 := by
    have len := actual.nontrivial
    simp only [mapRow,List.length_map] at len
    unfold hd
    rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have beyond : g N≤cutHi R' := by
    obtain ⟨x,mx,eq⟩ := List.mem_map.mp upper.1
    have h : (g∘act q) (src t)<(g∘act q) x := by
      rw [←F.src _ (on _ hm),eq]
      exact rc ▸ (cuts actual).1
    have raw := (F.cmp (on _ sm) (on _ mx)).mp h
    have aff : cutLo q≤x := by
      by_contra! small
      have le := (step_three_old_read row width step small (sup _ (by simp) _ mx).1).1
      omega
    have tail : N≤act q x := by
      have cq := cuts row
      rw [act,if_neg (by omega),row.own]
      dsimp [N]
      omega
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le tail
    change g (act q x)=_ at eq
    rw [e,move.tail] at eq
    change g N+d=cutHi R' at eq
    rw [←eq]
    exact Nat.le_add_right ..
  have recvBefore : History.receiving R'<m := by
    have e : History.receiving R'=fromEnd R'.1 3 := by
      unfold History.receiving fromEnd
      rw [six]
    rw [e,←actual.own]
    exact fromEnd_strict actual.increasing (by decide) (by decide) (by omega)
  have split : ∀ x∈R'.1, x=hd R' ∨ x=cutLo R' ∨ cutHi R'≤x := by
    intro x mx
    obtain ⟨k,kl,rfl⟩ := List.getElem_of_mem mx
    have a0 : hd R'=R'.1[0] := by
      unfold hd
      rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
    have a1 : cutLo R'=R'.1[1] := by
      unfold cutLo fromEnd
      have e : R'.1.length-(R'.2+2)=1 := by rw [six,stepR]
      rw [e,List.getD_eq_getElem]
    have a2 : cutHi R'=R'.1[2] := by
      unfold cutHi fromEnd
      have e : R'.1.length-(R'.2+1)=2 := by rw [six,stepR]
      rw [e,List.getD_eq_getElem]
    rcases show k=0 ∨ k=1 ∨ k=2 ∨ 2<k by omega with rfl|rfl|rfl|after
    · exact .inl a0.symm
    · exact .inr (.inl a1.symm)
    · exact .inr (.inr a2.le)
    exact .inr (.inr (a2.trans_le ((List.pairwise_iff_getElem.mp actual.increasing)
      2 k (by omega) kl after).le))
  refine ⟨stepR,hh,ss,aPaid,bPaid,least,beyond,upper.2.2,recvBefore,?_,?_⟩
  · intro x mx _ le
    rcases split x mx with rfl|rfl|other
    · exact aPaid
    · exact bPaid
    rw [rc] at le
    have e : cutLo R'<cutHi R' := (cuts actual).1
    omega
  intro x mx _ absent y my
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp my
  have before := move.lt (.inr (.inl mz)) (.inr (.inr (.inl le_rfl)))
    (by have := (world.bound mz).2;omega)
  rcases split x mx with rfl|rfl|after
  · exact (absent aPaid).elim
  · exact (absent bPaid).elim
  exact before.trans_le (beyond.trans after)

private theorem minimum_head_simple_six {Γ : List ℕ} {K : Pat} {r : R}
    (u : Unbounded.Real Γ K) (v : Valid K) (vr : Valid (K++[r]))
    (w : r.1.length=6) (s : r.2=3) (head : hd r∈Γ) (cut : cutLo r∈Γ)
    (min : ∀ x∈Γ,hd r≤x) (fit : Fits r (spanRows K r)) :
    Simple (cutLo r-1) (spanRows K r) := by
  intro t mt old
  obtain ⟨i,tag⟩ := row_mem v (sub_span mt)
  have h := hd_le tag (src_mem tag)
  have row := rowAt_last vr
  have strict := step_three_head_lt row w s
  have reference : ∀ x∈t.1,x<cutLo r → x≤2 ∨ x=hd r := by
    intro x mx low
    have d := fit.dom _ mt _ mx
    rcases (step_three_old_read row w s low d).1.eq_or_lt with eq|before
    · exact .inr eq
    rcases u.exposed cut head strict (List.mem_of_mem_take mt) mx before with small|paid
    · exact .inl small
    exact (before.not_ge (min _ paid)).elim
  rcases reference (src t) (src_mem tag) (by omega) with small|eq
  · exact .inl (by omega)
  rcases reference (hd t) (head_mem tag) (by omega) with small|eq₂
  · exact .inl (by omega)
  exact .inr (eq₂.trans eq.symm)

/-- Once the generated receiver suffixes are guarded,
the actual six-wide one-lower exit is ranked. When it
only has passive debt, no new payment is required. -/
theorem one_lower_six_exit_rank_with_generated_guards
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3)
    (head : hd q∈Γ) (cut : cutLo q∈Γ) (recv : History.receiving q∈Γ)
    (one : OneLowerSave Γ a (hd q)) (sup : OnRows (available P q) (V++[t]))
    (move : SparseMove Γ (P.length+1) ((V++[t]).map (mapRow (act q))) g)
    (u : Unbounded.Real (Γ.map g) K) (w : Unbounded.Tape K)
    (v : Valid (K++[mapRow (g∘act q) t]))
    (high : 3≤hd (mapRow (g∘act q) t))
    (moving : hd (mapRow (g∘act q) t)<src (mapRow (g∘act q) t))
    (old : src t<cutLo q) (six : (mapRow (g∘act q) t).1.length=6)
    (fit : Fits (mapRow (g∘act q) t) (spanRows K (mapRow (g∘act q) t)))
    (stages : let R' := mapRow (g∘act q) t
      History.needsTarget (Γ.map g) K R' →
      (cutHi R'∈Γ.map g → GuardedReceiverStem (Γ.map g)
        (History.receiving R') (K.drop (History.receiving R'-1))) ∧
      (cutHi R'∉Γ.map g → GuardedReceiverStem (Γ.map g)
        (cutHi R') (K.drop (cutHi R'-1)) ∧
        GuardedReceiverStem (cutHi R'::Γ.map g)
          (History.receiving R') (K.drop (History.receiving R'-1)))) :
    Ranked (K++[mapRow (g∘act q) t]) := by
  let R' := mapRow (g∘act q) t
  obtain ⟨s,_,_,h,c,min,_,_,_,_,hz⟩ := one_lower_six_exit_has_generated_cuts world row width step
    head cut recv one sup move (rowAt_last v) high moving old six
  by_cases debt : Missing (Γ.map g) K R'
  · obtain ⟨z,mz,oldName,after,absent⟩ := debt
    have qr := rowAt_last v
    have hdLe : hd R'≤cutLo R' := head_le_cut qr.increasing qr.step_fits
    change 3≤hd R' at high
    have p : 0<hd (mapRow (g∘act q) t) := by change 0<hd R';omega
    have mem := (act_old qr oldName (hdLe.trans after.le) p).2
    have highName : 3≤act R' (src z) := by omega
    have fresh : History.needsTarget (Γ.map g) K R' :=
      ⟨z,mz,oldName,after,hz _ mem highName absent⟩
    exact minimum_head_fresh_with_moving_receivers u w v high six s h c min hz fit fresh
      (stages fresh)
  have qr := rowAt_last v
  have rank := u.simple_read_no_missing w v high (step_three_head_lt qr six s) h c hz fit
    (minimum_head_simple_six u w.1 v six s h c min fit) debt
  exact rank.1

#print axioms step_three_old_images_paid
#print axioms one_lower_sparse_exit_shape
#print axioms one_lower_six_exit_has_generated_cuts
#print axioms one_lower_six_exit_rank_with_generated_guards

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
