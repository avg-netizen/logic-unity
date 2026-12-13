import LogicUnity.Lanes.AstraA8.HistoryRootPaddedReverse

/-! Reverse transports of root-padded blocks. A native
test can be moved through a larger receiving archive
by appending harmless root rows to its context. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H K D E V W : Pat} {g f : ℕ→ℕ} {Γ : List ℕ}

private theorem old_ref_core {j x : ℕ} {t : R} (row : RowAt j t) (lt : x<j+1) :
    x∈t.1 → x∈t.1.dropLast := by
  have eq : t.1=t.1.dropLast++[j+1] := by
    conv_lhs => rw [row_split_last row]
    conv_rhs =>
      enter [1,1]
      rw [row_split_last row]
    rw [List.dropLast_append_of_ne_nil (by simp)]
    simp [List.append_assoc]
  intro m
  rw [eq] at m
  exact (List.mem_append.mp m).resolve_right (by simpa using lt.ne)

private theorem source_owner {i : ℕ} {t : R} (row : RowAt i t)
    (mono : StrictMono g) (fix : ∀ x≤2,g x=x) : src (roleRow g t)=g (src t) := by
  unfold src
  rw [role_head row]
  by_cases lo : hd t<3
  · rw [if_pos lo,if_pos (by rw [fix _ (by omega)];exact lo)]
    exact role_end (by decide) row.nontrivial
  have l := mono.id_le (hd t)
  change hd t≤g (hd t) at l
  rw [if_neg lo,if_neg (by omega)]
  exact (role_cuts row).1

/-- Only aligned old names and the three base values
can enter a root-padded moved suffix. The statement
ranges over the actual supported names, not every
coordinate in the old archive. -/
theorem root_shadow_old_support
    (h : RoleShadow g (H++D) (K++E)) (cut : g (H.length+1)=K.length+1)
    (valid : Valid (K++E)) (roots : RootPadding g (H++D) (K++E))
    (save : ∀ a∈Γ,a≤H.length) (hl : 2≤H.length) {x : ℕ} (old : x≤K.length)
    (named : Names (Γ.map g) (K.length+1) E x) :
    ∃ y≤H.length, Names Γ (H.length+1) D y ∧ g y=x := by
  rcases named with small|paid|inside|⟨t,mt,mx⟩
  · exact ⟨x,small.trans hl,.inl small,h.fix _ small⟩
  · obtain ⟨y,my,rfl⟩ := List.mem_map.mp paid
    exact ⟨y,save _ my,.inr (.inl my),rfl⟩
  · omega
  obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem mt
  let i := K.length+j+1
  have qIndex : K.length+j<(K++E).length := by rw [List.length_append];omega
  have donor := valid.rows (K.length+j) qIndex
  simp only [List.getElem_append_right (show K.length≤K.length+j by omega),Nat.add_sub_cancel_left] at donor
  classical
  by_cases gap : Unowned g (H++D).length i
  · obtain ⟨a,b,root⟩ := roots (K.length+j) qIndex gap
    simp only [List.getElem_append_right (show K.length≤K.length+j by omega),Nat.add_sub_cancel_left] at root
    rw [root] at donor mx
    have head : a=i := donor.own
    have next : b=i+1 := donor.next
    have base : x≤2 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
      unfold i at head next
      rcases mx with rfl|rfl|rfl|rfl|rfl <;> omega
    exact ⟨x,base.trans hl,.inl base,h.fix _ base⟩
  unfold Unowned at gap
  push Not at gap
  obtain ⟨q,q0,qn,eq⟩ := gap
  have past : H.length<q := by
    have z : g (H.length+1)≤g q := by rw [cut,eq];unfold i;omega
    exact (h.mono.le_iff_le.mp z)
  let k := q-1-H.length
  have ki : H.length+k+1=q := by unfold k;omega
  have kl : k<D.length := by rw [List.length_append] at qn;unfold k;omega
  have pos : H.length+k<(H++D).length := by rw [List.length_append];omega
  have e := (h.atRow (H.length+k) pos).2
  rw [ki,eq,show i-1=K.length+j by unfold i;omega,List.getD_eq_getElem _ _ qIndex] at e
  simp only [List.getElem_append_right (show K.length≤K.length+j by omega),
    List.getElem_append_right (show H.length≤H.length+k by omega),Nat.add_sub_cancel_left] at e
  have core := old_ref_core donor (by omega) mx
  rw [e,role_core] at core
  obtain ⟨y,my,he⟩ := List.mem_map.mp core
  have yBound : y≤H.length := by
    have z : g y<g (H.length+1) := by rw [he,cut];omega
    have v := h.mono.lt_iff_lt.mp z
    omega
  exact ⟨y,yBound,.inr (.inr (.inr ⟨_,List.getElem_mem kl,
    (List.dropLast_sublist _).subset my⟩)),he⟩

/-- On the supported old receiving names take the inverse
owner, then the given native sparse move. On all new
addresses take the translation to the enlarged archive. -/
def inverseContextMove (g f : ℕ→ℕ) (n m p x : ℕ) : ℕ :=
  if x≤m then f (retractOwner g n x) else x+(p-m)

theorem inverseContext_old
    (mono : StrictMono g) (cut : g (H.length+1)=K.length+1)
    {x : ℕ} (lo : x≤H.length) :
    inverseContextMove g f H.length K.length W.length (g x)=f x := by
  have q : g x≤K.length := (mono.monotone lo).trans (archive_stays mono cut)
  rw [inverseContextMove,if_pos q,retract_exact mono lo rfl]

theorem inverse_sparse_move
    (h : RoleShadow g (H++D) (K++E)) (cut : g (H.length+1)=K.length+1)
    (v : Valid (K++E)) (roots : RootPadding g (H++D) (K++E))
    (save : ∀ a∈Γ,a≤H.length) (move : SparseMove Γ (H.length+1) D f)
    (size : V.length+1=f (H.length+1)) (vle : K.length≤W.length) (len : V.length≤W.length) :
    SparseMove (Γ.map g) (K.length+1) E (inverseContextMove g f H.length K.length W.length) := by
  let F := inverseContextMove g f H.length K.length W.length
  have nativeLen : 2≤H.length := by have := move.positive;omega
  have larger : H.length≤K.length := by
    have b : H.length+1≤g (H.length+1) := h.mono.id_le _
    omega
  have fRen := move.ren
  rw [Nat.add_sub_cancel,←size,Nat.add_sub_cancel] at fRen
  have top : inverseContextMove g f H.length K.length W.length (K.length+1)=W.length+1 := by unfold inverseContextMove;rw [if_neg (by omega)];omega
  refine ⟨by omega,by rw [top];omega,?_,?_,?_⟩
  · intro x sm
    have old : x≤H.length := sm.trans nativeLen
    have e : F (g x)=f x := inverseContext_old h.mono cut old
    rw [h.fix _ sm,move.fix _ sm] at e
    exact e
  · intro d
    rw [top]
    unfold inverseContextMove
    rw [if_neg (by omega)]
    omega
  intro x y hx hy xy
  by_cases low : y≤K.length
  · obtain ⟨a,alo,an,rfl⟩ := root_shadow_old_support h cut v roots save nativeLen (xy.le.trans low) hx
    obtain ⟨b,blo,bn,e⟩ := root_shadow_old_support h cut v roots save nativeLen low hy
    rw [←e,inverseContext_old h.mono cut alo,inverseContext_old h.mono cut blo]
    exact move.lt an bn (h.mono.lt_iff_lt.mp (e ▸ xy))
  · by_cases old : x≤K.length
    · obtain ⟨a,alo,an,rfl⟩ := root_shadow_old_support h cut v roots save nativeLen old hx
      rw [inverseContext_old h.mono cut alo]
      have p := fRen.low an alo
      change f a < inverseContextMove g f H.length K.length W.length y
      rw [inverseContextMove,if_neg low]
      omega
    rw [inverseContextMove,if_neg old,inverseContextMove,if_neg low]
    omega

def inverseContextOwners (g : ℕ→ℕ) (n m a b x : ℕ) : ℕ :=
  if x≤a then x else g (x-(a-n))+(b-m)

private theorem inverse_owner_fixed {x : ℕ} (lo : x≤V.length) :
    inverseContextOwners g H.length K.length V.length W.length x=x := if_pos lo

private theorem inverse_owner_tail {x : ℕ} (nV : H.length≤V.length) (hi : H.length < x) :
    inverseContextOwners g H.length K.length V.length W.length (x+(V.length-H.length))=
      g x+(W.length-K.length) := by
  unfold inverseContextOwners
  rw [if_neg (by omega),Nat.add_sub_cancel]

private theorem inverse_owner_strict
    (mono : StrictMono g) (cut : g (H.length+1)=K.length+1)
    (nV : H.length≤V.length) (mW : K.length≤W.length) (vw : V.length≤W.length) :
    StrictMono (inverseContextOwners g H.length K.length V.length W.length) := by
  intro x y xy
  unfold inverseContextOwners
  split_ifs with oldX oldY oldY
  · exact xy
  · have bound := mono.monotone (show H.length+1≤y-(V.length-H.length) by omega)
    rw [cut] at bound
    omega
  · omega
  exact Nat.add_lt_add_right (mono (by omega)) _

private theorem inverse_point {S : ℕ→Prop}
    (mono : StrictMono g) (cut : g (H.length+1)=K.length+1)
    (m : Ren H.length V.length S f) {x : ℕ} (on : S x) :
    inverseContextMove g f H.length K.length W.length (g x)=
      inverseContextOwners g H.length K.length V.length W.length (f x) := by
  by_cases old : x≤H.length
  · rw [inverseContext_old mono cut old,inverse_owner_fixed (m.low on old)]
  have z : K.length+1≤g x := cut ▸ (mono.monotone (show H.length+1≤x by omega))
  rw [inverseContextMove,if_neg (by omega),m.shift _ (by omega),inverse_owner_tail m.le (by omega)]

private theorem inverse_role_row {i : ℕ} {t : R} {S : ℕ→Prop}
    (mono : StrictMono g) (cut : g (H.length+1)=K.length+1)
    (m : Ren H.length V.length S f) (on : ∀ x∈t.1,S x)
    (row : RowAt i t) (first : H.length < i) :
    mapRow (inverseContextMove g f H.length K.length W.length) (roleRow g t)=
      roleRow (inverseContextOwners g H.length K.length V.length W.length) (mapRow f t) := by
  let a := inverseContextMove g f H.length K.length W.length
  let b := inverseContextOwners g H.length K.length V.length W.length
  have p : K.length+1≤g i := cut ▸ (mono.monotone (show H.length+1≤ i by omega))
  have marker : a (g i+1)=b (f i)+1 := by
    unfold a
    rw [inverseContextMove,if_neg (by omega),m.shift _ first]
    change g i+1+(W.length-K.length)=
      inverseContextOwners g H.length K.length V.length W.length (i+(V.length-H.length))+1
    rw [inverse_owner_tail m.le first]
    omega
  have own : fromEnd (mapRow f t).1 2=f i := by
    change fromEnd (t.1.map f) 2=f i
    rw [m.last,row.own]
  have dl : (t.1.map f).dropLast=t.1.dropLast.map f := (List.map_dropLast ..).symm
  apply Prod.ext
  · change (t.1.dropLast.map g++[g (fromEnd t.1 2)+1]).map a =
      (t.1.map f).dropLast.map b++[b (fromEnd (mapRow f t).1 2)+1]
    rw [List.map_append,List.map_singleton,dl,own,row.own,marker,List.map_map,List.map_map]
    apply congrArg (fun l : Row=>l++[b (f i)+1])
    exact List.map_congr_left (fun x hx=>inverse_point mono cut m (on _ ((List.dropLast_sublist _).subset hx)))
  rfl

/-- The inverse lift constructs a literal receiving
counterpart of each relocated native row. On the
new old archive the shadow is identity; a padding
buffer is root-only and costs no native owner. -/
theorem inverse_context_shadow {S T : ℕ→Prop}
    (h : RoleShadow g (H++D) (K++E)) (cut : g (H.length+1)=K.length+1)
    (v : Unbounded.Tape (H++D)) (Vv : Valid V) (pre : V<+:W)
    (buffer : RootPadding id V W) (roots : RootPadding g (H++D) (K++E))
    (m : Ren H.length V.length S f) (on : OnRows S D)
    (a : Ren K.length W.length T (inverseContextMove g f H.length K.length W.length)) :
    let fR := inverseContextMove g f H.length K.length W.length
    let p := inverseContextOwners g H.length K.length V.length W.length
    RoleShadow p (V++D.map (mapRow f)) (W++E.map (mapRow fR)) ∧
      RootPadding p (V++D.map (mapRow f)) (W++E.map (mapRow fR)) := by
  intro fR p
  have nl := m.le
  have kl := a.le
  have vl := pre.length_le
  have fixV : ∀ x≤V.length,p x=x := fun _ z=>inverse_owner_fixed z
  refine ⟨⟨inverse_owner_strict h.mono cut nl kl vl,fun x sm=>fixV _ (sm.trans Vv.base_len),?_⟩,?_⟩
  · intro j hj
    by_cases old : j<V.length
    · have small : j<W.length := old.trans_le vl
      rw [fixV _ (by omega),Nat.add_sub_cancel,List.getD_append _ _ _ _ small,
        List.getD_eq_getElem _ _ small,List.getElem_append_left old]
      exact ⟨by rw [List.length_append];omega,(pre.getElem old).symm.trans (role_self Vv fixV old).symm⟩
    let k := j-V.length
    have lk : k<D.length := by
      rw [List.length_append,List.length_map] at hj
      unfold k
      omega
    let x := H.length+k+1
    have ox : H.length < x := by unfold x;omega
    have x0 : H.length+k<(H++D).length := by rw [List.length_append];omega
    have go : p (j+1)=g x+(W.length-K.length) := by
      rw [show j+1=x+(V.length-H.length) by unfold x k;omega]
      exact inverse_owner_tail nl ox
    have gpos : K.length<g x := by
      have z := h.mono.monotone (show H.length+1≤x by omega)
      rw [cut] at z
      omega
    have atOld := h.atRow (H.length+k) x0
    change g x≤(K++E).length ∧ _ at atOld
    have bound := atOld.1
    rw [List.length_append] at bound
    have ek : g x-1-K.length<E.length := by omega
    have er := atOld.2
    change (K++E).getD (g x-1) ([],0)=_ at er
    rw [List.getD_append_right _ _ _ _ (by omega),List.getD_eq_getElem _ _ ek] at er
    simp only [List.getElem_append_right (show H.length≤H.length+k by omega),Nat.add_sub_cancel_left] at er
    refine ⟨by rw [go,List.length_append,List.length_map];omega,?_⟩
    rw [go,List.getD_append_right _ _ _ _ (by omega),
      show g x+(W.length-K.length)-1-W.length=g x-1-K.length by omega,
      List.getD_eq_getElem _ _ (by rw [List.length_map];exact ek),List.getElem_map,er,
      List.getElem_append_right (by omega),List.getElem_map]
    have row := v.1.rows (H.length+k) x0
    simp only [List.getElem_append_right (show H.length≤H.length+k by omega),Nat.add_sub_cancel_left] at row
    exact inverse_role_row h.mono cut m (on _ (List.getElem_mem lk)) row ox
  · intro j jlen no
    have late : V.length≤j := by
      by_contra! old
      exact no (j+1) (by omega) (by rw [List.length_append];omega) (fixV _ (by omega))
    by_cases prior : j<W.length
    · rw [List.getElem_append_left prior]
      exact buffer j prior (fun k _ z e=>by change k=j+1 at e;omega)
    let k := j-W.length
    have ek : k<E.length := by rw [List.length_append,List.length_map] at jlen;unfold k;omega
    let y := K.length+k+1
    have j0 : K.length+k<(K++E).length := by rw [List.length_append];omega
    have earlier : Unowned g (H++D).length y := by
      intro i i0 il e
      have hi : H.length < i := h.mono.lt_iff_lt.mp (by
        rw [e];unfold y
        have z := archive_stays h.mono cut
        omega)
      have z : i+(V.length-H.length)≤(V++D.map (mapRow f)).length := by
        rw [List.length_append] at il
        rw [List.length_append,List.length_map]
        omega
      apply no _ (by omega) z
      change inverseContextOwners g H.length K.length V.length W.length (i+(V.length-H.length))=j+1
      rw [inverse_owner_tail nl hi,e]
      unfold y k
      omega
    obtain ⟨x,y,e⟩ := roots (K.length+k) j0 earlier
    simp only [List.getElem_append_right (show K.length≤K.length+k by omega),Nat.add_sub_cancel_left] at e
    rw [List.getElem_append_right (by omega),List.getElem_map,e]
    have zf : ∀ x≤2,fR x=x := a.fix
    exact ⟨fR x,fR y,by simp [mapRow,zf]⟩

theorem root_shadow_clear_reflect
    (h : RoleShadow g (H++D) (K++E)) (cut : g (H.length+1)=K.length+1)
    (v : Valid (H++D)) (c : Clear (Γ.map g) (K.length+1) E) :
    Clear Γ (H.length+1) D := by
  intro t mt x mx
  by_cases high : H.length+1≤x
  · exact .inr (.inr (.inl high))
  obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem mt
  have pos : H.length+j<(H++D).length := by rw [List.length_append];omega
  have own := h.atRow (H.length+j) pos
  let k := g (H.length+j+1)-K.length-1
  have ge : K.length+1≤g (H.length+j+1) := cut ▸ (h.mono.monotone (by omega))
  have idx : g (H.length+j+1)-1-K.length=k := by unfold k;omega
  have kl : k<E.length := by
    have e := own.1
    rw [List.length_append] at e
    unfold k
    omega
  have hit := own.2
  rw [List.getD_append_right _ _ _ _ (by omega),idx,List.getD_eq_getElem _ _ kl] at hit
  simp only [List.getElem_append_right (show H.length≤H.length+j by omega),Nat.add_sub_cancel_left] at hit
  have row := v.rows (H.length+j) pos
  simp only [List.getElem_append_right (show H.length≤H.length+j by omega),Nat.add_sub_cancel_left] at row
  have core := old_ref_core row (by omega) mx
  have img : g x∈E[k].1 := by
    rw [hit]
    exact List.mem_append_left _ (List.mem_map_of_mem core)
  rcases c _ (List.getElem_mem kl) _ img with base|paid|late|⟨old,notSrc⟩
  · by_cases xs : x≤2
    · exact .inl xs
    have z := h.mono (show 2<x by omega)
    rw [h.fix 2 (by decide)] at z
    omega
  · obtain ⟨y,m,e⟩ := List.mem_map.mp paid
    exact .inr (.inl (h.mono.injective e ▸ m))
  · have z := h.mono.lt_iff_lt.mpr (show x<H.length+1 by omega)
    rw [cut] at z
    omega
  refine .inr (.inr (.inr ⟨fun y m=>h.mono.lt_iff_lt.mp (old _ (List.mem_map_of_mem m)),?_⟩))
  intro eq
  exact notSrc (by rw [hit,source_owner row h.mono h.fix,eq])

private theorem recipient_prefix_for_native
    (h : RoleShadow g (H++D) (K++E)) (cut : g (H.length+1)=K.length+1)
    (roots : RootPadding g (H++D) (K++E)) (hlen : 2≤H.length)
    {B : Pat} (pre : B<+:D) :
    ∃ T, T<+:E ∧ RoleShadow g (H++B) (K++T) ∧ RootPadding g (H++B) (K++T) := by
  let w := max K.length (g ((H++B).length))
  have pos : 0<(H++B).length := by rw [List.length_append];omega
  have bound : g ((H++B).length)≤(K++E).length := by
    have sub : (H++B)<+:(H++D) := (List.prefix_append_right_inj ..).2 pre
    have old := h.atRow ((H++B).length-1) (by have := sub.length_le;omega)
    have x := old.1
    rwa [Nat.sub_add_cancel (by omega : 1≤(H++B).length)] at x
  have stop : w≤(K++E).length := by
    exact max_le (by simp) bound
  have lenK : K.length≤w := le_max_left ..
  let T := E.take (w-K.length)
  have es : T<+:E := List.take_prefix ..
  have ph : (H++B)<+:(H++D) := (List.prefix_append_right_inj ..).2 pre
  have pk : (K++T)<+:(K++E) := (List.prefix_append_right_inj ..).2 es
  have len : (K++T).length=w := by
    rw [List.length_append]
    unfold T
    rw [List.length_take,Nat.min_eq_left (by rw [List.length_append] at stop;omega)]
    omega
  have upper : ∀ i≤(H++B).length,g i≤(K++T).length := fun i le=>
    (h.mono.monotone le).trans (by rw [len];exact le_max_right ..)
  have back : ∀ i,g i≤(K++T).length → i≤(H++B).length := by
    intro i b
    by_contra! larger
    have x := h.mono larger
    have z : g i≤w := len ▸ b
    have a : K.length<g i := by
      have t := h.mono.monotone (show H.length+1≤ i by rw [List.length_append] at larger;omega)
      rw [cut] at t
      omega
    exact (max_lt_iff.mpr ⟨a,x⟩).not_ge z
  refine ⟨T,es,⟨h.mono,h.fix,?_⟩,?_⟩
  · intro j hj
    have z := upper (j+1) (by omega)
    have p := h.mono (show 0<j+1 by omega)
    rw [h.fix 0 (by decide)] at p
    have e := (h.atRow j (hj.trans_le ph.length_le)).2
    obtain ⟨L,rest⟩ := pk
    have inK : g (j+1)-1<(K++T).length := by omega
    rw [←rest,List.getD_append _ _ _ _ inK] at e
    exact ⟨z,e.trans (congrArg (roleRow g) (ph.getElem hj).symm)⟩
  intro j hj no
  obtain ⟨a,b,e⟩ := roots j (hj.trans_le pk.length_le) (fun i i0 il eq=>by
    exact no i i0 (back i (by rw [eq];omega)) eq)
  exact ⟨a,b,(pk.getElem hj).trans e⟩

private theorem enough_root_buffer
    (v : Unbounded.Tape V) (u : Unbounded.Real Γ V) (n : ℕ) :
    ∃ W, V<+:W ∧ W.length=V.length+n ∧ Unbounded.Tape W ∧
      Unbounded.Real Γ W ∧ RootPadding id V W := by
  induction n with
  | zero =>
    refine ⟨V,List.prefix_rfl,by simp,v,u,?_⟩
    intro j hj no
    exact (no (j+1) (by omega) (by omega) rfl).elim
  | succ n ih =>
    obtain ⟨W,pre,len,wt,r,pa⟩ := ih
    let t := nodeRow 0 (W.length+1)
    have tRow : RowAt (W.length+1) t := by
      refine ⟨?_,by change 3≤5;decide,rfl,rfl,?_⟩
      · change List.Pairwise (·<·) [0,1,2,W.length+1,W.length+1+1]
        have l := wt.1.base_len
        simp
        omega
      change StepAllowed 5 2
      exact .inl (by decide)
    have v' : Unbounded.Tape (W++[t]) := by
      refine ⟨valid_snoc wt.1 tRow,clean_app wt.2 ?_⟩
      intro s m
      obtain rfl := List.mem_singleton.mp m
      exact .inl ⟨_,_,rfl⟩
    have block : Worlds.Block Unbounded.Tape Γ (W.length+1) [t] := by
      apply Unbounded.simple_row (Or.inl (by change 0<3;decide))
      intro s m y my
      obtain rfl := List.mem_singleton.mp m
      change y∈[0,1,2,W.length+1,W.length+1+1] at my
      simp only [List.mem_cons,List.not_mem_nil,or_false] at my
      rcases my with rfl|rfl|rfl|rfl|rfl
      all_goals first | exact .inl (by decide) | exact .inr (.inr (.inl (by omega)))
    have r' := Worlds.Real.extend Unbounded.policy r block v'
    refine ⟨_,pre.trans (List.prefix_append ..),by rw [List.length_append,List.length_singleton,len];omega,
      v',r',?_⟩
    intro j hj no
    by_cases old : j<W.length
    · rw [List.getElem_append_left old]
      exact pa j old no
    have eq : j=W.length := by rw [List.length_append,List.length_singleton] at hj;omega
    subst j
    simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_singleton]
    exact ⟨_,_,rfl⟩

/-- A certificate on the root-padded receiver reflects
to the native block, even over an archive too short for
the original receiving move. The buffer is added to the
hypothetical test context, not to the native block. -/
theorem root_shadow_block_reflect
    (h : RoleShadow g (H++D) (K++E)) (cut : g (H.length+1)=K.length+1)
    (v : Unbounded.Tape (H++D)) (w : Unbounded.Tape (K++E))
    (hlen : 2≤H.length) (roots : RootPadding g (H++D) (K++E))
    (save : ∀ a∈Γ,a≤H.length)
    (cert : Worlds.Block Unbounded.Tape (Γ.map g) (K.length+1) E) :
    Worlds.Block Unbounded.Tape Γ (H.length+1) D := by
  refine ⟨root_shadow_clear_reflect h cut v.1 cert.1,?_⟩
  intro B sub f move V len u test
  obtain ⟨T,tp,sh,pa⟩ := recipient_prefix_for_native h cut roots hlen sub
  have preN : (H++B)<+:(H++D) := (List.prefix_append_right_inj ..).2 sub
  have preR : (K++T)<+:(K++E) := (List.prefix_append_right_inj ..).2 tp
  have kl : 2≤K.length := by
    have a : H.length+1≤g (H.length+1) := h.mono.id_le _
    omega
  have vB := Unbounded.closed.pre v preN (List.prefix_of_prefix_length_le v.1.starts preN
    (by change 2≤(H++B).length;rw [List.length_append];omega))
  have wT := Unbounded.closed.pre w preR (List.prefix_of_prefix_length_le w.1.starts preR
    (by change 2≤(K++T).length;rw [List.length_append];omega))
  have b := (Worlds.Real.base u).1
  have vV := Unbounded.closed.pre test (List.prefix_append ..)
    (List.prefix_of_prefix_length_le test.1.starts (List.prefix_append ..) b)
  obtain ⟨W,pw,wlen,wW,uw,ro⟩ := enough_root_buffer vV u (K.length-V.length)
  have moveK := inverse_sparse_move sh cut wT.1 pa save move len (by omega) pw.length_le
  let fK := inverseContextMove g f H.length K.length W.length
  have lK : W.length+1=inverseContextMove g f H.length K.length W.length (K.length+1) := by
    unfold inverseContextMove
    rw [if_neg (by omega)]
    omega
  have lifted : (Γ.map g).map fK=Γ.map f := by
    rw [List.map_map]
    exact List.map_congr_left (fun y ym=>inverseContext_old h.mono cut (save _ ym))
  have F := move.ren
  have A := moveK.ren
  rw [Nat.add_sub_cancel,←len,Nat.add_sub_cancel] at F
  rw [Nat.add_sub_cancel,←lK,Nat.add_sub_cancel] at A
  have refN : OnRows (Names Γ (H.length+1) B) B :=
    fun t mt x mx=>.inr (.inr (.inr ⟨t,mt,mx⟩))
  have refR : OnRows (Names (Γ.map g) (K.length+1) T) T :=
    fun t mt x mx=>.inr (.inr (.inr ⟨t,mt,mx⟩))
  have tR := ren_tape A wT wW refR
  obtain ⟨rel,pads⟩ := inverse_context_shadow sh cut vB vV.1 pw ro pa F refN A
  have uR := cert.2 T tp fK moveK W lK (lifted.symm ▸ uw) tR
  exact root_padded_reverse_rank ⟨_,_,_,rel,test,tR⟩ pads uR

#print axioms root_shadow_old_support
#print axioms inverse_sparse_move
#print axioms inverse_context_shadow
#print axioms root_shadow_block_reflect
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
