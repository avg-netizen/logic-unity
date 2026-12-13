import LogicUnity.Lanes.AstraA8.HistoryRootPaddedRank

/-! Canonical padding with a paid aligned source can be
promoted into the native tape. The new actual owner may
be arbitrarily far past the preceding native owner. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {P Q Y : Pat} {g : ℕ→ℕ} {Γ Λ : List ℕ}

/-- Keep all real old placements but choose the next
virtual owner's exact address, independently of the
irrelevant future values of the previous map. -/
def retargetOwner (g : ℕ→ℕ) (n b : ℕ) (x : ℕ) : ℕ :=
  if x≤n then g x else b+(x-(n+1))

theorem retarget_old {n b x : ℕ} (old : x≤n) : retargetOwner g n b x=g x := if_pos old

theorem retarget_next (n b : ℕ) : retargetOwner g n b (n+1)=b := by
  unfold retargetOwner
  rw [if_neg (by omega)]
  simp

theorem retarget_strict {n b : ℕ} (m : StrictMono g) (gap : g n<b) :
    StrictMono (retargetOwner g n b) := by
  intro x y lt
  unfold retargetOwner
  split_ifs with xx yy yy
  · exact m lt
  · have e := m.monotone xx
    omega
  · omega
  · omega

private theorem RoleShadow.terminal_le (h : RoleShadow g P Q) (l : 0<P.length) :
    g P.length≤Q.length := by
  have x := (h.atRow (P.length-1) (by omega)).1
  rw [Nat.sub_add_cancel (by omega)] at x
  exact x

theorem RoleShadow.extend_owner {r s : R} (sh : RoleShadow g P Q)
    (v : Valid P) (eq : s=roleRow (retargetOwner g P.length (Q.length+1)) r) :
    RoleShadow (retargetOwner g P.length (Q.length+1)) (P++[r]) (Q++[s]) := by
  let f := retargetOwner g P.length (Q.length+1)
  have l := v.base_len
  have gLast := sh.terminal_le (by omega)
  refine ⟨retarget_strict sh.mono (by omega),fun x bound=>by
    rw [retarget_old (by omega),sh.fix _ bound],?_⟩
  intro j hj
  by_cases earlier : j<P.length
  · have old := sh.atRow j earlier
    have eqx : f (j+1)=g (j+1) := retarget_old (by omega)
    have cut : g (j+1)-1<Q.length := by
      have nz := sh.mono (show 0<j+1 by omega)
      rw [sh.fix 0 (by decide)] at nz
      have := old.1
      omega
    rw [show retargetOwner g P.length (Q.length+1) (j+1)=g (j+1) from eqx,List.getD_append _ _ _ _ cut,List.getElem_append_left earlier]
    refine ⟨old.1.trans (by simp),old.2.trans ?_⟩
    exact role_eq_of_core (v.rows _ earlier) (fun x hx=>(retarget_old (by omega)).symm)
  have jP : j=P.length := by rw [List.length_append,List.length_singleton] at hj;omega
  subst j
  have eqx : f (P.length+1)=Q.length+1 := retarget_next .. 
  rw [show retargetOwner g P.length (Q.length+1) (P.length+1)=Q.length+1 from eqx,Nat.add_sub_cancel,List.getD_eq_getElem _ _ (by simp),
    List.getElem_append_right le_rfl,List.getElem_append_right le_rfl]
  simpa only [Nat.sub_self,List.getElem_singleton,List.length_append,List.length_singleton,le_refl,true_and] using eq

private theorem RoleShadow.receiver_append {t : R} (h : RoleShadow g P Q) :
    RoleShadow g P (Q++[t]) := by
  refine ⟨h.mono,h.fix,?_⟩
  intro j hj
  have e := h.atRow j hj
  have pos := h.mono (show 0<j+1 by omega)
  rw [h.fix 0 (by decide)] at pos
  rw [List.getD_append _ _ _ _ (by have := e.1;omega)]
  exact ⟨e.1.trans (by simp),e.2⟩

theorem PaddingOnly.extend_owner {r s : R} {Tag : R→Prop}
    (h : PaddingOnly g P Q Tag) :
    PaddingOnly (retargetOwner g P.length (Q.length+1)) (P++[r]) (Q++[s]) Tag := by
  intro j hj unowned
  have small : j<Q.length := by
    by_contra! b
    have endQ : j=Q.length := by rw [List.length_append,List.length_singleton] at hj;omega
    exact unowned (P.length+1) (by omega) (by simp) (by rw [retarget_next,endQ])
  rw [List.getElem_append_left small]
  apply h j small
  intro i i0 iP eq
  exact unowned i i0 (by rw [List.length_append];omega) ((retarget_old iP).trans eq)

private theorem RootPadding.append_root (h : RootPadding g P Q) :
    RootPadding g P (Q++[nodeRow 0 (Q.length+1)]) := by
  intro j hj no
  by_cases old : j<Q.length
  · rw [List.getElem_append_left old]
    exact h j old no
  have endQ : j=Q.length := by rw [List.length_append,List.length_singleton] at hj;omega
  subst j
  simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_singleton]
  exact ⟨_,_,rfl⟩

private theorem node_at {a n : ℕ} (node : a=0 ∨ 3≤a) (lo : 3≤n) (hi : a<n) :
    RowAt n (nodeRow a n) := by
  rcases node with rfl|b
  · refine ⟨?_,by change 3≤5;decide,rfl,rfl,?_⟩
    · change List.Pairwise (·<·) [0,1,2,n,n+1]
      simp
      omega
    change StepAllowed 5 2
    exact .inl (by decide)
  have nz : a≠0 := by omega
  rw [nodeRow,if_neg nz]
  refine ⟨?_,by change 3≤6;decide,rfl,rfl,?_⟩
  · change List.Pairwise (·<·) [0,1,2,a,n,n+1]
    simp
    omega
  change StepAllowed 6 3
  exact .inr (by decide)

private theorem node_extension {a : ℕ} (v : Unbounded.Tape P)
    (node : a=0 ∨ 3≤a) (hi : a≤P.length) :
    Unbounded.Tape (P++[nodeRow a (P.length+1)]) := by
  have l := v.1.base_len
  refine ⟨valid_snoc v.1 (node_at node (by omega) (by omega)),clean_app v.2 ?_⟩
  intro t m
  obtain rfl := List.mem_singleton.mp m
  rcases node with rfl|b
  · exact .inl ⟨_,_,rfl⟩
  exact .inr (.inl ⟨a,P.length+1,P.length+1+1,b,by simp [nodeRow,show a≠0 by omega]⟩)

private theorem node_clear {a : ℕ} (pay : a=0 ∨ 3≤a ∧ a∈Γ) :
    Clear Γ (P.length+1) [nodeRow a (P.length+1)] := by
  rcases pay with rfl|⟨lower,mem⟩
  · intro t hh x hx
    obtain rfl := List.mem_singleton.mp hh
    change x∈[0,1,2,P.length+1,P.length+1+1] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact .inl (by decide) | exact .inr (.inr (.inl (by omega)))
  intro t hh x hx
  obtain rfl := List.mem_singleton.mp hh
  rw [nodeRow,if_neg (by omega)] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact .inl (by decide) | exact .inr (.inl mem) | exact .inr (.inr (.inl (by omega)))

private theorem node_role_retarget {a : ℕ} (h : RoleShadow g P Q) (v : Valid P)
    (t : a=0 ∨ 3≤a) (paid : a≤P.length) :
    roleRow (retargetOwner g P.length (Q.length+1)) (nodeRow a (P.length+1))=
      nodeRow (g a) (Q.length+1) := by
  let f := retargetOwner g P.length (Q.length+1)
  have l := v.base_len
  have fixed : ∀ j≤2, f j=j := by
    intro j small
    change retargetOwner g P.length (Q.length+1) j=j
    rw [retarget_old (by omega),h.fix _ small]
  have next : f (P.length+1)=Q.length+1 := retarget_next ..
  change roleRow f (nodeRow a (P.length+1))=nodeRow (g a) (Q.length+1)
  rcases t with rfl|low
  · rw [h.fix _ (by decide)]
    simp [nodeRow,roleRow,fromEnd,fixed 0 (by decide),fixed 1 (by decide),fixed 2 (by decide),next]
  have le : a≤g a := h.mono.id_le a
  have aEq : f a=g a := retarget_old paid
  have nz : g a≠0 := by omega
  simp [nodeRow,show a≠0 by omega,nz,roleRow,fromEnd,
    fixed 0 (by decide),fixed 1 (by decide),fixed 2 (by decide),next,aEq]

/-- A finite canonical suffix may leave a root unowned,
or add a new paid owner with source either zero or an
already saved actual address. A later caller can use a
newly paid owner. The construction records no bound
on the number of calls or intervening roots. -/
inductive CanonicalTail (Λ : List ℕ) (Q : Pat) : List ℕ → Pat → Prop
  | nil : CanonicalTail Λ Q Λ Q
  | pad {Θ B} : CanonicalTail Λ Q Θ B →
      CanonicalTail Λ Q Θ (B++[nodeRow 0 (B.length+1)])
  | pay {Θ B b} : CanonicalTail Λ Q Θ B → (b=0 ∨ 3≤b ∧ b∈Θ) →
      CanonicalTail Λ Q ((B.length+1)::Θ) (B++[nodeRow b (B.length+1)])

private theorem real_saved_address (u : Unbounded.Real Γ P) {a : ℕ} (m : a∈Γ) :
    3≤a ∧ a≤P.length := by
  induction Γ with
  | nil => simp at m
  | cons b Γ ih =>
    obtain ⟨old,lo,hi,_,_⟩ := Worlds.pushed.mp u
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨lo,hi⟩
    exact ih old m

private theorem paid_node_place {b : ℕ}
    (h : RoleShadow g P Q) (v : Unbounded.Tape P) (w : Unbounded.Tape Q)
    (roots : RootPadding g P Q) (u : Unbounded.Real Γ P)
    (pay : b=0 ∨ 3≤b ∧ b∈Γ.map g) :
    ∃ X f Δ, Unbounded.Tape X ∧ Unbounded.Tape (Q++[nodeRow b (Q.length+1)]) ∧
      Unbounded.Real Δ X ∧ Δ.map f=(Q.length+1)::Γ.map g ∧
      RoleShadow f X (Q++[nodeRow b (Q.length+1)]) ∧ RootPadding f X (Q++[nodeRow b (Q.length+1)]) := by
  have orig : ∃ a, (a=0 ∨ 3≤a ∧ a∈Γ) ∧ g a=b := by
    rcases pay with rfl|⟨_,m⟩
    · exact ⟨0,.inl rfl,h.fix 0 (by decide)⟩
    obtain ⟨a,m,e⟩ := List.mem_map.mp m
    exact ⟨a,.inr ⟨(real_saved_address u m).1,m⟩,e⟩
  obtain ⟨a,tag,rfl⟩ := orig
  have bounds : a≤P.length := by rcases tag with rfl|⟨_,m⟩;exact Nat.zero_le _;exact (real_saved_address u m).2
  have kind : a=0 ∨ 3≤a := tag.imp id And.left
  have recvB : g a≤Q.length := (h.mono.monotone bounds).trans (h.terminal_le (by have := v.1.base_len;omega))
  have recvKind : g a=0 ∨ 3≤g a := by
    rcases kind with rfl|lo
    · exact .inl (h.fix 0 (by decide))
    exact .inr (lo.trans (h.mono.id_le a))
  have newV := node_extension v kind bounds
  have newW := node_extension w recvKind recvB
  let f := retargetOwner g P.length (Q.length+1)
  have cert := Unbounded.simple_row (q:=nodeRow a (P.length+1)) (Or.inl (by
    rcases kind with rfl|lo
    · simp [hd,nodeRow]
    simp [hd,nodeRow,show a≠0 by omega])) (node_clear (P:=P) tag)
  have next := Worlds.Real.cons Unbounded.policy u v.1.base_len cert (by simp) newV
  refine ⟨_,f,_,newV,newW,next,?_,h.extend_owner v.1 (node_role_retarget h v.1 kind bounds).symm,roots.extend_owner⟩
  dsimp only [f]
  rw [List.map_cons,retarget_next,List.map_congr_left (fun _ m=> retarget_old (real_saved_address u m).2)]

/-- Lift a paid canonical suffix into a native Real
world; the remaining receiving gaps are root-only. -/
theorem canonical_tail_lift (h : RoleShadow g P Q) (v : Unbounded.Tape P) (w : Unbounded.Tape Q)
    (roots : RootPadding g P Q) (u : Unbounded.Real Γ P) {Θ : List ℕ}
    (tail : CanonicalTail (Γ.map g) Q Θ Y) :
    ∃ X f Δ, Unbounded.Tape X ∧ Unbounded.Tape Y ∧ Unbounded.Real Δ X ∧
      Δ.map f=Θ ∧ RoleShadow f X Y ∧ RootPadding f X Y := by
  induction tail with
  | nil => exact ⟨P,g,Γ,v,w,u,rfl,h,roots⟩
  | pad _ ih =>
    obtain ⟨X,f,Δ,x,b,cert,eq,sh,pads⟩ := ih
    exact ⟨X,f,Δ,x,node_extension b (.inl rfl) (Nat.zero_le _),cert,eq,sh.receiver_append,pads.append_root⟩
  | pay _ pay ih =>
    obtain ⟨X,f,Δ,x,b,cert,eq,sh,pads⟩ := ih
    rw [←eq] at pay ⊢
    exact paid_node_place sh x b pads cert pay

/-- The rank assertion includes every future raw call. -/
theorem canonical_tail_rank (h : RoleShadow g P Q) (v : Unbounded.Tape P) (w : Unbounded.Tape Q)
    (roots : RootPadding g P Q) (u : Unbounded.Real Γ P) {Θ : List ℕ}
    (tail : CanonicalTail (Γ.map g) Q Θ Y) : A Y := by
  obtain ⟨X,f,Δ,x,y,cert,_,sh,pads⟩ := canonical_tail_lift h v w roots u tail
  exact root_padded_rank ⟨X,Y,f,sh,x,y⟩ pads (Worlds.Real.base cert).2

/-- Any independently ranked native extension can pay
its matching actual row, even when the old virtual next
owner was unrelated to the receiving terminal. -/
theorem paid_shadow_snoc {r s : R}
    (h : RoleShadow g P Q) (v : Valid P) (roots : RootPadding g P Q)
    (native : Unbounded.Tape (P++[r])) (receiving : Unbounded.Tape (Q++[s]))
    (paid : A (P++[r]))
    (form : s=roleRow (retargetOwner g P.length (Q.length+1)) r) : A (Q++[s]) :=
  root_padded_rank ⟨P++[r],Q++[s],_,h.extend_owner v form,native,receiving⟩ roots.extend_owner paid

#print axioms retarget_strict
#print axioms canonical_tail_lift
#print axioms canonical_tail_rank
#print axioms paid_shadow_snoc
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
