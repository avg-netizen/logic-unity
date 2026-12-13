import LogicUnity.Lanes.AstraA8.HistoryPacketPlacement
import LogicUnity.Lanes.AstraA8.HistoryInternalClear

/-! Bound the old sources introduced by a completion. Every nontrivial
new old source is an actual predecessor name from the opened gap. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {C B D : Pat} {r u : R} {T : Row} {i j p : ℕ}

private theorem head_take_append (v : RowAt i r) (L : Row) :
    ((r.1.take r.2)++L).headD 0=r.1.headD 0 := by
  rcases r with ⟨R,k⟩
  have pos : 1≤k := v.step_pos
  have sz : 3≤R.length := v.nontrivial
  cases R with
  | nil => simp at sz
  | cons a R => cases k with
    | zero => omega
    | succ n => rfl

theorem even_face_head (v : RowAt i r) : hd (evenFace r i T j)=hd r := by
  simpa only [hd,evenFace,List.append_assoc] using
    (head_take_append v (T.take (j+1)++(r.1.drop r.2).dropLast++List.range' (i+1) (j+1)))

theorem last_face_head (v : RowAt i r) : hd (lastFace r i T)=hd r := by
  simpa only [hd,lastFace,completedCore,List.append_assoc] using
    (head_take_append v (T++(r.1.drop r.2).dropLast++List.range' (i+1) (T.length+1)))

private theorem even_zero_predecessor (v : RowAt i r) (awake : suitable r.1=true) :
    fromEnd (evenFace r i T 0).1 3=fromEnd r.1 3 := by
  let L := r.1.take r.2++T.take 1
  let S := (r.1.drop r.2).dropLast
  obtain ⟨len,_⟩ := suitable_size v awake
  have hs : S.length=r.2 := by simp only [S,List.length_dropLast,List.length_drop];omega
  have size : 2≤S.length := by have := v.nontrivial;have := suitable_size v awake;omega
  have k : S.length-2<S.length := by omega
  have rK : r.1.length-3<r.1.length := by omega
  change fromEnd (L++S++List.range' (i+1) 1) 3=_
  simp only [List.range',fromEnd,List.length_append,List.length_cons,List.length_nil]
  rw [show L.length+S.length+(1+0)-3=L.length+(S.length-2) by omega,List.append_assoc,
    List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ k,List.getD_eq_getElem _ _ k,List.getD_eq_getElem _ _ rK]
  change (r.1.drop r.2).dropLast[S.length-2]=r.1[r.1.length-3]
  rw [List.getElem_dropLast,List.getElem_drop]
  congr 1
  omega

/-- The source of an actual face can be new below the working cut
only by using one of the names inserted in the completion chain. -/
theorem packet_source_origin (v : RowAt i r) (awake : suitable r.1=true)
    (mf : u∈compBlock r i T) : i≤src u ∨ src u=src r ∨ (3≤hd r ∧ src u∈T) := by
  by_cases empty : T=[]
  · subst T
    rw [no_names v] at mf
    exact .inr (.inl (congrArg src (List.mem_singleton.mp mf)))
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem mf
  have idx : j≤T.length := by rw [comp_block_length] at hj;omega
  by_cases low : hd r<3
  · have eH : hd u=hd r := by
      have m := mf
      rw [comp_faces] at m
      rcases List.mem_append.mp m with ev|last
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ev
        exact even_face_head v
      obtain rfl := List.mem_singleton.mp last
      exact last_face_head v
    rw [src,src,eH,if_pos low,if_pos low]
    by_cases pos : 0<j
    · have b := packet_sibling_edge v awake pos idx
      rw [List.getD_eq_getElem _ _ hj,e] at b
      exact .inl (by omega)
    have j0 : j=0 := by omega
    subst j
    have eq : (compBlock r i T).getD 0 ([],0)=evenFace r i T 0 := by
      have at0 : 0<((List.range T.length).map (evenFace r i T)).length := by
        simpa using List.length_pos_of_ne_nil empty
      rw [comp_faces,List.getD_append _ _ _ _ at0,
        List.getD_eq_getElem _ _ at0,List.getElem_map,List.getElem_range]
    rw [←e,←List.getD_eq_getElem _ _ hj,eq]
    exact .inr (.inl (even_zero_predecessor v awake))
  have hs : src r=gapLo r := by
    rw [src,if_neg low]
    obtain ⟨len,_⟩ := suitable_size v awake
    unfold cutLo fromEnd gapLo
    rw [len,show 2*r.2+1-(r.2+2)=r.2-1 by omega]
  rw [comp_faces] at mf
  rcases List.mem_append.mp mf with even|last
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp even
    have kT := List.mem_range.mp hk
    have step : k<(gapLo r::T).length := by simp;omega
    rw [src,even_face_head v,if_neg low,(even_cuts v awake kT).1,List.getD_eq_getElem _ _ step]
    rcases List.mem_cons.mp (List.getElem_mem step) with first|inside
    · exact .inr (.inl (first.trans hs.symm))
    exact .inr (.inr ⟨by omega,inside⟩)
  obtain rfl := List.mem_singleton.mp last
  have len := List.length_pos_of_ne_nil empty
  rw [src,last_face_head v,if_neg low,(last_cuts v awake len).1]
  refine .inr (.inr ⟨by omega,?_⟩)
  rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast empty]
  exact List.getLast_mem empty

def PacketNameSafe (Γ : List ℕ) (p : ℕ) (r : R) (T : Row) : Prop :=
  ∀ x∈T,3≤x → x<p → x∈Γ ∨ hd r<3 ∧ ∀ k∈Γ,k<x

theorem Clear.packet_if_safe (pos : p ≤ i)
    (old : Clear Γ p [r]) (v : RowAt i r) (awake : suitable r.1=true)
    (safe : PacketNameSafe Γ p r T) : Clear Γ p (compBlock r i T) := by
  let L (x : ℕ) := x∈r.1 ∨ x∈T ∨ i≤x
  have seen := faces_support (L:=L) (fun _ m=>.inl m) (fun _ m=>.inr (.inl m)) (fun _ m=>.inr (.inr m))
  intro t mt x mx
  by_cases small : x≤2
  · exact .inl small
  by_cases big : p≤x
  · exact .inr (.inr (.inl big))
  by_cases saved : x∈Γ
  · exact .inr (.inl saved)
  have oldFree : x∈r.1 → (∀ k∈Γ,k<x) ∧ x≠src r := by
    intro m
    rcases old r (by simp) x m with low|existing|interior|free
    · omega
    · exact (saved existing).elim
    · omega
    exact free
  have below (m : x∈T) : hd r<3 ∧ ∀ k∈Γ,k<x :=
    (safe _ m (by omega) (by omega)).resolve_left saved
  have freely : ∀ k∈Γ,k<x := by
    rcases seen t mt x mx with native|added|new
    · exact (oldFree native).1
    · exact (below added).2
    omega
  refine .inr (.inr (.inr ⟨freely,?_⟩))
  intro e
  rcases packet_source_origin v awake mt with above|equal|⟨high,inserted⟩
  · omega
  · have m : x∈r.1 := (e.trans equal).symm ▸ src_mem v
    exact (oldFree m).2 (e.trans equal)
  exact high.not_gt (below (e.symm ▸ inserted)).1

/-- Every inserted name is subsequently used as a source when the
packet has a high head. The last inserted name is used by the last
face, not by an extra even face. -/
theorem packet_reuses_inserted_source (v : RowAt i r) (awake : suitable r.1=true)
    (high : 3≤hd r) {x : ℕ} (used : x∈T) :
    ∃ u∈compBlock r i T,x∈u.1 ∧ src u=x := by
  obtain ⟨k,hk,eq⟩ := List.getElem_of_mem used
  by_cases more : k+1<T.length
  · let face := evenFace r i T (k+1)
    have m : face∈compBlock r i T := by
      rw [comp_faces]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr more))
    have inTake : x∈T.take (k+1+1) := by
      have kt : k<(T.take (k+1+1)).length := by rw [List.length_take];omega
      rw [←eq,←List.getElem_take (h:=kt)]
      exact List.getElem_mem kt
    refine ⟨face,m,by simp [face,evenFace,List.mem_append,inTake],?_⟩
    have lo := (even_cuts v awake more).1
    change src (evenFace r i T (k+1))=x
    rw [src,even_face_head v,if_neg (by omega),lo,List.getD_cons_succ,List.getD_eq_getElem _ _ hk,eq]
  have final : k=T.length-1 := by omega
  have nonempty : 0<T.length := by omega
  have use : (lastFace r i T)∈compBlock r i T := by
    rw [comp_faces]
    exact List.mem_append_right _ (by simp)
  refine ⟨lastFace r i T,use,by simp [lastFace,completedCore,List.mem_append,used],?_⟩
  rw [src,last_face_head v,if_neg (by omega),(last_cuts v awake nonempty).1,
    List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,←final,List.getElem?_eq_getElem hk,eq]
  rfl

theorem packet_clear_iff (pos : p ≤ i) (old : Clear Γ p [r])
    (v : RowAt i r) (awake : suitable r.1=true) :
    Clear Γ p (compBlock r i T) ↔ PacketNameSafe Γ p r T := by
  refine ⟨?_,Clear.packet_if_safe pos old v awake⟩
  intro done x mx lo outside
  by_cases saved : x∈Γ
  · exact .inl saved
  by_cases low : hd r<3
  · have last : lastFace r i T∈compBlock r i T := by
      rw [comp_faces];exact List.mem_append_right _ (by simp)
    have has : x∈(lastFace r i T).1 := by simp [lastFace,completedCore,List.mem_append,mx]
    rcases done _ last _ has with small|known|within|free
    · omega
    · exact (saved known).elim
    · omega
    exact .inr ⟨low,free.1⟩
  obtain ⟨w,m,h,e⟩ := packet_reuses_inserted_source v awake (by omega) mx
  rcases done w m x h with small|known|within|free
  · omega
  · exact (saved known).elim
  · omega
  exact (free.2 e.symm).elim

theorem Clear.packet_if_inserted_paid (pos : p ≤ i) (old : Clear Γ p [r])
    (v : RowAt i r) (awake : suitable r.1=true)
    (paid : ∀ x∈T,3≤x → x<p → x∈Γ) :
    Clear Γ p (compBlock r i T) :=
  Clear.packet_if_safe pos old v awake (fun x m lo b=>.inl (paid x m lo b))

theorem Clear.shift_above_cut {a d : ℕ} (lo : 3≤p) (ap : p≤a)
    (old : Clear Γ p B) : Clear Γ p (B.map (mapRow (sh a d))) := by
  let F := (Move.shift (show 3≤a by omega) d).total (show 3≤a by omega) (le_rfl (a:=a))
  have eq {x : ℕ} (h : sh a d x<p) : sh a d x=x := by
    unfold sh at h ⊢
    by_cases pre : x<a
    · rw [if_pos pre]
    rw [if_neg pre] at h
    omega
  intro t mt y my
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mt
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  by_cases hi : p≤sh a d x
  · exact .inr (.inr (.inl hi))
  have same := eq (lt_of_not_ge hi)
  rcases old r mr x mx with low|saved|past|free
  · exact .inl (same.symm ▸ low)
  · exact .inr (.inl (same.symm ▸ saved))
  · omega
  refine .inr (.inr (.inr ⟨fun k m=>same.symm ▸ free.1 k m,?_⟩))
  intro e
  have se := F.src r True.intro
  rw [se] at e
  have sf := eq (show sh a d (src r)<p by rw [←e];omega)
  exact free.2 (same.symm.trans (e.trans sf))

theorem Clear.sweep_if_safe (lo : 3≤p) (pos : p ≤ i)
    (row : ∀ j (hj : j<B.length),RowAt (i+j) B[j])
    (plain : Clear Γ p B) (tail : Clear Γ p D)
    (paid : ∀ t∈B,suitable t.1=true → PacketNameSafe Γ p t (names C t)) :
    Clear Γ p (sweep C i B D) := by
  induction B generalizing i with
  | nil => exact tail
  | cons t B ih =>
    have trow : RowAt i t := by
      have h := row 0 (by simp)
      change RowAt (i+0) t at h
      simpa only [Nat.add_zero] using h
    have deeper (k : ℕ) (h : k<B.length) : RowAt (i+1+k) B[k] := by
      have g := row (k+1) (by simp;omega)
      change RowAt (i+(k+1)) B[k] at g
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using g
    have sections : Clear Γ p (sweep C (i+1) B D) := ih (by omega) deeper
      (fun r m=>plain r (List.mem_cons_of_mem _ m)) (fun r m=>paid r (List.mem_cons_of_mem _ m))
    rw [sweep,place]
    by_cases awake : suitable t.1=true
    · rw [if_pos awake,put]
      have here := Clear.packet_if_safe pos
        (fun r m=>plain r (List.mem_cons.mpr (.inl (List.mem_singleton.mp m)))) trow awake (paid _ (by simp) awake)
      have next := Clear.shift_above_cut (d:=(names C t).length) lo (show p ≤ i+1 by omega) sections
      intro r m x mx
      exact (List.mem_append.mp m).elim (fun a=>here r a x mx) (fun b=>next r b x mx)
    rw [if_neg awake]
    intro r m x mx
    exact (List.mem_cons.mp m).elim (fun e=>plain r (List.mem_cons.mpr (.inl e)) x mx)
      (fun b=>sections r b x mx)

/-- Merely changing a packet's placement cannot conceal an old
name defect. This reverse step uses the actual source mapping. -/
theorem Clear.of_mapped_old_fixed (old : Clear Γ p (B.map (mapRow f)))
    (fixed : ∀ x<p,f x=x) (sources : ∀ r∈B,src (mapRow f r)=f (src r)) :
    Clear Γ p B := by
  intro r m x mx
  by_cases inside : p≤x
  · exact .inr (.inr (.inl inside))
  have eq := fixed x (lt_of_not_ge inside)
  have h := old _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem mx)
  rw [eq] at h
  rcases h with low|saved|hi|free
  · exact .inl low
  · exact .inr (.inl saved)
  · contradiction
  refine .inr (.inr (.inr ⟨free.1,?_⟩))
  intro eq'
  apply free.2
  rw [sources _ m,←eq',eq]

/-- Exact demand test for an entire completion sweep above a cut.
Low-head packets may retain a new nonsource only above every old
save; high-head packets must pay each old inserted name. -/
theorem sweep_clear_iff (lo : 3≤p) (pos : p ≤ i)
    (row : ∀ j (hj : j<B.length),RowAt (i+j) B[j])
    (plain : Clear Γ p B) (tail : Clear Γ p D) :
    Clear Γ p (sweep C i B D) ↔
      ∀ t∈B,suitable t.1=true → PacketNameSafe Γ p t (names C t) := by
  refine ⟨?_,Clear.sweep_if_safe lo pos row plain tail⟩
  intro all t m awake
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem m
  subst t
  obtain ⟨L,U,g,d,form,_,mono,fix,shift⟩ :=
    sweep_packet_position (C:=C) (D:=D) (n:=p-1) (i:=i) (by omega) hj awake
  have after : 3 ≤ i+j := by omega
  let F : Ren (i+j-1) (i+j-1+d) (fun _=>True) g :=
    ⟨(by omega),(by omega),(by simp),(by intro x h;exact fix _ (by omega)),
      (by simp),(by intro x hi;rw [shift _ (by omega)];omega),
      (fun _ _ h=>mono h)⟩
  have mapped : Clear Γ p ((compBlock B[j] (i+j) (names C B[j])).map (mapRow g)) := by
    rw [form] at all
    intro t m x mx
    exact all t (List.mem_append_left _ (List.mem_append_right _ m)) x mx
  have baseClear : Clear Γ p [B[j]] :=
    fun t m=>plain t ((List.mem_singleton.mp m).symm ▸ List.getElem_mem hj)
  have native := Clear.of_mapped_old_fixed mapped (fun x lt=>fix x (by omega)) (fun r _=>F.src r True.intro)
  exact (packet_clear_iff (by omega) baseClear (row _ hj) awake).mp native

theorem Clear.sweep_if_inserted_paid (lo : 3≤p) (pos : p ≤ i)
    (row : ∀ j (hj : j<B.length),RowAt (i+j) B[j])
    (plain : Clear Γ p B) (tail : Clear Γ p D)
    (paid : ∀ t∈B,suitable t.1=true → ∀ x∈names C t,3≤x → x<p → x∈Γ) :
    Clear Γ p (sweep C i B D) :=
  Clear.sweep_if_safe lo pos row plain tail (fun t m awake x mx l h=>.inl (paid t m awake x mx l h))

def HasSource (x : ℕ) (B : Pat) : Prop := ∃ t∈B,src t=x

theorem has_source_append {x : ℕ} {A B : Pat} :
    HasSource x (A++B) ↔ HasSource x A ∨ HasSource x B := by
  simp only [HasSource,List.mem_append]
  first | aesop

theorem has_source_cons {x : ℕ} {t : R} {B : Pat} :
    HasSource x (t::B) ↔ src t=x ∨ HasSource x B := by
  rw [←List.singleton_append,has_source_append]
  simp [HasSource]

theorem packet_retains_source (v : RowAt i r) (awake : suitable r.1=true) :
    HasSource (src r) (compBlock r i T) := by
  by_cases empty : T=[]
  · subst T
    rw [no_names v]
    exact ⟨r,by simp,rfl⟩
  have nonempty := List.length_pos_of_ne_nil empty
  have member : evenFace r i T 0∈compBlock r i T := by
    rw [comp_faces]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr nonempty))
  refine ⟨_,member,?_⟩
  have eqHead := even_face_head (T:=T) (j:=0) v
  rw [src,src,eqHead]
  by_cases low : hd r<3
  · rw [if_pos low,if_pos low,even_zero_predecessor v awake]
  rw [if_neg low,if_neg low,(even_cuts v awake nonempty).1]
  obtain ⟨len,_⟩ := suitable_size v awake
  simp only [List.getD_cons_zero,cutLo,fromEnd,gapLo,len]
  congr 1
  omega

theorem packet_old_source_iff {x : ℕ} (lt : x < i) (v : RowAt i r) (awake : suitable r.1=true) :
    HasSource x (compBlock r i T) ↔ src r=x ∨ (3≤hd r ∧ x∈T) := by
  constructor
  · rintro ⟨t,m,e⟩
    rcases packet_source_origin v awake m with hi|eq|⟨hd,mem⟩
    · omega
    · exact .inl (eq.symm.trans e)
    exact .inr ⟨hd,e ▸ mem⟩
  rintro (eq|⟨high,mem⟩)
  · exact eq ▸ packet_retains_source v awake
  obtain ⟨u,place,_,source⟩ := packet_reuses_inserted_source v awake high mem
  exact ⟨u,place,source⟩

theorem shifted_old_source_iff {x a d : ℕ} (lo : 3≤a) (old : x < a) :
    HasSource x (B.map (mapRow (sh a d))) ↔ HasSource x B := by
  let F := (Move.shift lo d).total lo (le_rfl (a:=a))
  constructor
  · rintro ⟨t,mt,e⟩
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp mt
    rw [F.src _ True.intro,sh] at e
    split at e
    · exact ⟨r,m,e⟩
    omega
  rintro ⟨r,m,e⟩
  exact ⟨_,List.mem_map_of_mem m,by rw [F.src _ True.intro,e,sh,if_pos old]⟩

/-- Exact old-source set of an arbitrary sweep: the ordinary rows plus
the inserted sources of high-head packets. Later affine placements
cannot create or remove any of these old sources. -/
theorem sweep_old_source_iff {x : ℕ} (lo : 3 ≤ i) (prior : x < i)
    (row : ∀ j (hj : j<B.length), RowAt (i+j) B[j]) :
    HasSource x (sweep C i B D) ↔ HasSource x (B++D) ∨
      ∃ t∈B, suitable t.1=true ∧ 3≤hd t ∧ x∈names C t := by
  induction B generalizing i with
  | nil => simp [sweep]
  | cons t B ih =>
    have trow : RowAt i t := by
      have h := row 0 (by simp)
      change RowAt (i+0) t at h
      simpa only [Nat.add_zero] using h
    have deeper (k : ℕ) (h : k<B.length) : RowAt (i+1+k) B[k] := by
      have g := row (k+1) (by simp;omega)
      change RowAt (i+(k+1)) B[k] at g
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using g
    have desc := ih (i:=i+1) (by omega) (by omega) deeper
    rw [sweep,place]
    simp only [List.cons_append,has_source_cons]
    have tail : (∃ u∈t::B, suitable u.1=true ∧ 3≤hd u ∧ x∈names C u) ↔
        (suitable t.1=true ∧ 3≤hd t ∧ x∈names C t) ∨
        (∃ u∈B, suitable u.1=true ∧ 3≤hd u ∧ x∈names C u) := by
      simp only [List.mem_cons]
      constructor
      · rintro ⟨u,rfl|m,h⟩
        · exact .inl h
        exact .inr ⟨u,m,h⟩
      rintro (h|⟨u,m,h⟩)
      · exact ⟨t,.inl rfl,h⟩
      exact ⟨u,.inr m,h⟩
    rw [tail]
    by_cases awake : suitable t.1=true
    · rw [if_pos awake,put,has_source_append,packet_old_source_iff prior trow awake,
        shifted_old_source_iff (by omega) (by omega),desc]
      simp only [awake,true_and]
      constructor
      · rintro ((a|b)|(c|d))
        · exact .inl (.inl a)
        · exact .inr (.inl b)
        · exact .inl (.inr c)
        exact .inr (.inr d)
      rintro ((a|c)|(b|d))
      · exact .inl (.inl a)
      · exact .inr (.inl c)
      · exact .inl (.inr b)
      exact .inr (.inr d)
    rw [if_neg awake,has_source_cons,desc]
    constructor
    · rintro (a|(c|d))
      · exact .inl (.inl a)
      · exact .inl (.inr c)
      exact .inr (.inr d)
    rintro ((a|c)|(b|d))
    · exact .inl a
    · exact .inr (.inl c)
    · exact (awake b.1).elim
    exact .inr (.inr d)

theorem exact_promoted_source_receipt {H O U Z : Pat} {x : ℕ}
    (v : Valid O) (old : Stable H) (lo : 3≤H.length+1) (before : x < H.length+1)
    (cp : copied O=some (H++U)) (step : M O=some (H++Z))
    (noOrdinarySource : ¬HasSource x U) (becameSource : HasSource x Z) :
    ∃ r∈U,suitable r.1=true ∧ 3≤hd r ∧ x∈names (H++U) r := by
  have vU := copied_valid v cp
  have eq := (finish_copy v cp).1
  rw [finish_block vU old,step,Option.some.injEq,List.append_cancel_left_eq] at eq
  have seed (j : ℕ) (hj : j<U.length) : RowAt (H.length+1+j) U[j] := by
    have r := vU.rows (H.length+j) (by rw [List.length_append];omega)
    rw [List.getElem_append_right (by omega)] at r
    simpa only [Nat.add_sub_cancel_left,Nat.add_right_comm] using r
  rw [eq] at becameSource
  exact ((sweep_old_source_iff lo before seed).mp becameSource).resolve_left
    (by simpa using noOrdinarySource)

#print axioms packet_source_origin
#print axioms Clear.sweep_if_inserted_paid
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
