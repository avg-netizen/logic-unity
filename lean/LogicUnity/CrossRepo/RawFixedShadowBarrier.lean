import LogicUnity.CrossRepo.RawAffineProjection

/-! A fixed one-pointer shadow cannot extend the global affine
projection to every actual materialization. The obstruction below is
about simulations in the fully ranked pure word calculus, not a
counterexample to raw rank. -/
namespace LogicUnity.CrossRepo.RawFixedShadowBarrier

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawMacroLeaves RawCallOrder RawLiteralReach
open LogicUnity.CrossRepo.RawPointerWords RawPointerAccessible RawNodeProjection

private abbrev W := RawPointerWords.Word
private abbrev wordStep := RawPointerWords.step
private abbrev wordBlocks := RawPointerWords.blocks

/-- The later copies after the original first suffix. -/
private def extra (a : ℕ) (B : W) : ℕ → W
  | 0 => []
  | k+1 => extra a B k ++ B.map (sh a (B.length*(k+1)))

private theorem blocks_succ (a : ℕ) (B : W) (k : ℕ) :
    wordBlocks a B (k+1) = B ++ extra a B k := by
  induction k with
  | zero =>
    simp only [wordBlocks,RawPointerWords.blocks,extra,Nat.mul_zero,List.nil_append,List.append_nil]
    exact (List.map_congr_left (fun x _ => sh_zero a x)).trans (List.map_id B)
  | succ k ih =>
    rw [show wordBlocks a B (k+1+1) =
        wordBlocks a B (k+1) ++ B.map (sh a (B.length*(k+1))) from rfl,
      ih,extra,List.append_assoc]

private theorem extra_origin {a : ℕ} {B : W} {k x : ℕ} (hx : x ∈ extra a B k) :
    ∃ i, 0 < i ∧ ∃ y ∈ B,x=sh a (B.length*i) y := by
  induction k with
  | zero => simp [extra] at hx
  | succ k ih =>
    rw [extra,List.mem_append] at hx
    rcases hx with before|after
    · exact ih before
    · obtain ⟨y,hy,e⟩ := List.mem_map.mp after
      exact ⟨k+1,by omega,y,hy,e.symm⟩

private theorem word_limit_extra {U : W} {a m : ℕ} (pos : 0<a) :
    wordStep (U++[a]) m =
      some (U++extra a (U.drop (a-3)) (2^(m+1)-1)) := by
  obtain ⟨b,rfl⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
  have eq : 2^(m+1)-1+1=2^(m+1) := by
    have := Nat.one_le_two_pow (n:=m+1)
    omega
  change RawPointerWords.step (U++[b+1]) m = _
  have body := (congrArg (wordBlocks (b+1) (U.drop (b+1-3))) eq.symm).trans
    (blocks_succ (b+1) (U.drop (b+1-3)) (2^(m+1)-1))
  change RawPointerWords.blocks _ _ _ = _ at body
  rw [step_snoc_succ,body,←List.append_assoc,List.take_append_drop]

private theorem allowed_last {U : W} {p : ℕ} (ok : Allowed (U++[p])) :
    p=0 ∨ 3≤p ∧ p < U.length+3 := by
  have h := ok U.length (by simp)
  simpa only [List.getElem_append_right (show U.length≤U.length from le_rfl),
    Nat.sub_self,List.getElem_cons_zero] using h

/-- A low pointer in a newly copied block has to come from an old
entry outside the shifted address interval. -/
private theorem low_extra_external {U : W} {a n x : ℕ}
    (a3 : 3≤a) (fit : a<U.length+3) (low : x<U.length+3)
    (mem : x∈extra a (U.drop (a-3)) n) :
    x<a ∧ x∈U.drop (a-3) := by
  obtain ⟨i,pos,y,yin,e⟩ := extra_origin mem
  have size : (U.drop (a-3)).length = U.length+3-a := by
    rw [List.length_drop]
    omega
  have delta : U.length+3-a ≤ (U.drop (a-3)).length*i := by
    rw [←size]
    exact Nat.le_mul_of_pos_right _ pos
  unfold sh at e
  split at e
  · rename_i h
    exact ⟨e.symm ▸ h,e ▸ yin⟩
  · omega

/-- Pointers to owners 3 and 4 are too small for internal rebasing
to produce. The only open small-size exception copies the root at 3. -/
private theorem small_extra_external {U : W} {a n x : ℕ}
    (ok : Allowed (U++[a])) (pos : 0<a) (small : x=3 ∨ x=4)
    (mem : x∈extra a (U.drop (a-3)) n) :
    x<a ∧ x∈U.drop (a-3) := by
  obtain ⟨a3,fit⟩ := (allowed_last ok).resolve_left pos.ne'
  by_cases low : x<U.length+3
  · exact low_extra_external a3 fit low mem
  · have un : U.length=1 := by omega
    have ea : a=3 := by omega
    rcases U with _|⟨u,U⟩
    · simp at un
    · have empty : U=[] := by cases U <;> simp_all
      subst U
      have r := ok 0 (by simp)
      have z : u=0 := by simp at r; omega
      obtain ⟨_,_,y,hy,e⟩ := extra_origin mem
      have zy : y=0 := by simpa [ea,z] using hy
      subst y
      have sx : x=0 := e.trans (if_pos pos)
      omega

/-- No move can invent a nonzero pointer out of an all-root word. -/
private theorem roots_closed {w X : W} (all : ∀ x∈w,x=0) (go : StepR wordStep X w) :
    ∀ x∈X,x=0 := by
  obtain ⟨m,e⟩ := go
  rcases nil_or_snoc w with rfl|⟨U,p,rfl⟩
  · simp [wordStep,step_nil] at e
  · have p0 := all p (by simp)
    subst p
    change RawPointerWords.step (U++[0]) m=some X at e
    rw [step_snoc_zero] at e
    split at e
    · obtain rfl := Option.some.inj e
      exact fun x hx=>all x (List.mem_append_left _ hx)
    · contradiction

/-- A normalized move is replacement of the final slot by a tail.
Small pointers in that tail must be external and already present
in the donor suffix. -/
private theorem tail_word_move {u t : W} {a : ℕ} (ok : Allowed (u++[a]))
    (go : StepR wordStep t (u++[a])) :
    ∃ y,t=u++y ∧ (a=0 → y=[]) ∧
      (∀ x∈y, x<u.length+3 → x<a ∧ x∈u.drop (a-3)) ∧
      (∀ x∈y, (x=3 ∨ x=4) → x<a ∧ x∈u.drop (a-3)) := by
  obtain ⟨m,run⟩ := go
  by_cases z : a=0
  · subst a
    rw [show wordStep (u++[0]) m = _ from step_snoc_zero u m] at run
    split at run
    · obtain rfl := Option.some.inj run
      exact ⟨[],by simp,fun _=>rfl,by simp,by simp⟩
    · contradiction
  · have pos := Nat.pos_of_ne_zero z
    have h := (allowed_last ok).resolve_left z
    have eq := Option.some.inj (run.symm.trans (word_limit_extra pos))
    exact ⟨_,eq,fun x=>(z x).elim,fun x hx lo=>low_extra_external h.1 h.2 lo hx,
      fun _ hx low=>small_extra_external ok pos low hx⟩

private theorem inherited_small {u t : W} {a x : ℕ} (ok : Allowed (u++[a]))
    (go : StepR wordStep t (u++[a])) (small : x=3 ∨ x=4) (mem : x∈t) : x∈u := by
  obtain ⟨y,rfl,_,_,old⟩ := tail_word_move ok go
  rcases List.mem_append.mp mem with inU|inY
  · exact inU
  · exact List.mem_of_mem_drop (old x inY small).2

private def ProbeInvariant (w : W) : Prop :=
  Allowed w ∧ 4∉w ∧ 3∉w.drop 2

private theorem probe_step_frame {w X : W} (ok : Allowed w)
    (no4 : 4∉w) (no3 : 3∉w.dropLast.drop 2) (go : StepR wordStep X w) :
    ProbeInvariant X := by
  rcases nil_or_snoc w with rfl|⟨u,a,rfl⟩
  · obtain ⟨m,e⟩ := go
    simp [wordStep,step_nil] at e
  · have vx := word_move_valid ok go.choose_spec
    have ban4 (mem : 4∈X) : False :=
      no4 (List.mem_append_left _ (inherited_small ok go (.inr rfl) mem))
    have oldU : 3∉u.drop 2 := by simpa using no3
    obtain ⟨y,rfl,_,_,old⟩ := tail_word_move ok go
    refine ⟨vx,ban4,?_⟩
    have ban3 (inY : 3∈y) : False := by
      obtain ⟨cut,hit⟩ := old 3 inY (.inl rfl)
      have a4 : a≠4 := fun e=> no4 (by simp [e])
      have j : 2≤a-3 := by omega
      exact oldU (List.drop_subset_drop_left u j hit)
    intro mem
    have all : 3∈u.drop 2 ∨ 3∈y := by
      rw [List.drop_append] at mem
      exact (List.mem_append.mp mem).imp_right List.mem_of_mem_drop
    exact all.elim oldU ban3

private theorem probe_step {w X : W} (h : ProbeInvariant w) (go : StepR wordStep X w) :
    ProbeInvariant X :=
  probe_step_frame h.1 h.2.1
    (fun m=>h.2.2 (((List.dropLast_prefix w).drop 2).sublist.subset m)) go

private theorem encoded_word_reach {P S : Pat} (path : Reaches S P) :
    ∀ {u : W}, Allowed u → encode u=S →
      ∃ w, Allowed w ∧ encode w=P ∧ ReflTransGen (StepR wordStep) w u := by
  unfold Reaches at path
  induction path with
  | refl =>
    intro u ok eq
    exact ⟨u,ok,eq,.refl⟩
  | tail _ call ih =>
    intro u ok eq
    obtain ⟨j,run⟩ := call
    rw [←eq,word_move ok j] at run
    obtain ⟨v,t,mid⟩ := Option.map_eq_some_iff.mp run
    obtain ⟨w,good,final,trace⟩ := ih (word_move_valid ok t) mid
    exact ⟨w,good,final,trace.tail ⟨j,t⟩⟩

private theorem word_reach_of_encoded {u v : W} (ok : Allowed u) (ov : Allowed v)
    (path : Reaches (encode u) (encode v)) : ReflTransGen (StepR wordStep) v u := by
  obtain ⟨w,good,eq,trace⟩ := encoded_word_reach path ok rfl
  have same := congrArg decode eq
  rw [decode_encode good,decode_encode ov] at same
  exact same ▸ trace

private theorem word_inv_on_path {u v : W} {I : W → Prop}
    (go : ReflTransGen (StepR wordStep) v u) (baseI : I u)
    (keep : ∀ {s t}, I s → StepR wordStep t s → I t) : I v := by
  induction go with
  | refl => exact baseI
  | tail _ step ih => exact ih (keep baseI step)

/-- The affine probe forces the chosen pointer to be 4. -/
theorem pure_forcing_probe {p : ℕ} (hp : p=0 ∨ (3≤p ∧ p<7))
    (go : Reaches (encode [0,3,0,0,p]) (encode [0,3,0,0,3,0,0])) : p=4 := by
  by_contra banned
  have start : Allowed [0,3,0,0,p] := by
    have opts : p=0 ∨ p=3 ∨ p=5 ∨ p=6 := by omega
    rcases opts with rfl|rfl|rfl|rfl <;>
      exact encode_valid_iff.1 (valid_iff_syntax.2 (by decide))
  have path := word_reach_of_encoded start (encode_valid_iff.1 (valid_iff_syntax.2 (by decide))) go
  have invStep : ∀ {s t}, (s=[0,3,0,0,p] ∨ ProbeInvariant s) →
      StepR wordStep t s → (t=[0,3,0,0,p] ∨ ProbeInvariant t) := by
    intro s t ih edge
    rcases ih with rfl|inv
    · refine .inr (probe_step_frame start ?_ ?_ edge)
      · simp [Ne.symm banned]
      · change 3∉(([0,3,0,0] : W)++[p]).dropLast.drop 2
        rw [List.dropLast_concat]
        decide
    · exact .inr (probe_step inv edge)
  obtain same|inv := word_inv_on_path path (.inl rfl) invStep
  · have impossible := congrArg List.length same
    simp at impossible
  · exact inv.2.2 (by decide)

private theorem extra_first {a x k : ℕ} {B : W} (xa : x<a)
    (b : [x] <+: B) (positive : 0<k) : [x] <+: extra a B k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change [x] <+: B.map (sh a (B.length*1))
      have h := b.map (sh a (B.length*1))
      simpa only [List.map_cons,List.map_nil,show sh a (B.length*1) x=x from if_pos xa] using h
    | succ k => exact (ih (by omega)).trans (List.prefix_append ..)

private theorem extra_fixed_single {a x k : ℕ} (xa : x<a) :
    ∀ y∈extra a [x] k,y=x := by
  intro y hy
  obtain ⟨i,_,z,m,e⟩ := extra_origin hy
  have zx := List.mem_singleton.mp m
  simpa only [zx,show sh a ([x].length*i) x=x from if_pos xa] using e

private theorem nonzero_word_tail {U t : W} {a : ℕ} (pos : 0<a)
    (go : StepR wordStep t (U++[a])) :
    ∃ k,0<k ∧ t=U++extra a (U.drop (a-3)) k := by
  obtain ⟨m,run⟩ := go
  rw [word_limit_extra pos] at run
  refine ⟨2^(m+1)-1,?_ ,(Option.some.inj run).symm⟩
  rw [Nat.pow_succ]
  have := Nat.one_le_two_pow (n:=m)
  omega

private def keptFrame : W := [0,0,4]

/-- Once the protected root at owner 6 appears, the old pointer at
owner 5 cannot be used by any active cut to generate another 4. The
only cut that could do so is 5, which is absent. -/
private inductive RebindMode : W → Prop
  | roots {w : W} : (∀ x∈w,x=0) → RebindMode w
  | frame : RebindMode keptFrame
  | loaded {w : W} : keptFrame++[4] <+: w → 5∉w → RebindMode w
  | clear {w : W} : keptFrame++[0] <+: w → 5∉w → 4∉w.drop 3 → RebindMode w

private theorem frame_call {t : W} (go : StepR wordStep t keptFrame) : RebindMode t := by
  change StepR wordStep t ([0,0]++[4]) at go
  obtain ⟨k,_,rfl⟩ := nonzero_word_tail (by decide : 0<4) go
  apply RebindMode.roots
  intro x hx
  rcases List.mem_append.mp hx with old|fresh
  · simpa using old
  · exact extra_fixed_single (by decide : 0<4) _ fresh

private theorem cleared_frame_call {t : W} (go : StepR wordStep t (keptFrame++[0])) : RebindMode t := by
  obtain ⟨m,run⟩ := go
  change RawPointerWords.step (keptFrame++[0]) m = some t at run
  rw [step_snoc_zero] at run
  split at run
  · obtain rfl := Option.some.inj run
    exact .frame
  · contradiction

private theorem loaded_frame_call {t : W} (go : StepR wordStep t (keptFrame++[4])) : RebindMode t := by
  obtain ⟨k,k0,rfl⟩ := nonzero_word_tail (by decide : 0<4) go
  apply RebindMode.clear
  · exact (List.prefix_append_right_inj _).2
      (extra_first (by decide : 0<4) (by decide : [0] <+: keptFrame.drop (4-3)) k0)
  · intro hit
    rcases List.mem_append.mp hit with old|fresh
    · exact (by decide : 5∉keptFrame) old
    · have h := low_extra_external (by decide : 3≤4) (by decide : 4<keptFrame.length+3)
        (by decide : 5<keptFrame.length+3) fresh
      omega
  · rw [List.drop_append_of_le_length (by decide : keptFrame.length≤3)]
    intro fresh
    have h := low_extra_external (by decide : 3≤4) (by decide : 4<keptFrame.length+3)
      (by decide : 4<keptFrame.length+3) (by simpa [keptFrame] using fresh)
    omega

private theorem exact_frame_end {u : W} {a b : ℕ} (before : keptFrame++[b] <+: u++[a])
    (short : u.length<4) : u=keptFrame ∧ a=b := by
  have len := before.length_le
  have eq : keptFrame++[b]=u++[a] := before.eq_of_length (by
    simp only [List.length_append,List.length_singleton] at len ⊢
    have : keptFrame.length=3 := rfl
    omega)
  exact ⟨by simpa only [List.dropLast_concat] using (congrArg List.dropLast eq).symm,
    by simpa only [List.getLast?_concat,Option.some.injEq] using (congrArg List.getLast? eq).symm⟩

private theorem extension_without_five {u y : W} {a : ℕ}
    (strong : ∀ x∈y,x<u.length+3 → x<a ∧ x∈u.drop (a-3))
    (room : 4≤u.length) (no : 5∉u++[a]) : 5∉u++y := by
  intro mem
  rcases List.mem_append.mp mem with old|fresh
  · exact no (List.mem_append_left _ old)
  · exact no (List.mem_append_left _ (List.mem_of_mem_drop (strong 5 fresh (by omega)).2))

private theorem rebind_mode_step {w t : W} (ok : Allowed w) (inv : RebindMode w)
    (go : StepR wordStep t w) : RebindMode t := by
  cases inv with
  | roots all => exact .roots (roots_closed all go)
  | frame => exact frame_call go
  | loaded pre five =>
    rcases nil_or_snoc w with rfl|⟨u,a,rfl⟩
    · have := pre.length_le
      simp [keptFrame] at this
    by_cases room : 4≤u.length
    · obtain ⟨y,rfl,_,strong,_⟩ := tail_word_move ok go
      have inU := List.prefix_of_prefix_length_le pre (List.prefix_append u [a])
        (by simpa [keptFrame] using room)
      exact .loaded (inU.trans (List.prefix_append ..)) (extension_without_five strong room five)
    · obtain ⟨rfl,rfl⟩ := exact_frame_end pre (by omega)
      exact loaded_frame_call go
  | clear pre five four =>
    rcases nil_or_snoc w with rfl|⟨u,a,rfl⟩
    · have := pre.length_le
      simp [keptFrame] at this
    by_cases room : 4≤u.length
    · obtain ⟨y,rfl,_,strong,_⟩ := tail_word_move ok go
      have inU := List.prefix_of_prefix_length_le pre (List.prefix_append u [a])
        (by simpa [keptFrame] using room)
      refine .clear (inU.trans (List.prefix_append ..)) (extension_without_five strong room five) ?_
      rw [List.drop_append_of_le_length (by omega : 3≤u.length)]
      intro mem
      rcases List.mem_append.mp mem with old|fresh
      · exact four (((List.prefix_append u [a]).drop 3).sublist.subset old)
      · obtain ⟨cut,read⟩ := strong 4 fresh (by omega)
        have ne : a≠5 := fun a5=>five (by simp [a5])
        have lo : 3≤a-3 := by omega
        have old := List.drop_subset_drop_left u lo read
        exact four (((List.prefix_append u [a]).drop 3).sublist.subset old)
    · obtain ⟨rfl,rfl⟩ := exact_frame_end pre (by omega)
      exact cleared_frame_call go

private theorem rebind_first_step {p : ℕ} {t : W} (allow : p=0 ∨ (3≤p ∧ p<6))
    (go : StepR wordStep t (keptFrame++[p])) : RebindMode t := by
  rcases allow with zero|⟨lo,hi⟩
  · exact cleared_frame_call (zero ▸ go)
  · obtain ⟨k,k0,rfl⟩ := nonzero_word_tail (by omega : 0<p) go
    by_cases five : p=5
    · subst p
      refine .loaded ((List.prefix_append_right_inj _).2
        (extra_first (by decide : 4<5) (by decide : [4] <+: keptFrame.drop (5-3)) k0)) ?_
      intro hit
      rcases List.mem_append.mp hit with old|fresh
      · exact (by decide : 5∉keptFrame) old
      · have h := extra_fixed_single (by decide : 4<5) 5 fresh
        omega
    · have head : [0] <+: keptFrame.drop (p-3) := by
        have ex : p=3 ∨ p=4 := by omega
        rcases ex with rfl|rfl <;> decide
      have fifth (x : ℕ) (atX : p≤x) (low : x<6)
          (fresh : x∈extra p (keptFrame.drop (p-3)) k) : False := by
        have h := low_extra_external lo (show p<keptFrame.length+3 from hi) low fresh
        omega
      refine .clear ((List.prefix_append_right_inj _).2 (extra_first (by omega) head k0)) ?_ ?_
      · intro mem
        rcases List.mem_append.mp mem with old|fresh
        · exact (by decide : 5∉keptFrame) old
        · exact fifth 5 (by omega) (by decide) fresh
      · rw [List.drop_append_of_le_length (by decide : keptFrame.length≤3)]
        exact fun m=>fifth 4 (by omega) (by decide) (by simpa [keptFrame] using m)

/-- The rebinding target is unreachable for all scalar choices on
the moving donor and terminal, even via any finite pure path. -/
theorem pure_rebinding_probe {d p : ℕ} (hd : d=0 ∨ d=3 ∨ d=4)
    (hp : p=0 ∨ (3≤p ∧ p<6)) :
    ¬ Reaches (encode [0,0,d,p]) (encode [0,0,d,0,4]) := by
  intro go
  have choices : p=0 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
  have start : Allowed [0,0,d,p] := by
    rcases hd with rfl|rfl|rfl <;> rcases choices with rfl|rfl|rfl|rfl <;>
      exact encode_valid_iff.1 (valid_iff_syntax.2 (by decide))
  have last : Allowed [0,0,d,0,4] := by
    rcases hd with rfl|rfl|rfl <;> exact encode_valid_iff.1 (valid_iff_syntax.2 (by decide))
  have path := word_reach_of_encoded start last go
  by_cases mov : d=4
  · subst d
    have stepI : ∀ {s t : W}, (Allowed s ∧ (s=keptFrame++[p] ∨ RebindMode s)) →
        StepR wordStep t s → Allowed t ∧ (t=keptFrame++[p] ∨ RebindMode t) := by
      intro s t ih e
      refine ⟨word_move_valid ih.1 e.choose_spec,.inr ?_⟩
      rcases ih.2 with rfl|mode
      · exact rebind_first_step hp e
      · exact rebind_mode_step ih.1 mode e
    obtain ⟨_,eq|mode⟩ := word_inv_on_path path ⟨start,.inl rfl⟩ stepI
    · have h := congrArg List.length eq
      simp [keptFrame] at h
    cases mode with
    | roots no => exact (by decide : (4:ℕ)≠0) (no 4 (by decide))
    | loaded pre _ =>
      have cmp := pre.getElem (i:=3) (by decide : 3<(keptFrame++[4]).length)
      contradiction
    | clear _ _ none => exact none (by decide)
  · have stepI : ∀ {s t : W}, (Allowed s ∧ (s=[0,0,d,p] ∨ 4∉s)) →
        StepR wordStep t s → Allowed t ∧ (t=[0,0,d,p] ∨ 4∉t) := by
      intro s t ih e
      refine ⟨word_move_valid ih.1 e.choose_spec,.inr (fun mem=>?_ )⟩
      rcases ih.2 with rfl|none
      · have m := inherited_small (u:=[0,0,d]) ih.1 e (.inr rfl) mem
        exact mov (Eq.symm (by simpa using m))
      · rcases nil_or_snoc s with rfl|⟨u,a,rfl⟩
        · obtain ⟨k,run⟩ := e
          simp [wordStep,step_nil] at run
        · exact none (List.mem_append_left _ (inherited_small ih.1 e (.inr rfl) mem))
    obtain ⟨_,eq|none⟩ := word_inv_on_path path ⟨start,.inl rfl⟩ stepI
    · have h := congrArg List.length eq
      simp at h
    · exact none (by simp)

/-- Context-independent row compilation to one pointer slot, fixing
the base, ordinary roots, and the already-native E pointers. -/
structure FixedOnePointer (f : (Row×ℕ) → (Row×ℕ)) : Prop where
  base_fixed : base.map f=base
  native_fixed : ∀ {p n},3≤n → (p=0 ∨ (3≤p ∧ p<n)) → f (nodeRow p n)=nodeRow p n
  one_slot : ∀ {r n},3≤n → RowAt n r →
    ∃ p,(p=0 ∨ (3≤p ∧ p<n)) ∧ f r=nodeRow p n

private theorem FixedOnePointer.fixes_word {f : (Row×ℕ) → (Row×ℕ)} (h : FixedOnePointer f)
    {w : W} (ok : Allowed w) : (encode w).map f=encode w := by
  unfold encode
  rw [List.map_append,h.base_fixed]
  congr 1
  suffices hMap : (nodes 3 w).map f=(nodes 3 w).map id by simpa using hMap
  apply List.map_congr_left
  intro x mem
  obtain ⟨j,fit,eq⟩ := List.getElem_of_mem mem
  have iw : j<w.length := by simpa only [nodes_len] using fit
  have out := nodes_entry (n:=3) iw
  rw [eq] at out
  rw [out]
  exact h.native_fixed (by omega) (by simpa [Nat.add_comm] using ok j iw)

private def keyRow : Row×ℕ := ([4,7,8],1)
private def forcingInput : Pat := encode [0,3,0,0] ++ [keyRow]
private def forcingOutput : Pat := encode [0,3,0,0,3,0,0]
private def donorRow : Row×ℕ := ([3,5,6],1)
private def triggerRow : Row×ℕ := ([3,4,6,7],1)
private def rebindInput : Pat := encode [0,0] ++ [donorRow,triggerRow]
private def rebindOutput : Pat := encode [0,0] ++ [donorRow,nodeRow 0 6,keyRow]

private theorem stable_append_candidates {A B : Pat} (st : Stable A)
    (h : B.all (fun r=> !(suitable r.1))=true) : Stable (A++B) := by
  intro D r mem suit
  rcases List.mem_append.mp mem with old|new
  · simpa only [List.append_assoc] using st (B++D) r old suit
  · have q := (List.all_eq_true.mp h) r new
    simp [suit] at q

theorem probes_are_literal :
    (Valid forcingInput ∧ Stable forcingInput ∧ case forcingInput=.M ∧ M forcingInput=some forcingOutput) ∧
    (Valid rebindInput ∧ Stable rebindInput ∧ case rebindInput=.M ∧ M rebindInput=some rebindOutput) := by
  have forceOK : Allowed [0,3,0,0] := encode_valid_iff.1 (valid_iff_syntax.2 (by decide))
  have rebOK : Allowed [0,0] := encode_valid_iff.1 (valid_iff_syntax.2 (by decide))
  exact ⟨⟨valid_iff_syntax.2 (by decide),
      stable_append_candidates (pure_stable (encode_valid_iff.2 forceOK) (encode_pure forceOK)) (by decide),
      by decide,by decide⟩,
    ⟨valid_iff_syntax.2 (by decide),
      stable_append_candidates (pure_stable (encode_valid_iff.2 rebOK) (encode_pure rebOK)) (by decide),
      by decide,by decide⟩⟩

/-- Even allowing an arbitrary finite pure computation after each
complete M, no fixed rowwise one-pointer compiler simulates them all. -/
theorem no_fixed_one_pointer_simulates_all_M :
    ¬ ∃ f, FixedOnePointer f ∧
      ∀ P Q, Valid P → Stable P → case P=.M → M P=some Q → Reaches (P.map f) (Q.map f) := by
  rintro ⟨f,compiler,simulate⟩
  obtain ⟨⟨v,s,c,m⟩,⟨v',s',c',m'⟩⟩ := probes_are_literal
  have kTag : RowAt 7 keyRow := v.rows 6 (by decide)
  obtain ⟨p,pOK,kEq⟩ := compiler.one_slot (by decide : 3≤7) kTag
  have fixedStart := compiler.fixes_word (w:=[0,3,0,0])
    (encode_valid_iff.1 (valid_iff_syntax.2 (by decide)))
  have fixedEnd := compiler.fixes_word (w:=[0,3,0,0,3,0,0])
    (encode_valid_iff.1 (valid_iff_syntax.2 (by decide)))
  have source : forcingInput.map f=encode [0,3,0,0,p] := by
    unfold forcingInput
    rw [List.map_append,List.map_singleton,fixedStart,kEq]
    exact (encode_snoc [0,3,0,0] p).symm
  have target : forcingOutput.map f=encode [0,3,0,0,3,0,0] := fixedEnd
  have path := simulate _ _ v s c m
  rw [source,target] at path
  have four := pure_forcing_probe pOK path
  rw [four] at kEq
  have dTag : RowAt 5 donorRow := v'.rows 4 (by decide)
  have tTag : RowAt 6 triggerRow := v'.rows 5 (by decide)
  obtain ⟨d,dOK,dEq⟩ := compiler.one_slot (by decide : 3≤5) dTag
  obtain ⟨a,aOK,aEq⟩ := compiler.one_slot (by decide : 3≤6) tTag
  have rootsFixed := compiler.fixes_word (w:=[0,0])
    (encode_valid_iff.1 (valid_iff_syntax.2 (by decide)))
  have rootSix : f (nodeRow 0 6)=nodeRow 0 6 :=
    compiler.native_fixed (by decide) (.inl rfl)
  have ass : rebindInput.map f=encode [0,0,d,a] := by
    simp only [rebindInput,List.map_append,List.map_cons,List.map_nil,rootsFixed,dEq,aEq]
    rfl
  have out : rebindOutput.map f=encode [0,0,d,0,4] := by
    simp only [rebindOutput,List.map_append,List.map_cons,List.map_nil,rootsFixed,dEq,rootSix,kEq]
    rfl
  have path' := simulate _ _ v' s' c' m'
  rw [ass,out] at path'
  exact pure_rebinding_probe (by omega) aOK path'

private theorem roots_step_length {w t : W} (old : ∀ x∈w,x=0)
    (move : StepR wordStep t w) : t.length≤w.length := by
  obtain ⟨m,run⟩ := move
  rcases nil_or_snoc w with rfl|⟨u,p,rfl⟩
  · simp [wordStep,step_nil] at run
  · have zero := old p (by simp)
    subst p
    change RawPointerWords.step (u++[0]) m=some t at run
    rw [step_snoc_zero] at run
    split at run
    · obtain rfl := Option.some.inj run
      simp
    · contradiction

private theorem roots_03_step {t : W} (move : StepR wordStep t [0,3]) :
    ∀ x∈t,x=0 := by
  obtain ⟨k,_,rfl⟩ := nonzero_word_tail (U:=[0]) (by decide : 0<3) move
  intro x mem
  rcases List.mem_append.mp mem with old|fresh
  · exact List.mem_singleton.mp old
  · exact extra_fixed_single (by decide : 0<3) x fresh

/-- From the only two length-four pure tapes, the first growth
exhausts all nonzero pointers. A second growth is impossible even
when each pure transition is an arbitrary finite literal run. -/
theorem four_words_no_two_growths {B C : Pat} {u : Word}
    (initial : u=[0,0] ∨ u=[0,3])
    (larger : 4<B.length) (again : B.length<C.length)
    (first : Reaches (encode u) B) (second : Reaches B C) : False := by
  have v : Allowed u := by
    rcases initial with rfl|rfl <;> exact encode_valid_iff.1 (valid_iff_syntax.2 (by decide))
  obtain ⟨b,bOK,bEq,bPath⟩ := encoded_word_reach first v rfl
  obtain ⟨c,_,cEq,cPath⟩ := encoded_word_reach second bOK bEq
  let I (w : W) := w=[0,3] ∨ ∀ x∈w,x=0
  have start : I u := by
    rcases initial with rfl|rfl
    · exact .inr (by simp)
    · exact .inl rfl
  have bI := word_inv_on_path bPath start
    (fun h go => by
      rcases h with eq|all
      · exact .inr (roots_03_step (eq ▸ go))
      · exact .inr (roots_closed all go))
  have bRoots : ∀ x∈b,x=0 := by
    rcases bI with rfl|all
    · rw [←bEq,enc_len] at larger
      simp at larger
    · exact all
  let J (w : W) := (∀ x∈w,x=0) ∧ w.length≤b.length
  have jc : J c := word_inv_on_path cPath (show J b from ⟨bRoots,le_rfl⟩)
    (fun h go=>⟨roots_closed h.1 go,(roots_step_length h.1 go).trans h.2⟩)
  rw [←bEq,←cEq,enc_len,enc_len] at again
  exact (Nat.not_lt.mpr jc.2) (Nat.add_lt_add_iff_right.1 again)

end LogicUnity.CrossRepo.RawFixedShadowBarrier

#print axioms LogicUnity.CrossRepo.RawFixedShadowBarrier.pure_forcing_probe
#print axioms LogicUnity.CrossRepo.RawFixedShadowBarrier.pure_rebinding_probe
#print axioms LogicUnity.CrossRepo.RawFixedShadowBarrier.probes_are_literal
#print axioms LogicUnity.CrossRepo.RawFixedShadowBarrier.no_fixed_one_pointer_simulates_all_M

#print axioms LogicUnity.CrossRepo.RawFixedShadowBarrier.four_words_no_two_growths
