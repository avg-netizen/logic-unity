import LogicUnity.CrossRepo.GeminiMixedSeedPlaces
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed

/-!
# Projection of Mixed charts onto the entire seed

All the rows after the first eight in a legal Mixed tape avoid
indices 5 through 8. This leaves few constraints on a seed chart.
-/

namespace LogicUnity.CrossRepo.CodexMinimaTransfer

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open RealizeTapePointwise RoadMixedMinima RoadMixedLeastSix RoadMixedLeastSeven
open RoadMixedSeedCriterion
open AppDyadicCritical (Leveled)
open BOPath.Above BOPath.Above.Product PointerCover.Stack Mixed.Parse
open RawFrozenSuffixCopy

local notation "seed" => BOGainLimit.gainLimit
variable {a b c d e t s r u p o x y z v w : ℕ}
variable {T L : ℕ → Pat} {F : K → K} {M : Mixed} {P Q U : Pat} {xs ys : List ℕ}

/-! ## The address gap after a seed -/

def Avoids (k : ℕ) (P : Pat) : Prop := ∀ ρ ∈ P, ∀ i ∈ ρ.1, i ≤ 4 ∨ k ≤ i

variable {k : ℕ}

theorem Avoids.mono (h : Avoids o P) (e : k ≤ o) : Avoids k P := by
  intro ρ m i b
  have := h ρ m i b
  omega

theorem Avoids.append (h : Avoids k P) (g : Avoids k Q) : Avoids k (P ++ Q) := by
  intro ρ m
  rcases List.mem_append.mp m with l|l
  · exact h ρ l
  · exact g ρ l

theorem segment_gap (g : Segment T) (high : 9 ≤ o) : Avoids o (T o) := by
  rw [shift_five g (by omega)]
  intro ρ m i k
  obtain ⟨σ,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp k
  unfold sh
  split <;> omega

theorem stream_gap (g : Segment L) (high : 9 ≤ o) (W : Events) (z : List ℕ) :
    Avoids o (stream T L o z W) := by
  induction W generalizing z with
  | nil => simp [stream,Avoids]
  | cons E W ih =>
    rw [stream]
    apply Avoids.append _ (ih _)
    cases E with
    | kid p =>
      have h := segment_gap (g.placed (p.rows T)) high
      intro ρ m i k
      obtain ⟨σ,b,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,l,rfl⟩ := List.mem_map.mp k
      have := h σ b j l
      unfold sh
      split <;> omega
    | link i =>
      intro ρ m j l
      obtain rfl := List.mem_singleton.mp m
      simp [nodeRow,show o ≠ 0 by omega] at l
      omega

/-- Even at the full length of a moving tape's starting position,
the new rows see only its first five addresses and the last one. -/
theorem move_gap {A B : Mixed} {n : ℕ} {kids : Fin n → Mixed} {word : RawPointerWords.Word}
    (g : Jumps T F) (ok : (Mixed.move A B n kids word).legal) :
    ∃ U, (Mixed.move A B n kids word).tape T = A.tape T ++ U ∧
      Linked U ∧ Avoids ((A.tape T).length + 1) U := by
  have L := (mixed_shape g ok).2
  obtain ⟨va,vb,_⟩ := ok
  have Lg : Segment (Diagram.baseStep T (A.rows T) (B.rows T)) :=
    (linked_level (Mixed.exact g A va).block (Mixed.exact g B vb).block g).toSegment
  have h := rows_bound T A
  have low : 9 ≤ slot (A.rows T) := by rw [slot_eq]; omega
  have high : slot (A.rows T) ≤ slot (firstRows T (A.rows T) (B.rows T)) := by
    rw [slot_eq,slot_eq,firstRows,List.length_append]
    omega
  have a := segment_gap Lg low
  have b := (stream_gap (T:=T) Lg (low.trans high) (events kids word) []).mono high
  rw [following_eq,Mixed.Parse.assemble,firstRows,List.append_assoc] at L
  refine ⟨_,?_,(Linked.cat.mp L).2,a.append b⟩
  simp only [Mixed.tape,following_eq,Mixed.Parse.assemble,firstRows,List.append_assoc]

/-- At every supported base, the rows added to the seed omit all
four indices strictly between 4 and 9. -/
theorem mixed_gap (g : Jumps T F) (ok : M.legal) :
    ∃ U, M.tape T = seed ++ U ∧ Linked U ∧ Avoids 9 U := by
  induction M generalizing T F with
  | «seed» => exact ⟨[],by rw [seed_tape,List.append_nil],by simp [Linked],by simp [Avoids]⟩
  | raise p ih => exact ih g.large ok
  | move A B n kids w ih _ _ =>
    obtain ⟨U,k,L,a⟩ := ih g ok.1
    obtain ⟨V,v,R,b⟩ := move_gap g ok
    refine ⟨U ++ V,by rw [v,k,List.append_assoc],Linked.cat.mpr ⟨L,R⟩,
      a.append (b.mono ?_)⟩
    rw [k,List.length_append,show List.length seed = 8 from rfl]
    omega

/-! ## The surviving pins -/

private theorem choices {m : List ℕ} (high : 9 ≤ o) (ord : m.Pairwise (· < ·)) (hi : High m)
    (avoid : ∀ i ∈ m, i ≤ 4 ∨ o ≤ i) :
    let k := m.filter (fun i => i < o+1)
    k.length ≤ 1 ∨ k = [3,4] ∨ k = [3,o] ∨ k = [4,o] ∨ k = [3,4,o] := by
  let k := m.filter (fun i => i < o+1)
  have l : k.Pairwise (· < ·) := ord.filter _
  have val : ∀ i ∈ k, i = 3 ∨ i = 4 ∨ i = o := by
    intro i w
    obtain ⟨s,r⟩ := List.mem_filter.mp w
    have := of_decide_eq_true r
    have := hi i s
    have := avoid i s
    omega
  change k.length ≤ 1 ∨ k = [3,4] ∨ k = [3,o] ∨ k = [4,o] ∨ k = [3,4,o]
  clear_value k
  rcases k with _|⟨i,_|⟨j,_|⟨r,_|⟨u,k⟩⟩⟩⟩
  · simp
  · simp
  · have := val i (by simp)
    have := val j (by simp)
    simp at l ⊢
    omega
  · have := val i (by simp)
    have := val j (by simp)
    have := val r (by simp)
    simp at l ⊢
    omega
  · have := val i (by simp)
    have := val j (by simp)
    have := val r (by simp)
    have := val u (by simp)
    simp at l
    omega

/-- Transport a whole partial row at a single finite level. -/
theorem pass_transport {k N : ℕ} {f : LTerm}
    (h : Pass xs k) (b : ∀ i ∈ xs, i < N)
    (v : ∀ i ∈ xs, actN N f i < N) :
    Pass (xs.map (actN N f)) k := by
  rcases h with rfl|h
  · exact .inl rfl
  have q : ∀ i ∈ xs.map (actN N f), i < N := by
    intro i hi
    obtain ⟨x,l,rfl⟩ := List.mem_map.mp hi
    exact v x l
  obtain ⟨g,⟨l,sg⟩,a⟩ := (witness_at b k).mp h
  refine .inr ((witness_at q k).mpr ⟨.dot f g,⟨by simpa using l,?_⟩,?_⟩)
  · rw [sigN_app,sg,List.getElem_map]
  · intro i m
    rw [List.length_map] at m
    rw [List.getElem_map,List.getElem_map,actN_app,a i m]

/-- Raising a final pin needs no totality hypothesis. -/
theorem pass_raise {k : ℕ} (h : Pass (xs ++ [a]) k)
    (endpt : ∀ x ∈ xs, x < a) (le : a ≤ b) : Pass (xs ++ [b]) k := by
  rcases le.eq_or_lt with rfl|l
  · exact h
  obtain ⟨f,s,t⟩ := finite_pair l (Nat.lt_succ_self b)
  have fix : ∀ i ∈ xs, actN (b+1) f i = i := fun i m => actN_fix (by rw [s]; exact endpt i m)
  have fix' : xs.map (actN (b+1) f) = xs := by
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left fix
  have q := pass_transport (N:=b+1) (f:=f) h (by
    intro i m
    rcases List.mem_append.mp m with m|m
    · have := endpt i m
      omega
    · obtain rfl := List.mem_singleton.mp m
      omega) (by
    intro i m
    rcases List.mem_append.mp m with m|m
    · rw [fix i m]
      have := endpt i m
      omega
    · obtain rfl := List.mem_singleton.mp m
      exact t.trans_lt (Nat.lt_succ_self b))
  rwa [List.map_append,fix',List.map_singleton,t] at q

/-- The link through the fourth and fifth addresses can start one
place later as well. The quad moves d,e to e,t and fixes a,b,c. -/
theorem link_pins {z : ℕ} (h : Admitted seed [a,b,c,d,e,t,s,r,u,p]) (ge : p ≤ z) :
    Pass [a,b,c,d,e] 3 ∧ Pass [a,b,c,d,z] 3 ∧ Pass [a,b,c,e,z] 3 ∧ Pass [a,b,c,d,e,z] 3 := by
  have ord := h.sorted
  simp at ord
  have top : p < p+1 := Nat.lt_succ_self p
  obtain ⟨_,_,_,⟨f,sf,fd,fe,_⟩,_⟩ := gain_words h top
  have A : Pass [a,b,c,d,e,t] 3 := .inr (h.rows ([0,1,2,3,4,5],3) (by decide))
  have B : Pass [a,b,c,d,e] 3 := A.restrict ⟨[t],rfl⟩
  have fa : actN (p+1) f a = a := actN_fix (by omega)
  have fb : actN (p+1) f b = b := actN_fix (by omega)
  have fc : actN (p+1) f c = c := actN_fix (by omega)
  have C := pass_transport (N:=p+1) (f:=f) B (by simp; omega) (by
    intro i m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl <;> omega)
  simp only [List.map_cons,List.map_nil,fa,fb,fc,fd,fe] at C
  exact ⟨B,pass_raise (xs:=[a,b,c,d]) B (by simp; omega) (by omega),
    pass_raise (xs:=[a,b,c,e]) C (by simp; omega) (by omega),
    pass_raise (xs:=[a,b,c,d,e]) A (by simp; omega) (by omega)⟩

/-- The only partial high row which can ask for two images has
pins d,e,p. The longer links are exactly the ones in link_pins. -/
theorem form_pass_cut (h : Admitted seed [a,b,c,d,e,t,s,r,u,p])
    (sorted₀ : ys.Pairwise (· < ·)) (len : ys.length = o+1)
    (pref : [a,b,c,d,e,t,s,r,u,p] <+: ys)
    {ρ : Raw.Row × ℕ} (f : Form ρ) (ord : ρ.1.Pairwise (· < ·))
    (pos : 0 < ρ.2) (avoid : ∀ i ∈ ρ.1, i ≤ 4 ∨ o ≤ i) :
    Pass (pins ys ρ.1) ρ.2 := by
  have sorted := pins_sorted ord sorted₀
  have ord₀ := h.sorted
  simp at ord₀
  have high : 9 ≤ o := by
    have l : 10 ≤ ys.length := pref.length_le
    omega
  have r₀ : read ys 0 = a := (read_prefix pref (by simp : 0 < _)).symm
  have r₁ : read ys 1 = b := (read_prefix pref (by simp : 1 < _)).symm
  have r₂ : read ys 2 = c := (read_prefix pref (by simp : 2 < _)).symm
  have r₃ : read ys 3 = d := (read_prefix pref (by simp : 3 < _)).symm
  have r₄ : read ys 4 = e := (read_prefix pref (by simp : 4 < _)).symm
  have ge : p ≤ read ys o := by
    have r₉ : read ys 9 = p := (read_prefix pref (by simp : 9 < _)).symm
    rcases high.eq_or_lt with e|l
    · rw [←e,r₉]
    · exact (r₉.symm.trans_lt (read_lt sorted₀ l (by omega))).le
  cases f with
  | upper q =>
    rcases choices high ord q.1 avoid with l|l|l|l|l
    · apply Pass.short sorted _ pos
      simp only [pins,len,List.length_map]
      omega
    · exact Pass.short sorted (by simp only [pins,len,l,List.length_map,List.length_cons,List.length_nil]; omega) pos
    · exact Pass.short sorted (by simp only [pins,len,l,List.length_map,List.length_cons,List.length_nil]; omega) pos
    · exact Pass.short sorted (by simp only [pins,len,l,List.length_map,List.length_cons,List.length_nil]; omega) pos
    · by_cases k : ρ.2 = 1
      · have T : Triple d e t := h.rows ([3,4,5,6],1) (by decide) |> fun t0 =>
          (show Pass [d,e,t] 1 from (show Pass [d,e,t,s] 1 from .inr t0).restrict
            ⟨[s],rfl⟩).resolve_left (by simp)
        simp only [pins,len,l,k,List.map_cons,List.map_nil,r₃,r₄]
        exact .inr (T.raise (by omega) (by omega) (by omega))
      · exact Pass.short sorted (by simp only [pins,len,l,List.length_map,List.length_cons,List.length_nil]; omega) pos
  | @link m _ hi =>
    obtain ⟨A,B,C,D⟩ := link_pins h ge
    have pre : [0,1,2].filter (fun i => i < o+1) = [0,1,2] := by
      simp [show 1 ≤ o by omega,show 2 ≤ o by omega]
    have ow := (List.pairwise_append.mp ord).2.1
    rcases choices high ow hi (fun i n => avoid i (List.mem_append_right _ n)) with l|l|l|l|l
    · apply Pass.short sorted _ pos
      simp only [pins,len,List.length_map,List.filter_append,pre,List.length_append]
      change 3 + (m.filter (fun i => i < o+1)).length ≤ 3+1
      omega
    · simp only [pins,len,List.filter_append,pre,l,List.map_append,
        List.map_cons,List.map_nil,r₀,r₁,r₂,r₃,r₄]
      simp only [List.cons_append,List.nil_append]
      exact A
    · simp only [pins,len,List.filter_append,pre,l,List.map_append,
        List.map_cons,List.map_nil,r₀,r₁,r₂,r₃]
      simp only [List.cons_append,List.nil_append]
      exact B
    · simp only [pins,len,List.filter_append,pre,l,List.map_append,
        List.map_cons,List.map_nil,r₀,r₁,r₂,r₄]
      simp only [List.cons_append,List.nil_append]
      exact C
    · simp only [pins,len,List.filter_append,pre,l,List.map_append,
        List.map_cons,List.map_nil,r₀,r₁,r₂,r₃,r₄]
      simp only [List.cons_append,List.nil_append]
      exact D

/-! ## From one seed to all Mixed tapes -/

/-- Any linked extension that skips indices from 5 through the
penultimate address has exactly the original feasible prefixes.
The starting tape may be arbitrarily long. -/
theorem gap_iff (v : Valid (P ++ U)) (vP : Valid P) (q : seed <+: P)
    (f : Linked U) (A : Avoids (P.length+1) U) (l : xs.length = P.length + 2) :
    Project (P ++ U) xs ↔ Admitted P xs := by
  constructor
  · intro g
    exact (finished (P:=P) l).mp ⟨vP,l.le,g.sorted,fun ρ m =>
      g.rows ρ (List.mem_append_left _ m)⟩
  · intro h
    refine ⟨v,by rw [l,List.length_append]; omega,h.sorted,fun ρ m => ?_⟩
    rcases List.mem_append.mp m with n|n
    · exact ((finished (P:=P) l).mpr h).rows ρ n
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    have st : Admitted seed (xs.take 10) :=
      take_admitted h (by rw [gain_limit_shape]; exact factor_block.root.valid) q
    have pr := List.take_prefix 10 xs
    have len : (xs.take 10).length = 10 := st.length
    generalize xs.take 10 = ys at st pr len
    rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨t,_|⟨s,_|⟨r,_|⟨u,_|⟨p,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
    exact form_pass_cut st h.sorted l pr (f _ n) (v.rows i hi).increasing (v.rows i hi).step_pos (A _ n)

/-- The projection test at the seed length is exact for every legal
Mixed tape over every supported base. No totality hypothesis. -/
theorem ten_iff (g : Jumps T F) (ok : M.legal) (l : xs.length = 10) :
    Project (M.tape T) xs ↔ Admitted seed xs := by
  obtain ⟨U,h,f,A⟩ := mixed_gap g ok
  have v := (Mixed.literal g M ok).1
  rw [h] at v ⊢
  exact gap_iff v (by rw [gain_limit_shape]; exact factor_block.root.valid) (List.prefix_refl _) f A l

theorem seed_prefix (T : ℕ → Pat) (M : Mixed) : seed <+: M.tape T := by
  obtain ⟨U,k⟩ := factor_front T M
  rw [Mixed.tape,k,←List.append_assoc,gain_limit_shape]
  exact List.prefix_append ..

theorem restrict_seed (h : Admitted (M.tape T) ys) :
    Admitted seed (ys.take 10) :=
  take_admitted h (by rw [gain_limit_shape]; exact factor_block.root.valid) (seed_prefix T M)

variable (H : Leveled)

include H in
theorem seed_extension (g : Jumps T F) (ok : M.legal) (a : Admitted seed xs) :
    ∃ ys, Admitted (M.tape T) ys ∧ xs <+: ys :=
  ((ten_iff g ok a.length).mpr a).extend H

include H in
theorem project_iff (g : Jumps T F) (ok : M.legal) (l : xs.length ≤ 10) :
    Project (M.tape T) xs ↔ Project seed xs := by
  constructor
  · intro h
    exact h.smaller (by rw [gain_limit_shape]; exact factor_block.root.valid)
      (seed_prefix T M).subset l
  · intro h
    obtain ⟨zs,a,pref⟩ := h.extend H
    obtain ⟨ws,b,q⟩ := seed_extension H g ok a
    exact restrict b (pref.trans q)

include H in
/-- A pointwise least chart on any legal Mixed tape forces a
pointwise least chart on the full seed. -/
theorem least_seed (g : Jumps T F) (ok : M.legal) (h : Least (M.tape T) ys) :
    Least seed (ys.take 10) := by
  refine ⟨restrict_seed h.1,fun xs a => ?_⟩
  obtain ⟨ws,b,pref⟩ := seed_extension H g ok a
  have q := List.prefix_iff_eq_take.mp pref
  have len : xs.length = 10 := a.length
  rw [len] at q
  rw [q]
  exact List.forall₂_take 10 (h.2 ws b)

include H in
/-- The five seed tests are necessary for every such tape.
They suffice for existence on *some* legal source at each base. -/
theorem some_mixed_iff (g : Jumps T F) (G : Greedy v w x y z) :
    (∃ M : Mixed, M.legal ∧ ∃ ys, Least (M.tape T) ys) ↔
      ∀ i, 5 ≤ i → i < 10 → Step seed [0,1,2,4,256,v,w,x,y,z] i := by
  rw [←seed_criterion G]
  constructor
  · rintro ⟨M,ok,ys,h⟩
    exact ⟨_,least_seed H g ok h⟩
  · rintro ⟨ys,h⟩
    exact ⟨.seed,trivial,ys,by rw [seed_tape]; exact h⟩

include H in
theorem parsed_least_seed (g : Jumps T F)
    (decoded : Mixed.Parse.decode (T 5) P = some M) (h : Least P ys) :
    Least seed (ys.take 10) := by
  obtain ⟨ok,rfl⟩ := Mixed.Parse.decoded g.toSegment decoded
  exact least_seed H g ok h

/-! ## Inheritance along the starting position of a move -/

variable {A B : Mixed} {n : ℕ} {kids : Fin n → Mixed} {word : RawPointerWords.Word}

/-- Taking the starting position commutes with the finite projection
test, at every nesting depth and independently of the children. -/
theorem move_iff (g : Jumps T F) (ok : (Mixed.move A B n kids word).legal)
    (len : xs.length = (A.tape T).length + 2) :
    Project ((Mixed.move A B n kids word).tape T) xs ↔ Admitted (A.tape T) xs := by
  obtain ⟨U,h,f,k⟩ := move_gap g ok
  have v := (Mixed.literal g _ ok).1
  rw [h] at v ⊢
  exact gap_iff v (Mixed.literal g A ok.1).1 (seed_prefix T A) f k len

include H in
/-- Failure of leastness on any starting position persists after
every legal move out of it. -/
theorem least_move (g : Jumps T F) (ok : (Mixed.move A B n kids word).legal)
    (h : Least ((Mixed.move A B n kids word).tape T) ys) :
    Least (A.tape T) (ys.take ((A.tape T).length+2)) := by
  obtain ⟨U,k,_⟩ := move_gap g ok
  refine ⟨take_admitted h.1 (Mixed.literal g A ok.1).1 ⟨U,k.symm⟩,fun xs a => ?_⟩
  obtain ⟨ws,b,pref⟩ := ((move_iff g ok a.length).mpr a).extend H
  have q := List.prefix_iff_eq_take.mp pref
  rw [a.length] at q
  rw [q]
  exact List.forall₂_take _ (h.2 ws b)

/-! ## Keeping an arbitrary suffix unchanged -/

variable {zs : List ℕ} {q : ℕ}

/-- Raising only the final coordinate of a finite project, without
a totality hypothesis. -/
theorem project_raise (h : Project P (xs ++ [q])) (e : q ≤ p) :
    Project P (xs ++ [p]) := by
  have s := List.pairwise_append.mp h.sorted
  have old : ∀ i ∈ xs, i < q := fun i m => s.2.2 i m q (by simp)
  refine ⟨h.valid, by simpa using h.length, ?_, fun ρ m => ?_⟩
  · exact List.pairwise_append.mpr ⟨s.1,by simp,fun i n j l =>
      (old i n).trans_le (by obtain rfl := List.mem_singleton.mp l; exact e)⟩
  · have r := h.rows ρ m
    obtain ⟨i,b,k⟩ := List.mem_iff_getElem.mp m
    have O : ρ.1.Pairwise (· < ·) := k ▸ (h.valid.rows i b).increasing
    rw [pins_step O] at r ⊢
    split at r
    · rename_i c
      rw [if_pos c]
      apply pass_raise r _ e
      intro j n
      obtain ⟨a,l,rfl⟩ := List.mem_map.mp n
      have u : a < xs.length := of_decide_eq_true (List.mem_filter.mp l).2
      rw [read_pos u]
      exact old _ (List.getElem_mem _)
    · rename_i c
      rwa [if_neg c]

/-- If the new rows omit the interior coordinates of the original
chart, one may replace that interior by any other admitted one with
the same stem and no larger endpoint. All later pins stay put. -/
theorem gap_replace (A : Avoids (P.length+1) U) (long : 4 < P.length+1)
    (len : xs.length = P.length+1)
    (same : ∀ i ≤ 4, read ys i = read xs i)
    (a : Admitted P (ys ++ [q])) (e : q ≤ p)
    (h : Admitted (P ++ U) (xs ++ p :: zs)) :
    Admitted (P ++ U) (ys ++ p :: zs) := by
  have ly : ys.length = P.length+1 := by
    have l := a.length
    simp at l
    omega
  have b : Admitted P (ys ++ [p]) := (finished (by simp; omega)).mp
    (project_raise ((finished a.length).mpr a) e)
  have s := List.pairwise_append.mp b.sorted
  have t := (List.pairwise_append.mp h.sorted).2.1
  refine ⟨h.valid,?_,?_,fun ρ m => ?_⟩
  · simpa only [List.length_append,len,ly] using h.length
  · apply List.pairwise_append.mpr
    refine ⟨s.1,t,fun i u j l => ?_⟩
    have w : i < p := s.2.2 i u p (by simp)
    rcases List.mem_cons.mp l with rfl|l
    · exact w
    · exact w.trans ((List.pairwise_cons.mp t).1 j l)
  rcases List.mem_append.mp m with n|n
  · have r : ρ.1.map (read (ys ++ p :: zs)) = ρ.1.map (read (ys ++ [p])) := by
      apply List.map_congr_left
      intro i k
      have l := AppMixedSuffix.valid_bounded b.valid _ n _ k
      exact (read_prefix (ys:=ys ++ p :: zs) (xs:=ys ++ [p])
        ⟨zs,by simp⟩ (by simp; omega)).symm
    rw [RealizeTapeRecognition.test,r]
    exact b.rows ρ n
  · have r : ρ.1.map (read (ys ++ p :: zs)) = ρ.1.map (read (xs ++ p :: zs)) := by
      apply List.map_congr_left
      intro i k
      rcases A ρ n i k with e|e
      · rw [←read_prefix (List.prefix_append ys _) (by omega : i < ys.length),
            ←read_prefix (List.prefix_append xs _) (by omega : i < xs.length)]
        exact same i e
      · unfold RealizeTapeRecognition.read
        rw [List.getD_append_right _ _ _ _ (by omega : ys.length ≤ i),
          List.getD_append_right _ _ _ _ (by omega : xs.length ≤ i),ly,len]
    rw [RealizeTapeRecognition.test,r]
    exact h.rows ρ m

/-- A minimal full chart has no strictly smaller interior admissible
at its first five addresses and no larger endpoint. -/
theorem minimal_interior (A : Avoids (P.length+1) U) (long : 4 < P.length+1)
    (len : xs.length = P.length+1)
    (same : ∀ i ≤ 4, read ys i = read xs i)
    (a : Admitted P (ys ++ [q])) (e : q ≤ p) (le : List.Forall₂ (· ≤ ·) ys xs)
    (h : RoadmapFront.MinimalChart (P ++ U) (xs ++ p :: zs)) :
    ys = xs := by
  apply List.append_cancel_right (bs:=p :: zs)
  apply h.2 _ (gap_replace A long len same a e h.1)
  exact List.rel_append le ((pointwise_iff rfl).mpr fun _ _ => le_rfl)

/-! ## Normalizing the first three addresses without moving later ones -/

private theorem link_out (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (et : e < t)
    (Z : Triple a b c) (L : (witness [a,b,c,d,e,t] 3).isSome = true) : Triple d e t := by
  obtain ⟨f,sf,fa,fb⟩ := (triple_iff (N:=t+1) (by omega) (by omega) (by omega)).mp Z
  obtain ⟨g,_,l⟩ := (witness_at (N:=t+1) (by simp; omega) _).mp L
  have ga : actN (t+1) g a = d := l 0 (by simp)
  have gb : actN (t+1) g b = e := l 1 (by simp)
  have gc : actN (t+1) g c = t := l 2 (by simp)
  refine (triple_iff (N:=t+1) (by omega) (by omega) (by omega)).mpr
    ⟨.dot g f,by rw [sigN_app,sf,ga],?_,?_⟩
  · have q := actN_app (t+1) g f a
    rwa [ga,fa,gb] at q
  · have q := actN_app (t+1) g f b
    rwa [gb,fb,gc] at q

/-- All linked tapes admit the same normalization. Each high row
is unchanged. In a link, transport the old base triple and apply
the exact link test at 0,1,2 to the resulting triple. -/
theorem linked_replace (L : Linked U)
    (h : Admitted (stem ++ U) (a::b::c::d::e::zs)) :
    Admitted (stem ++ U) (0::1::2::d::e::zs) ↔ Triple 2 d e := by
  have st : Admitted stem [a,b,c,d,e] :=
    take_admitted h stem_valid (List.prefix_append _ _)
  constructor
  · intro m
    have st' : Admitted stem [0,1,2,d,e] :=
      take_admitted m stem_valid (List.prefix_append _ _)
    exact stem_triple st'
  intro T
  have D := (stem_lower st).2.2.1
  have B := stem_base_iff.mpr ⟨D,T⟩
  have ord := h.sorted
  simp only [List.pairwise_cons,List.forall_mem_cons] at ord
  have sorted : (0::1::2::d::e::zs).Pairwise (· < ·) := by
    simp only [List.pairwise_cons,List.forall_mem_cons]
    have o : ∀ i ∈ zs, d < i := ord.2.2.2.1.2
    have q : ∀ i ∈ zs, 2 < i := fun i m => lt_trans (by omega) (o i m)
    have w : ∀ i ∈ zs, 1 < i := fun i m => lt_trans (by omega) (o i m)
    have y : ∀ i ∈ zs, 0 < i := fun i m => lt_trans (by omega) (o i m)
    refine ⟨⟨by decide, by decide, by omega, by omega, y⟩,
      ⟨by decide, by omega, by omega, w⟩,⟨by omega, by omega, q⟩,?_⟩
    exact ord.2.2.2
  let old := a::b::c::d::e::zs
  let new := 0::1::2::d::e::zs
  have keep : ∀ i, 3 ≤ i → read new i = read old i := by
    intro i m
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le m
    rw [Nat.add_comm]
    rfl
  refine ⟨h.valid,h.length,sorted,fun ρ m => ?_⟩
  rcases List.mem_append.mp m with r|r
  · have eq : ρ.1.map (read new) = ρ.1.map (read [0,1,2,d,e]) := by
      refine List.map_congr_left fun i u =>
        (read_prefix (ys:=new) (xs:=[0,1,2,d,e]) ⟨zs,rfl⟩ ?_).symm
      have b : i ≤ 4 := AppMixedSuffix.valid_bounded B.valid _ r _ u
      exact Nat.lt_succ_of_le b
    change (witness (ρ.1.map (read new)) ρ.2).isSome = true
    rw [eq]
    exact B.rows ρ r
  have l := h.rows ρ m
  have O : ρ.1.Pairwise (· < ·) := by
    obtain ⟨i,u,rfl⟩ := List.mem_iff_getElem.mp m
    exact (h.valid.rows i u).increasing
  cases L ρ r with
  | upper k =>
    have eq : ρ.1.map (read new) = ρ.1.map (read old) :=
      List.map_congr_left fun i u => keep i (k.1 _ u)
    change (witness (ρ.1.map (read new)) ρ.2).isSome = true
    rw [eq]
    exact l
  | @link row size hi =>
    rcases row with _|⟨i,_|⟨j,_|⟨k,_|⟨_,_⟩⟩⟩⟩ <;> simp at size
    have w : 3 ≤ i := hi i (by simp)
    have top : k < old.length := by
      have bk := AppMixedSuffix.valid_bounded h.valid _ m k (by simp)
      change k < (a::b::c::d::e::zs).length
      rw [h.length]
      exact Nat.lt_succ_of_le bk
    simp at O
    have ij := read_lt h.sorted (by omega : i < j) (by change j < old.length; omega)
    have jk := read_lt h.sorted (by omega : j < k) top
    have di : d ≤ read old i := by
      rcases w.eq_or_lt with rfl|lt
      · exact le_rfl
      · exact (read_lt h.sorted lt (by change i < old.length; omega)).le
    have ci : c < read old i := lt_of_lt_of_le (by omega : c < d) di
    have G : Triple (read old i) (read old j) (read old k) :=
      link_out (by omega : a < b) (by omega : b < c) ci ij jk
        (st.rows ([0,1,2],1) (by decide)) l
    change (witness [0,1,2,read new i,read new j,read new k] 3).isSome = true
    rw [keep i w,keep j (by omega),keep k (by omega)]
    exact ((link_three (by omega : 2 < read old i) ij jk).mpr G).resolve_left (by simp)

/-- In a minimal chart the first three addresses are canonical,
or the single triple needed to normalize the rest is missing. -/
theorem minimal_alternative (L : Linked U)
    (h : RoadmapFront.MinimalChart (stem ++ U) (a::b::c::d::e::zs)) :
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ ¬ Triple 2 d e := by
  by_cases T : Triple 2 d e
  · left
    have st : Admitted stem [a,b,c,d,e] :=
      take_admitted h.1 stem_valid (List.prefix_append _ _)
    obtain ⟨b1,c2,_⟩ := stem_lower st
    have eq := h.2 _ ((linked_replace L h.1).mpr T)
      (.cons (Nat.zero_le _) (.cons b1 (.cons c2 ((pointwise_iff rfl).mpr fun _ _ => le_rfl))))
    simp at eq
    omega
  · exact .inr T

/-! ## Minimal charts and cofinality -/

open RoadmapFront RawPointerWords BOPath.Above.Words

include H in
/-- A chart on a prefix which is minimal for the product order lifts
to a minimal chart. The argument only needs exact projection. -/
theorem front_lift (v : Valid P) (s : P <+: Q)
    (real : ∀ ys, Admitted P ys → Project Q ys)
    (m : xs ∈ front H P) :
    ∃ ys ∈ front H Q, ys.take (P.length+2) = xs := by
  have a := (exact_front H).mp m
  obtain ⟨ys,b,pref⟩ := (real xs a.1).extend H
  obtain ⟨d,rfl⟩ := MainBench.exists_tuple b
  have f := MainBench.charts_front Valid (fun _ => True) H b.valid
  obtain ⟨c,le,h⟩ := f.2 d ⟨b.valid,b⟩
  have cm := (f.1 c).mp h
  refine ⟨_,cm,a.2 _ (take_admitted ((exact_front H).mp cm).1 v s) ?_⟩
  have q := List.prefix_iff_eq_take.mp pref
  rw [a.1.length] at q
  rw [q]
  exact List.forall₂_take _ ((MainBench.forall₂_ofFn c d).mpr le)

include H in
/-- Counting distinct charts, the minimum frontier cannot shrink. -/
theorem front_card (v : Valid P) (s : P <+: Q)
    (real : ∀ ys, Admitted P ys → Project Q ys) :
    (front H P).toFinset.card ≤ (front H Q).toFinset.card := by
  refine le_trans (Finset.card_le_card (t :=
    (front H Q).toFinset.image (List.take (P.length+2))) ?_) Finset.card_image_le
  intro xs h
  obtain ⟨y,m,k⟩ := front_lift H v s real (List.mem_toFinset.mp h)
  exact Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr m,k⟩

include H in
theorem front_seed (g : Jumps T F) (ok : M.legal) :
    (front H seed).toFinset.card ≤ (front H (M.tape T)).toFinset.card :=
  front_card H (by rw [gain_limit_shape]; exact factor_block.root.valid) (seed_prefix T M)
    (fun _ h => (ten_iff g ok h.length).mpr h)

include H in
theorem front_move (g : Jumps T F) (ok : (Mixed.move A B n kids word).legal) :
    (front H (A.tape T)).toFinset.card ≤
      (front H ((Mixed.move A B n kids word).tape T)).toFinset.card := by
  obtain ⟨U,h,_⟩ := move_gap g ok
  exact front_card H (Mixed.literal g A ok.1).1 ⟨U,h.symm⟩
    (fun _ a => (move_iff g ok a.length).mpr a)

/-- A move with no children. -/
def extendByTerm (A B : Mixed) : Mixed := .move A B 0 Fin.elim0 []

theorem extend_legal (a : A.legal) (b : B.legal) : (extendByTerm A B).legal :=
  ⟨a,b,fun i => Fin.elim0 i,by simp [Words.lower,Allowed]⟩

theorem extend_rank (g : Jumps T F) (b : B.legal) :
    A.rank F < (extendByTerm A B).rank F ∧ B.rank F ≤ (extendByTerm A B).rank F := by
  have e : (extendByTerm A B).rank F = sectionAfter F (A.rank F) (B.rank F) 0 :=
    Mixed.move_eq (p:=A) (kids:=Fin.elim0) (Mixed.exact g _ b) (fun i => Fin.elim0 i) []
  rw [e]
  have h := (section_tail g.normal g.eps (A.rank F) (B.rank F) _).mp ⟨0,rfl⟩
  exact ⟨h.1,reach_coeff g.normal g.eps h.2⟩

include H in
/-- A failed source forces failures strictly above every legal rank.
The same extension preserves a lower bound on the number of minimal charts. -/
theorem cofinal (g : Jumps T F) (a : A.legal) (b : B.legal) :
    ∃ M : Mixed, M.legal ∧ B.rank F < M.rank F ∧
      ((∃ ys, Least (M.tape T) ys) → ∃ xs, Least (A.tape T) xs) ∧
      (front H (A.tape T)).toFinset.card ≤ (front H (M.tape T)).toFinset.card := by
  have bb := extend_legal b b
  have ok := extend_legal a bb
  refine ⟨extendByTerm A (extendByTerm B B),ok,
    (extend_rank (A:=B) g b).1.trans_le (extend_rank (A:=A) g bb).2,?_,?_⟩
  · rintro ⟨ys,h⟩
    exact ⟨_,least_move H g ok h⟩
  · exact front_move H g ok

/-- At the epsilon base, checking all sufficiently high ranks suffices
for the original `MixedLeast` assertion, with any legal cutoff. -/
theorem mixed_least_tail (g : Jumps epsStep F) (b : B.legal) :
    MainBench.MixedLeast ↔ ∀ _ : Leveled, ∀ M : Mixed, M.legal →
      B.rank F < M.rank F → ∃ xs, Least (M.tape epsStep) xs := by
  rw [MainBench.mixedLeast_iff]
  constructor
  · exact fun h l M ok _ => h l _ ⟨M,ok,rfl⟩ (Mixed.literal g M ok).1
  · rintro h l _ ⟨M,ok,rfl⟩ _
    obtain ⟨N,c,u,k,_⟩ := cofinal l g ok b
    exact k (h l N c u)

include H in
/-- The minimal prefix charts are *exactly* the undominated projections
of minimal full charts. This provides recovery of a smaller finite
frontier from a larger one, with no choice of preferred chart. -/
theorem recover_front (v : Valid P) (s : P <+: Q)
    (real : ∀ ys, Admitted P ys → Project Q ys) :
    xs ∈ front H P ↔
      (∃ ys ∈ front H Q, ys.take (P.length+2) = xs) ∧
      ∀ ys ∈ front H Q, List.Forall₂ (· ≤ ·) (ys.take (P.length+2)) xs →
        ys.take (P.length+2) = xs := by
  constructor
  · intro m
    exact ⟨front_lift H v s real m,fun ys my =>
      ((exact_front H).mp m).2 _ (take_admitted ((exact_front H).mp my).1 v s)⟩
  rintro ⟨⟨ys,my,rfl⟩,minimal⟩
  have a := take_admitted ((exact_front H).mp my).1 v s
  apply (exact_front H).mpr
  refine ⟨a,fun zs c le => ?_⟩
  obtain ⟨ws,b,pref⟩ := (real zs c).extend H
  obtain ⟨d,rfl⟩ := MainBench.exists_tuple b
  have f := MainBench.charts_front Valid (fun _ => True) H b.valid
  obtain ⟨w,below,m⟩ := f.2 d ⟨b.valid,b⟩
  have wm := (f.1 w).mp m
  have ad := take_admitted ((exact_front H).mp wm).1 v s
  have q := List.prefix_iff_eq_take.mp pref
  rw [c.length] at q
  have z := List.forall₂_take (P.length+2) ((MainBench.forall₂_ofFn w d).mpr below)
  rw [←q] at z
  have lt := (pointwise_iff (ad.length.trans c.length.symm)).mp z
  have gt := (pointwise_iff (c.length.trans a.length.symm)).mp le
  have eq := minimal _ wm ((pointwise_iff (ad.length.trans a.length.symm)).mpr fun i h =>
    (lt i h).trans (gt i (h.trans_eq (ad.length.trans c.length.symm))))
  rw [eq] at z
  have back := (pointwise_iff (a.length.trans c.length.symm)).mp z
  refine List.ext_getElem (c.length.trans a.length.symm) fun i h k => ?_
  have r := (gt i h).antisymm (back i k)
  rwa [read_pos h,read_pos k] at r

include H in
theorem bounded_front_tail (g : Jumps T F) (b : B.legal) (bound : ℕ) :
    (∀ M : Mixed, M.legal → (front H (M.tape T)).toFinset.card ≤ bound) ↔
    ∀ M : Mixed, M.legal → B.rank F < M.rank F →
      (front H (M.tape T)).toFinset.card ≤ bound := by
  constructor
  · exact fun h M ok _ => h M ok
  · intro h M ok
    obtain ⟨N,c,u,_,k⟩ := cofinal H g ok b
    exact k.trans (h N c u)

include H in
private theorem front_below (a : Admitted P xs) :
    ∃ ys ∈ front H P, List.Forall₂ (· ≤ ·) ys xs := by
  obtain ⟨d,rfl⟩ := MainBench.exists_tuple a
  have f := MainBench.charts_front Valid (fun _ => True) H a.valid
  obtain ⟨w,below,m⟩ := f.2 d ⟨a.valid,a⟩
  exact ⟨_,(f.1 w).mp m,(MainBench.forall₂_ofFn w d).mpr below⟩

include H in
/-- Fix the first five entries to their minimum. On all the remaining
entries except the endpoint, the minimal charts have exactly the same
projections before and after a move. This even preserves the least cost
at the endpoint for each such projection. -/
theorem front_fixed_iff (v : Valid P) (A : Avoids (P.length+1) U)
    (real : ∀ ys, Admitted P ys → Project (P ++ U) ys)
    (long : 4 < P.length+1) (len : xs.length = P.length+1)
    (min : ∀ ys, Admitted P ys → ∀ i ≤ 4, read xs i ≤ read ys i) :
    (∃ q ≤ p, ∃ zs, xs ++ q :: zs ∈ front H (P ++ U)) ↔
      ∃ q ≤ p, xs ++ [q] ∈ front H P := by
  constructor
  · rintro ⟨q,qp,zs,m⟩
    have h := (exact_front H).mp m
    have a := take_admitted h.1 v (List.prefix_append _ U)
    have eq : P.length+2 = (xs ++ [q]).length := by simp [len]
    rw [eq,show xs ++ q :: zs = (xs ++ [q]) ++ zs by simp,List.take_left] at a
    obtain ⟨ys,b,le⟩ := front_below H a
    have ad := ((exact_front H).mp b).1
    have ly := ad.length
    cases ys using List.reverseRecOn with
    | nil => simp at ly
    | append_singleton ys r =>
      have L : ys.length = P.length+1 := by simp at ly; omega
      have le' := List.forall₂_take (P.length+1) le
      rw [List.take_left' L,List.take_left' len] at le'
      have same : ∀ i ≤ 4, read ys i = read xs i := by
        intro i hi
        have k : i < ys.length := by omega
        refine ((pointwise_iff (L.trans len.symm)).mp le' i k).antisymm ?_
        rw [read_prefix (List.prefix_append ys [r]) k]
        exact min _ ad _ hi
      have rq := (pointwise_iff (ad.length.trans a.length.symm)).mp le (P.length+1)
        (by simp [L])
      unfold RealizeTapeRecognition.read at rq
      rw [List.getD_append_right _ _ _ _ L.le,List.getD_append_right _ _ _ _ len.le,
        L,len,Nat.sub_self] at rq
      change r ≤ q at rq
      have e := minimal_interior A long len same ad rq le' h
      exact ⟨r,rq.trans qp,by rwa [←e]⟩
  · rintro ⟨q,qp,m⟩
    obtain ⟨ys,b,k⟩ := front_lift H v (List.prefix_append _ U) real m
    have l := ((exact_front H).mp m).1.length
    have pref : xs ++ [q] <+: ys := List.prefix_iff_eq_take.mpr (by rw [l,k])
    obtain ⟨zs,rfl⟩ := pref
    exact ⟨q,qp,zs,by simpa using b⟩

include H in
/-- With the canonical stem, all Mixed tapes have the same minimal
first nine entries, even with an upper bound on entry ten. -/
theorem front_nine (g : Jumps T F) (ok : M.legal) (len : xs.length = 9)
    (st : ∀ i ≤ 4, read xs i = read [0,1,2,4,256] i) :
    (∃ q ≤ p, ∃ zs, xs ++ q :: zs ∈ front H (M.tape T)) ↔
      ∃ q ≤ p, xs ++ [q] ∈ front H seed := by
  obtain ⟨U,k,_,A⟩ := mixed_gap g ok
  rw [k]
  apply front_fixed_iff (P:=seed) (U:=U) H (by rw [gain_limit_shape]; exact factor_block.root.valid)
    A _ (by decide) len
  · intro ys a i hi
    rw [st i hi]
    exact RoadMixedSeedCriterion.stem_below a i (by omega)
  · intro ys a
    rw [←k]
    exact (ten_iff g ok a.length).mpr a

/-! ## A one-unit decrease in a single new row -/

/-- Pointwise least among the projected charts at a given length. -/
def MinPrefix (Q : Pat) (xs : List ℕ) : Prop :=
  Project Q xs ∧ ∀ ys, ys.length = xs.length → Project Q ys → List.Forall₂ (· ≤ ·) xs ys

/-- Greediness can be checked by testing just one decrement per place. -/
def Tight (Q : Pat) (xs : List ℕ) : Prop :=
  ∀ i < xs.length, 0 < read xs i →
    ¬ Project Q (xs.take i ++ [read xs i - 1])

/-- A new position follows a greedy prefix. On that prefix
q+1 works, but q fails in a new row with at least two image demands.
A componentwise larger prefix makes q possible, changing a pin in that row. -/
def Drop (P U : Pat) : Prop :=
  ∃ (xs ys : List ℕ) (q : ℕ), P.length+2 ≤ xs.length ∧ ys.length = xs.length ∧
    Tight (P ++ U) xs ∧ List.Forall₂ (· ≤ ·) xs ys ∧ Project (P ++ U) (xs ++ [q+1]) ∧
    Project (P ++ U) (ys ++ [q]) ∧
    ∃ ρ ∈ U, xs.length ∈ ρ.1 ∧ ρ.2 < (pins xs ρ.1).length ∧
      pins xs ρ.1 ≠ pins ys ρ.1 ∧ ¬ Pass (pins xs ρ.1 ++ [q]) ρ.2

include H in
/-- Every least chart is pointwise least on each projected prefix. -/
theorem min_take (h : Least Q xs) (k : ℕ) : MinPrefix Q (xs.take k) := by
  refine ⟨restrict h.1 (List.take_prefix ..),?_⟩
  intro ys l a
  obtain ⟨zs,b,pref⟩ := a.extend H
  have eq := List.prefix_iff_eq_take.mp pref
  rw [l,List.length_take] at eq
  have r := List.forall₂_take (min k xs.length) (h.2 _ b)
  rw [←eq,←List.take_take] at r
  simpa using r

include H in
theorem min_tight (m : MinPrefix Q xs) : Tight Q xs := by
  intro i hi pos p
  obtain ⟨zs,b,e⟩ := p.extend H
  have L := List.length_take_of_le (m.1.length.trans_eq b.length.symm)
  have l := (pointwise_iff L.symm).mp (m.2 _ L (restrict b (List.take_prefix ..))) i hi
  have len := List.length_take_of_le hi.le
  rw [read_prefix (List.take_prefix _ _) (by omega : i < (zs.take xs.length).length),
    ←read_prefix e (by simp [len])] at l
  unfold RealizeTapeRecognition.read at l
  rw [List.getD_append_right _ _ _ _ len.le,len,Nat.sub_self] at l
  change read xs i ≤ read xs i - 1 at l
  omega

/-- A projected prefix below a greedy prefix coincides with it. The
one-unit test rules out the first smaller coordinate by raising it. -/
theorem tight_eq (m : Tight Q xs) (a : Project Q ys)
    (l : ys.length = xs.length) (le : List.Forall₂ (· ≤ ·) ys xs) : ys = xs := by
  have same (i : ℕ) (hi : i < ys.length) : read ys i = read xs i := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      refine ((pointwise_iff l).mp le i hi).eq_or_lt.elim id fun lt => False.elim ?_
      have k : ys.take i = xs.take i := by
        refine List.ext_getElem (by simp [l]) fun j b c => ?_
        have ji : j < i := lt_of_lt_of_le b (List.length_take_le ..)
        have eq := ih j ji (ji.trans hi)
        rwa [←read_prefix (List.take_prefix ..) b,←read_prefix (List.take_prefix ..) c,
          read_pos b,read_pos c] at eq
      have P := a.restrict (List.take_prefix (i+1) ys)
      rw [List.take_succ_eq_append_getElem hi,k,←read_pos hi] at P
      exact m i (hi.trans_eq l) (by omega) (project_raise P (by omega))
  refine List.ext_getElem l fun i p q => ?_
  have := same i p
  rwa [read_pos p,read_pos q] at this

include H in
theorem no_drop (h : Least (P ++ U) xs) : ¬ Drop P U := by
  rintro ⟨a,b,q,_,len,m,_,F,B,ρ,r,i,_,_,bad⟩
  have lt : a.length < xs.length := by
    have t := B.length
    rw [List.length_append,List.length_singleton,len,←h.1.length] at t
    exact t
  have w := min_take H h a.length
  have l := List.length_take_of_le lt.le
  have eq := tight_eq m w.1 l (w.2 _ l.symm (F.restrict (List.prefix_append ..)))
  have L : (b ++ [q]).length = (xs.take (a.length+1)).length := by
    rw [List.length_take_of_le lt,List.length_append,len,List.length_singleton]
  have T := min_take H h (a.length+1)
  have low := (pointwise_iff L.symm).mp (T.2 _ L B) a.length (by rw [List.length_take_of_le lt];omega)
  rw [take_read lt,read_pos lt,RealizeTapeRecognition.read,
    List.getD_append_right _ _ _ _ len.le,len,Nat.sub_self] at low
  change xs[a.length] ≤ q at low
  have a0 := T.1
  rw [List.take_succ_eq_append_getElem lt,eq] at a0
  have mem := List.mem_append_right P r
  have A := (project_raise a0 low).rows ρ mem
  obtain ⟨j,u,k⟩ := List.mem_iff_getElem.mp mem
  have O : ρ.1.Pairwise (· < ·) := k ▸ (B.valid.rows j u).increasing
  rw [pins_step O,if_pos i] at A
  exact bad A

private theorem fail_row (v : Valid P) (big : P.length+2 ≤ xs.length)
    (L : ys.length = xs.length) (m : Project (P ++ U) xs)
    (pair : List.Forall₂ (· ≤ ·) xs ys)
    (B : Project (P ++ U) (ys ++ [q])) (bad : ¬ Project (P ++ U) (xs ++ [q])) :
    ∃ ρ ∈ U, xs.length ∈ ρ.1 ∧ ρ.2 < (pins xs ρ.1).length ∧
      pins xs ρ.1 ≠ pins ys ρ.1 ∧ ¬ Pass (pins xs ρ.1 ++ [q]) ρ.2 := by
  have le := (pointwise_iff L.symm).mp pair
  have sorted : (xs ++ [q]).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨m.sorted,by simp,?_⟩
    intro x a y b
    obtain rfl := List.mem_singleton.mp b
    obtain ⟨j,u,rfl⟩ := List.mem_iff_getElem.mp a
    have t := le j u
    rw [read_pos u,read_pos (u.trans_eq L.symm)] at t
    exact t.trans_lt ((List.pairwise_append.mp B.sorted).2.2 _ (List.getElem_mem _) _ (by simp))
  by_contra none
  apply bad
  refine ⟨B.valid,by simpa [L] using B.length,sorted,?_⟩
  intro ρ r
  obtain ⟨j,u,k⟩ := List.mem_iff_getElem.mp r
  have O : ρ.1.Pairwise (· < ·) := k ▸ (B.valid.rows j u).increasing
  have pos : 0 < ρ.2 := k ▸ (B.valid.rows j u).step_pos
  by_cases hit : xs.length ∈ ρ.1
  · have new : ρ ∈ U := (List.mem_append.mp r).resolve_left fun old =>
      (Nat.not_le_of_gt big) (AppMixedSuffix.valid_bounded v ρ old _ hit)
    by_cases many : ρ.2 < (pins xs ρ.1).length
    · rw [pins_step O,if_pos hit]
      by_cases eq : pins xs ρ.1 = pins ys ρ.1
      · have t := B.rows _ r
        rwa [pins_step O,L,if_pos hit,←eq] at t
      · exact of_not_not fun h => none ⟨ρ,new,hit,many,eq,h⟩
    · apply Pass.short (pins_sorted O sorted) _ pos
      rw [pins_step O,if_pos hit,List.length_append,List.length_singleton]
      omega
  · rw [pins_step O,if_neg hit,List.append_nil]
    exact m.rows _ r

/-- Finite verification of a proposed counterexample. No search
bound on the competing charts is required to check the certificate. -/
def dropCheck (P U : Pat) (xs ys : List ℕ) (q : ℕ) : Bool :=
  decide (P.length+2 ≤ xs.length ∧ ys.length = xs.length ∧
    (∀ i : Fin xs.length, 0 < read xs i →
      localCheck (P ++ U) (xs.take i ++ [read xs i - 1]) ≠ true) ∧
    (∀ i : Fin xs.length, read xs i ≤ read ys i) ∧
    localCheck (P ++ U) (xs ++ [q+1]) = true ∧
    localCheck (P ++ U) (ys ++ [q]) = true ∧
    localCheck (P ++ U) (xs ++ [q]) ≠ true)

theorem drop_iff_check (v : Valid P) :
    Drop P U ↔ ∃ xs ys q, dropCheck P U xs ys q = true := by
  simp only [dropCheck,decide_eq_true_eq,ne_eq,localCheck_iff]
  constructor
  · rintro ⟨xs,ys,q,big,L,m,pair,A,B,ρ,h,i,_,_,bad⟩
    refine ⟨xs,ys,q,big,L,fun i => m i i.isLt,
      fun i => (pointwise_iff L.symm).mp pair _ i.isLt,A,B,?_⟩
    intro alt
    have mem := List.mem_append_right P h
    have t := alt.rows ρ mem
    obtain ⟨j,u,k⟩ := List.mem_iff_getElem.mp mem
    have O : ρ.1.Pairwise (· < ·) := k ▸ (B.valid.rows j u).increasing
    rw [pins_step O,if_pos i] at t
    exact bad t
  · rintro ⟨xs,ys,q,big,L,m,le,A,B,bad⟩
    have pair := (pointwise_iff L.symm).mpr fun i h => le ⟨i,h⟩
    exact ⟨xs,ys,q,big,L,fun i h => m ⟨i,h⟩,pair,A,B,
      fail_row v big L (A.restrict (List.prefix_append ..)) pair B bad⟩

include H in
/-- Absence of a drop lets one keep the pointwise minimum when
extending by exactly one address. -/
theorem min_next (v : Valid P) (none : ¬ Drop P U)
    (big : P.length+2 ≤ xs.length) (lt : xs.length < (P ++ U).length+2)
    (m : MinPrefix (P ++ U) xs) :
    ∃ t, MinPrefix (P ++ U) (xs ++ [t]) := by
  classical
  obtain ⟨N,b⟩ := m.1.next H lt
  have e : ∃ t, Project (P ++ U) (xs ++ [t]) := ⟨N,b _ le_rfl⟩
  obtain ⟨t,T,low⟩ : ∃ t, Project (P ++ U) (xs ++ [t]) ∧
      ∀ u, Project (P ++ U) (xs ++ [u]) → t ≤ u :=
    ⟨Nat.find e,Nat.find_spec e,fun _ => Nat.find_min' e⟩
  refine ⟨t,T,?_⟩
  intro ys l A
  cases ys using List.reverseRecOn with
  | nil => simp at l
  | append_singleton ys u =>
    have L : ys.length = xs.length := by simpa using l
    apply List.rel_append (m.2 _ L (A.restrict (List.prefix_append ..)))
    refine .cons ?_ .nil
    by_contra! k
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have B := project_raise A (show u ≤ q by omega)
    have bad : ¬ Project (P ++ U) (xs ++ [q]) := fun D => (Nat.not_succ_le_self q) (low q D)
    have pair := m.2 _ L (A.restrict (List.prefix_append ..))
    exact none ⟨xs,ys,q,big,L,min_tight H m,pair,T,B,fail_row v big L m.1 pair B bad⟩

include H in
/-- Induction over the new addresses. Each step needs just the
one-unit comparison in the definition of Drop. -/
theorem least_extend (v : Valid P)
    (real : ∀ ys, ys.length = P.length+2 → (Project (P ++ U) ys ↔ Admitted P ys))
    (old : Least P xs) (none : ¬ Drop P U) :
    ∃ ys, Least (P ++ U) ys := by
  have ext (i : ℕ) (l : i ≤ U.length) :
      ∃ ys : List ℕ, ys.length = P.length+2+i ∧ MinPrefix (P ++ U) ys := by
    induction i with
    | zero =>
      refine ⟨xs,old.1.length,(real _ old.1.length).mpr old.1,?_⟩
      exact fun ys len a => old.2 _ ((real _ (len.trans old.1.length)).mp a)
    | succ i ih =>
      obtain ⟨ys,L,m⟩ := ih (by omega)
      obtain ⟨t,T⟩ := min_next H v none (by omega) (by rw [List.length_append];omega) m
      exact ⟨_,by simp [L,Nat.add_assoc],T⟩
  obtain ⟨ys,l,m⟩ := ext U.length le_rfl
  have L : ys.length = (P ++ U).length+2 := by rw [List.length_append];omega
  exact ⟨ys,(finished L).mp m.1,fun zs a =>
    m.2 _ (a.length.trans L.symm) ((finished a.length).mpr a)⟩

include H in
/-- Exact propagation criterion for a single move at any supported base. -/
theorem least_move_iff (g : Jumps T F) (ok : (Mixed.move A B n kids word).legal)
    (eq : (Mixed.move A B n kids word).tape T = A.tape T ++ U) :
    (∃ ys, Least ((Mixed.move A B n kids word).tape T) ys) ↔
      (∃ xs, Least (A.tape T) xs) ∧ ¬ Drop (A.tape T) U := by
  constructor
  · rintro ⟨ys,h⟩
    refine ⟨⟨_,least_move H g ok h⟩,?_⟩
    rw [eq] at h
    exact no_drop H h
  · rintro ⟨⟨xs,h⟩,none⟩
    rw [eq]
    refine least_extend H (Mixed.literal g A ok.1).1 ?_ h none
    intro ys l
    rw [←eq]
    exact move_iff g ok l

/-- Bases reached by any number of raises from the epsilon base. -/
def raised : ℕ → ℕ → Pat
  | 0 => epsStep
  | k+1 => largeRows (raised k)

theorem raised_source (k : ℕ) (ok : M.legal) :
    ∃ N : Mixed, N.legal ∧ N.tape epsStep = M.tape (raised k) := by
  induction k generalizing M with
  | zero => exact ⟨M,ok,rfl⟩
  | succ k ih => exact ih (M:=.raise M) ok

/-- One remaining type of comparison beyond the five seed tests. -/
def NoMoveDrop : Prop :=
  ∀ (k : ℕ) (A B : Mixed) (n : ℕ) (kids : Fin n → Mixed) (word : Word) (U : Pat),
    (Mixed.move A B n kids word).legal →
    (Mixed.move A B n kids word).tape (raised k) = A.tape (raised k) ++ U →
    ¬ Drop (A.tape (raised k)) U

include H in
theorem least_of_no_drop (init : ∃ xs, Least seed xs) (none : NoMoveDrop)
    (k : ℕ) (g : Jumps (raised k) F) (ok : M.legal) :
    ∃ xs, Least (M.tape (raised k)) xs := by
  induction M generalizing k F with
  | «seed» => rwa [seed_tape]
  | raise M ih => exact ih (k+1) g.large ok
  | move A B n kids word ih _ _ =>
    obtain ⟨U,eq,_⟩ := move_gap g ok
    exact (least_move_iff H g ok eq).mpr ⟨ih k g ok.1,none k _ _ _ _ _ U ok eq⟩

/-- Exact decomposition of the original epsilon-base assertion. A
failure beyond the seed must exhibit a drop in a new row of a move.
Conversely such a drop already precludes leastness at that move. -/
theorem mixed_least_iff (g : Jumps epsStep F) :
    MainBench.MixedLeast ↔ ∀ _ : Leveled, ∀ v w x y z, Greedy v w x y z →
      (∀ i, 5 ≤ i → i < 10 → Step seed [0,1,2,4,256,v,w,x,y,z] i) ∧ NoMoveDrop := by
  rw [MainBench.mixedLeast_iff]
  constructor
  · intro all h v w x y z G
    constructor
    · apply (seed_criterion G).mp
      have init := all h _ ⟨.seed,trivial,rfl⟩ (Mixed.literal g .seed trivial).1
      rwa [seed_tape] at init
    · intro k A B n kids word U ok eq
      obtain ⟨N,b,r⟩ := raised_source k ok
      obtain ⟨ys,l⟩ := all h _ ⟨N,b,rfl⟩ (Mixed.literal g _ b).1
      rw [r,eq] at l
      exact no_drop h l
  · rintro tests h _ ⟨M,ok,rfl⟩ _
    obtain ⟨v,w,x,y,z,G⟩ := greedy_exists h
    obtain ⟨init,none⟩ := tests h _ _ _ _ _ G
    exact least_of_no_drop h ((seed_criterion G).mpr init) none 0 g ok

include H in
/-- The same finite check covers the seed and every extension of the
stem by linked rows, without first knowing any greedy values. -/
theorem linked_check (v : Valid (stem ++ U)) (L : Linked U) :
    (∃ xs, Least (stem ++ U) xs) ↔ ∀ xs ys q, dropCheck stem U xs ys q = false := by
  have h : (∃ xs, Least (stem ++ U) xs) ↔ ¬Drop stem U := by
    refine ⟨fun ⟨_,a⟩ => no_drop H a,?_⟩
    exact least_extend H stem_valid (fun _ l => prefix_iff v L l) RoadStem256.stem_least
  rw [h,drop_iff_check stem_valid]
  simp

include H in
theorem seed_checks (G : Greedy v w x y z) :
    (∀ i, 5 ≤ i → i < 10 → Step seed [0,1,2,4,256,v,w,x,y,z] i) ↔
      ∀ xs ys q, dropCheck stem factorRows xs ys q = false := by
  rw [←seed_criterion G,gain_limit_shape]
  exact linked_check H factor_block.root.valid gain_linked

/-- The full epsilon-base assertion as exclusion of explicitly
checkable certificates. There is no claim of a practical search bound. -/
theorem mixed_least_checks (g : Jumps epsStep F) :
    MainBench.MixedLeast ↔ Leveled → ∀ M : Mixed, M.legal →
      ∀ xs ys q, dropCheck stem (M.rows epsStep) xs ys q = false := by
  rw [MainBench.mixedLeast_iff]
  constructor
  · intro all h M ok
    obtain ⟨v,L⟩ := mixed_shape g ok
    exact (linked_check h v L).mp (all h _ ⟨M,ok,rfl⟩ v)
  · rintro checks h _ ⟨M,ok,rfl⟩ _
    obtain ⟨v,L⟩ := mixed_shape g ok
    exact (linked_check h v L).mpr (checks h _ ok)

end LogicUnity.CrossRepo.CodexMinimaTransfer

#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.mixed_gap
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.gap_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.ten_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.project_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.least_seed
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.some_mixed_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.parsed_least_seed
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.move_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.least_move
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.minimal_interior
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.minimal_alternative
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.front_lift
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.front_seed
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.front_move
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.extend_rank
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.cofinal
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.mixed_least_tail
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.recover_front
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.bounded_front_tail
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.front_fixed_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.front_nine
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.no_drop
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.drop_iff_check
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.min_next
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.least_move_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.mixed_least_iff
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.seed_checks
#print axioms LogicUnity.CrossRepo.CodexMinimaTransfer.mixed_least_checks
