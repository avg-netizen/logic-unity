import LogicUnity.CrossRepo.BackwardForestPointer

/-!
# One older-root grammar with genuinely wide raw M copies

A false letter is a child of the root. A true letter is a three-entry
request copying back to the root. Operations on a complete word are
computed using the actual literal rows, not an inferred finite rank.
-/
namespace LogicUnity.CrossRepo.CopyLinkWords

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.SmallPointer
open scoped Ordinal
private abbrev O := Ordinal.{0}

def request (a j : ℕ) : Row × ℕ := ([a,j,j+1],1)

def letter (a j : ℕ) (b : Bool) : Row × ℕ :=
  if b then request a j else nodeRow a j

def rows (a j : ℕ) : List Bool → Pat
  | [] => []
  | b::w => letter a j b :: rows a (j+1) w

def packet (a : ℕ) (w : List Bool) : Pat :=
  nodeRow 0 a :: rows a (a+1) w

theorem rows_length (a j : ℕ) (w : List Bool) : (rows a j w).length=w.length := by
  induction w generalizing j with
  | nil => rfl
  | cons b w ih => simp [rows,ih]

theorem packet_length (a : ℕ) (w : List Bool) : (packet a w).length=w.length+1 := by
  simp [packet,rows_length]

theorem rows_append (a j : ℕ) (w v : List Bool) :
    rows a j (w++v) = rows a j w ++ rows a (j+w.length) v := by
  induction w generalizing j with
  | nil => simp [rows]
  | cons b w ih =>
    simp only [List.cons_append,rows,ih,List.length_cons]
    rw [show j+1+w.length=j+(w.length+1) by omega]

theorem packet_snoc (a : ℕ) (w : List Bool) (b : Bool) :
    packet a (w++[b]) = packet a w ++ [letter a (a+(packet a w).length) b] := by
  simp only [packet,rows_append,List.cons_append,rows,List.length_cons,rows_length]
  rw [show a+1+w.length=a+(w.length+1) by omega]

theorem rows_map {h d : ℕ} (h3 : 3≤h) (a j : ℕ) (hj : h≤j) (w : List Bool) :
    (rows a j w).map (mapRow (sh h d)) = rows (sh h d a) (j+d) w := by
  induction w generalizing j with
  | nil => rfl
  | cons b w ih =>
    simp only [rows,List.map_cons]
    rw [ih (j+1) (by omega)]
    rw [show j+1+d=j+d+1 by omega]
    congr 1
    cases b
    · exact shRow_nodeRow h3 hj
    · simp only [letter,if_true,request,mapRow,List.map_cons,List.map_nil]
      rw [show sh h d j=j+d from if_neg (by omega),
        show sh h d (j+1)=j+d+1 by unfold sh; rw [if_neg (by omega)]; omega]

theorem packet_map {a d : ℕ} (ha : 3≤a) (w : List Bool) :
    (packet a w).map (mapRow (sh a d)) = packet (a+d) w := by
  simp only [packet,List.map_cons,rows_map ha a (a+1) (by omega)]
  have r : mapRow (sh a d) (nodeRow 0 a) = nodeRow 0 (a+d) := by
    change shRow a d (nodeRow 0 a) = _
    rw [shRow_nodeRow ha le_rfl,show sh a d 0=0 from if_pos (by omega)]
  rw [r,show sh a d a=a+d from if_neg (by omega),show a+1+d=a+d+1 by omega]

theorem packet_bound {a : ℕ} (ha : 3≤a) (w : List Bool) :
    ∀ r ∈ packet a w, ∀ x ∈ r.1, x≤a+(packet a w).length := by
  have cb (j : ℕ) (w : List Bool) (aj : a≤j) :
      ∀ r∈rows a j w,∀ x∈r.1,x≤j+w.length := by
    induction w generalizing j with
    | nil => simp [rows]
    | cons b ws ih =>
      intro r hr x hx
      simp only [rows,List.mem_cons] at hr
      rcases hr with rfl | mem
      · cases b <;> simp [letter,request,nodeRow,show a≠0 by omega] at hx <;>
          simp only [List.length_cons] <;> omega
      · have e := ih (j+1) (by omega) r mem x hx
        simp only [List.length_cons]
        omega
  intro r hr x hx
  simp only [packet,List.mem_cons] at hr
  rcases hr with rfl | hr
  · simp [nodeRow] at hx
    rw [packet_length]
    omega
  · have e := cb (a+1) w (by omega) r hr x hx
    rw [packet_length]
    omega

private theorem rows_unsuitable {a j : ℕ} (ha : 0<a) (w : List Bool) :
    ∀ r ∈ rows a j w, suitable r.1 = false := by
  induction w generalizing j with
  | nil => simp [rows]
  | cons b w ih =>
    intro r hr
    simp only [rows,List.mem_cons] at hr
    rcases hr with rfl | mem
    · cases b <;> simp [letter,nodeRow,request,ha.ne',suitable]
    · exact ih (j:=j+1) r mem

theorem packet_stable {P : Pat} (basePref : base <+: P) (hs : Stable P)
    (a : ℕ) (ha : 0<a) (w : List Bool) : Stable (P++packet a w) := by
  intro tail r mem suit
  rcases List.mem_append.mp mem with onlyP | inside
  · simpa only [List.append_assoc] using hs (packet a w++tail) r onlyP suit
  · simp only [packet,List.mem_cons] at inside
    rcases inside with rfl | inside
    · apply triv_root
      obtain ⟨R,rfl⟩ := basePref
      simp only [List.append_assoc]
      rw [List.getD_append _ _ _ _ (by decide : 1 < base.length)]
      rfl
    · rw [rows_unsuitable ha w r inside] at suit
      contradiction

noncomputable def value (w : List Bool) : O :=
  w.foldl (fun x b => x*(if b then 2 else ω)) 1

theorem value_snoc (w : List Bool) (b : Bool) :
    value (w++[b]) = value w*(if b then 2 else ω) := by
  simp [value,List.foldl_append]


/-- The three-address request copies the entire preceding packet,
and the old and newly copied root completions are trivial. -/
theorem request_step {P : Pat} (basePref : base <+: P) (hs : Stable P)
    (w : List Bool) :
    let a := P.length+1
    let B := packet a w
    let j := a+B.length
    Raw.case ((P++B)++[request a j]) = .M ∧
    M ((P++B)++[request a j]) = some ((P++B)++packet j w) := by
  let a := P.length+1
  let B := packet a w
  let j := a+B.length
  have hP : 2 ≤ P.length := basePref.length_le
  have h3 : 3≤a := by dsimp [a]; omega
  have jlen : (P++B).length+1=j := by simp [j,a]; omega
  have m : optMap (fun r : Row × ℕ => (ap r.1 [a,j,j+1] 1).map (fun s => (s,r.2))) B =
      some (B.map (shRow a B.length)) := by
    apply optMap_eq_map
    intro r hr
    dsimp only [j]
    rw [ap_shift (by omega) (packet_bound h3 w r hr)]
    rfl
  have c : copied ((P++B)++[request a j]) = some ((P++B)++packet j w) := by
    have e2 : (P++B).length+2=j+1 := by omega
    have cp := copied_snoc (pre:=P) (blk:=B) (blk':=B.map (shRow a B.length))
      (a:=a) (n:=(P++B).length) rfl List.length_append (by simp; omega)
    have raw := cp (by rwa [jlen,e2])
    rw [jlen,e2] at raw
    have lift : B.map (shRow a B.length) = packet j w := packet_map h3 w
    rw [lift] at raw
    exact raw
  have b : base <+: P++B := basePref.trans (List.prefix_append ..)
  have s : Stable ((P++B)++packet j w) := packet_stable b
    (packet_stable basePref hs a (by omega) w) j (by dsimp [j]; omega) w
  have k : Raw.kind ((P++B)++[request a j])=.M := by
    unfold request
    rw [kind_concat (by simp; omega)]
    rfl
  refine ⟨?_, M_of_triv c (fun r mem suit => by simpa using s [] r mem suit)⟩
  rw [Raw.case,if_neg (by simp; omega),c,if_neg (by simp),k]

def UniformGain (w : List Bool) (δ : O) : Prop :=
  ∀ (P : Pat) (β : O), base <+: P → Stable P → HasRankRaw P β →
    HasRankRaw (P++packet (P.length+1) w) (β+δ)

theorem rank_packet_blocks (w : List Bool) {δ : O} (gain : UniformGain w δ)
    (P : Pat) {β : O} (basePref : base <+: P) (stable : Stable P)
    (rank : HasRankRaw P β) :
    let a := P.length+1
    let B := packet a w
    let pos : 0 < B.length := by simp [B,packet_length]
    let bd : ∀ r∈B,∀ x∈r.1,x≤a+B.length := packet_bound (by have b : 2≤P.length := basePref.length_le; omega) w
    let L := suffixLayout a B pos bd
    ∀ k, Stable (P++L.blocks a k) ∧ HasRankRaw (P++L.blocks a k) (β+δ*k) := by
  let a := P.length+1
  let B := packet a w
  have h3 : 3≤a := by have b : 2≤P.length := basePref.length_le; dsimp [a]; omega
  let pos : 0 < B.length := by simp [B,packet_length]
  let bd : ∀ r∈B,∀ x∈r.1,x≤a+B.length := packet_bound h3 w
  let L := suffixLayout a B pos bd
  change ∀ k, Stable (P++L.blocks a k) ∧ HasRankRaw (P++L.blocks a k) (β+δ*k)
  intro k
  induction k with
  | zero => simpa [Layout.blocks] using And.intro stable rank
  | succ k ih =>
    have len := L.blocks_len (a:=a) le_rfl k
    have move : L.blocks a (k+1) = L.blocks a k ++ packet ((P++L.blocks a k).length+1) w := by
      rw [Layout.blocks]
      change L.blocks a k ++ (packet a w).map (mapRow (sh a (a+B.length*k-a))) = _
      rw [Nat.add_sub_cancel_left,packet_map h3]
      congr 2
      rw [List.length_append,len]
      change P.length+1+B.length*k=P.length+B.length*k+1
      omega
    rw [move,←List.append_assoc]
    have bb : base <+: P++L.blocks a k := basePref.trans (List.prefix_append ..)
    refine ⟨packet_stable bb ih.1 _ (by omega) w,?_⟩
    rw [Nat.cast_succ,mul_add_one,←add_assoc]
    exact gain _ _ bb ih.1 ih.2

theorem packet_rank (w : List Bool) : UniformGain w (value w) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro P β basePref _ rank
    unfold value packet rows
    simpa only [List.foldl_nil] using
      (HasRankRaw.succ (p:=P++[nodeRow 0 (P.length+1)]) (by
          obtain ⟨R,rfl⟩ := basePref
          rw [case_node]; rfl)
        (by simpa only [List.dropLast_concat] using rank))
  | append_singleton w bit ih =>
    intro P β basePref stable rank
    let a := P.length+1
    let B := packet a w
    let Q := P++B
    have hP : 2≤P.length := basePref.length_le
    have h3 : 3≤a := by dsimp [a]; omega
    have pos : 0<B.length := by simp [B,packet_length]
    have bd := packet_bound h3 w
    have sQ : Stable Q := packet_stable basePref stable a (by omega) w
    have rQ : HasRankRaw Q (β+value w) := ih _ _ basePref stable rank
    have preQ : base <+: Q := basePref.trans (List.prefix_append ..)
    have e : a+B.length = Q.length+1 := by simp [Q,a]; omega
    change HasRankRaw (P++packet a (w++[bit])) _
    rw [packet_snoc,←List.append_assoc,e,value_snoc]
    cases bit with
    | false =>
      simp only [Bool.false_eq_true,if_false,letter]
      have c : Raw.case (Q++[nodeRow a (Q.length+1)]) = .limit := by
        obtain ⟨R,eR⟩ := preQ
        rw [←eR,case_node,if_neg (by omega)]
      have f (m : ℕ) := (rank_packet_blocks w ih P basePref stable rank (2^(m+1))).2
      have mono : Monotone (fun n : ℕ => β+value w*n) := by
        intro x y le
        have p : (x : O)≤(y : O) := by exact_mod_cast le
        exact add_le_add le_rfl (mul_le_mul_right p _)
      have sup : (⨆ m : ℕ, β+value w*(2^(m+1) : ℕ)) = β+value w*ω := by
        rw [dyadic_sup _ mono,←Ordinal.add_iSup,iSup_mul_natCast]
      rw [←sup]
      exact .lim _ _ c (fun m => E_suffix rfl h3 pos bd _ (m+1)) f
    | true =>
      simp only [if_true,letter]
      have mov := request_step basePref stable w
      dsimp only at mov
      rw [e] at mov
      have ans := ih Q _ preQ sQ rQ
      have n2 : (β+value w)+value w = β+value w*2 := by
        rw [←(one_add_one_eq_two : (1:O)+1=2),mul_add,mul_one,add_assoc]
      rw [n2] at ans
      exact .trans mov.1 mov.2 ans


def alternating : ℕ → List Bool
  | 0 => []
  | k+1 => alternating k ++ [false,true]

theorem alternating_length (k : ℕ) : (alternating k).length=2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [alternating,List.length_append,List.length_cons,List.length_nil,ih]; omega

theorem alternating_value (k : ℕ) (pos : 0<k) :
    value (alternating k) = (ω : O)^(k:O)*2 := by
  have mul2 : (2:O)*ω=ω := by
    simpa using (natCast_mul_omega0 (n:=2) (by decide))
  induction k with
  | zero => omega
  | succ k ih =>
    rw [alternating,show [false,true] = [false]++[true] by rfl,←List.append_assoc,
      value_snoc,value_snoc]
    simp only [if_true,Bool.false_eq_true,if_false]
    cases k with
    | zero => simp [alternating,value]
    | succ k =>
      rw [ih (by omega),mul_assoc ((ω:O)^((k+1 : ℕ):O)) 2 ω,mul2]
      have e : ((k+1+1:ℕ):O) = ((k+1:ℕ):O)+1 := by norm_cast
      rw [e,opow_add_one]

/-- A discovered genuinely backward M/E suffix, with exact rank over
any ranked stable prefix. The closing pointer is into the first copied
child, but each mixed copy-word still refers to the older root. -/
theorem alternating_pointer_rank {P : Pat} {β : O} (basePref : base <+: P)
    (stable : Stable P) (rank : HasRankRaw P β) :
    let a := P.length+1
    let U := P++[nodeRow 0 a]
    let h := a+1
    let B := rows a h [false,true]
    HasRankRaw ((U++B)++[nodeRow h ((U++B).length+1)]) (β+(ω : O)^ω) := by
  let a := P.length+1
  let U := P++[nodeRow 0 a]
  let h := a+1
  let B := rows a h [false,true]
  have baseLen : 2≤P.length := basePref.length_le
  have a3 : 3≤a := by dsimp [a]; omega
  have h3 : 3≤h := by dsimp [h]; omega
  have hu : U.length+1=h := by simp [U,h,a,Nat.add_assoc]
  have bl : B.length=2 := by simp [B,rows_length]
  have bp : 0<B.length := by rw [bl]; decide
  have bd : ∀ r∈B,∀ x∈r.1,x≤h+B.length := by
    rw [bl]
    intro r hr x hx
    simp [B,rows,letter,request,nodeRow,show a≠0 by omega] at hr
    rcases hr with rfl|rfl <;> simp at hx <;> omega
  let L := suffixLayout h B bp bd
  have raw (k : ℕ) : L.blocks h k = rows a h (alternating k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Layout.blocks]
      change L.blocks h k ++ (rows a h [false,true]).map (mapRow (sh h (h+B.length*k-h))) = _
      rw [Nat.add_sub_cancel_left,rows_map h3 a h le_rfl]
      rw [ih,show sh h (B.length*k) a=a from if_pos (by dsimp [h]; omega),
        bl,alternating,rows_append,alternating_length]
  have later (m : ℕ) : HasRankRaw (U++L.blocks h (2^(m+1)))
      (β+(ω : O)^((2^(m+1) : ℕ):O)*2) := by
    rw [raw,show U++rows a h (alternating (2^(m+1))) =
      P++packet a (alternating (2^(m+1))) by simp [U,h,packet,List.append_assoc]]
    rw [←alternating_value _ (by positivity)]
    exact packet_rank _ P β basePref stable rank
  have baseQ : base <+: U++B :=
    basePref.trans ((List.prefix_append ..).trans (List.prefix_append ..))
  have cas : Raw.case ((U++B)++[nodeRow h ((U++B).length+1)]) = .limit := by
    obtain ⟨Q,e⟩ := baseQ
    rw [←e,case_node,if_neg (by omega)]
  have sup : (⨆ m : ℕ, β+(ω : O)^((2^(m+1) : ℕ):O)*2) = β+(ω : O)^ω := by
    rw [←Ordinal.add_iSup]
    congr 1
    apply le_antisymm
    · refine Ordinal.iSup_le fun m => ?_
      let k : ℕ := 2^(m+1)
      have lt : (ω : O)^(k:O)*2 < (ω : O)^(k:O)*ω :=
        mul_lt_mul_of_pos_left (by simpa using natCast_lt_omega0 2) (opow_pos _ omega0_pos)
      rw [←opow_add_one] at lt
      exact lt.le.trans
        ((isNormal_opow one_lt_omega0).monotone (by
          rw [←Nat.cast_succ]
          exact (natCast_lt_omega0 _).le))
    · have eo : (⨆ n : ℕ, (ω : O)^(n:O)) = (ω : O)^ω := by
        rw [←(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,iSup_natCast]
      rw [←eo]
      refine Ordinal.iSup_le fun n => ?_
      have le : n≤2^(n+1) := by have := Nat.lt_two_pow_self (n:=n+1); omega
      have cast : (n:O)≤((2^(n+1):ℕ):O) := by exact_mod_cast le
      have l := (isNormal_opow one_lt_omega0).monotone cast
      have m : (ω : O)^((2^(n+1):ℕ):O) ≤ (ω : O)^((2^(n+1):ℕ):O)*2 := by
        simpa using (mul_le_mul_right (by norm_num : (1:O)≤2) ((ω : O)^((2^(n+1):ℕ):O)))
      exact l.trans (m.trans (Ordinal.le_iSup (fun q : ℕ => (ω : O)^((2^(q+1):ℕ):O)*2) n))
  change HasRankRaw ((U++B)++[nodeRow h ((U++B).length+1)]) _
  rw [←sup]
  exact .lim _ _ cas (fun m => E_suffix hu h3 bp bd _ (m+1)) later


theorem alternating_pointer_not_long {P : Pat} {β : O} (basePref : base <+: P)
    (stable : Stable P) (rank : HasRankRaw P β) (below : β < longMinimum 1) :
    let a := P.length+1
    let U := P++[nodeRow 0 a]
    let h := a+1
    let B := rows a h [false,true]
    ¬ HasRankRaw ((U++B)++[nodeRow h ((U++B).length+1)]) (longMinimum 1) := by
  have bound := LogicUnity.CrossRepo.BackwardForestPointer.backward_value_below_long
    β below .nil .nil (.snoc .nil .nil)
  have strict : β+(ω : O)^ω < longMinimum 1 := by simpa [F.o] using bound
  dsimp only
  intro proposed
  exact strict.ne (hasRankRaw_unique (alternating_pointer_rank basePref stable rank) proposed)

end LogicUnity.CrossRepo.CopyLinkWords
