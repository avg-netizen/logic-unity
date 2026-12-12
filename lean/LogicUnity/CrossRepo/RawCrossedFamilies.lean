import LogicUnity.CrossRepo.RawSingleAnchorRanks

/-! A second terminal cut can repeat an arbitrary band
of roots and links to the older owner. Every band with a
link gives exactly omega to the omega, independent of
the finite preamble and ordering of the band. -/
namespace LogicUnity.CrossRepo.RawCrossedFamilies

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Layout
open LogicUnity.CrossRepo.RawPointerWords RawSingleAnchorRanks RawCallOrder
open LogicUnity.CrossRepo.RawNodeProjection

def links : List Bool→ℕ
  | [] => 0
  | false::s => links s
  | true::s => links s+1

def ends : List Bool→ℕ
  | [] => 0
  | false::s => ends s+1
  | true::_ => 0

theorem links_append (s t : List Bool) : links (s++t)=links s+links t := by
  induction s with
  | nil => simp [links]
  | cons b s ih => cases b <;> simp only [List.cons_append,links,ih] <;> omega

theorem positive_links {s : List Bool} (h : true∈s) : 0< links s := by
  induction s with
  | nil => simp at h
  | cons b s ih =>
    cases b with
    | false => exact ih (by simpa using h)
    | true => simp [links]

theorem pow_plus_nat_mul (k r : ℕ) :
    (ω^(k:O)+(r:O))*ω=ω^((k+1:ℕ):O) := by
  rw [Nat.cast_succ,opow_add_one]
  by_cases z : k=0
  · subst k
    simp only [Nat.cast_zero,opow_zero,one_mul]
    rw [←Nat.cast_one (R:=O),←Nat.cast_add]
    exact natCast_mul_omega0 (by omega)
  · have lower : (1:O)≤(k:O) := by exact_mod_cast (show 1≤ k by omega)
    have big : ω≤ω^(k:O) := by
      simpa only [opow_one] using opow_le_opow_right omega0_pos lower
    have hei : ω^(k:O)+(r:O)≤ω^(k:O)*(2:O) := by
      rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
      exact (add_le_add_iff_left _).2 ((natCast_lt_omega0 r).le.trans big)
    apply le_antisymm
    · calc
        _ ≤ (ω^(k:O)*2)*ω := mul_le_mul_left hei ω
        _ = _ := by rw [mul_assoc,show (2:O)*ω=ω from natCast_mul_omega0 (n:=2) (by decide)]
    · exact mul_le_mul_left (le_add_right le_rfl) ω

theorem flat_formula (s : List Bool) : flatValue s=ω^(links s:O)+(ends s:O) := by
  induction s with
  | nil => simp [links,ends,flatValue]
  | cons b s ih =>
    cases b with
    | false => simp only [links,ends,flatValue,ih,Nat.cast_succ,add_assoc]
    | true => simp only [links,ends,flatValue,ih,pow_plus_nat_mul,Nat.cast_zero,add_zero]

theorem flat_bounds (s : List Bool) : ω^(links s:O)≤ flatValue s ∧ flatValue s<ω^((links s+1:ℕ):O) := by
  rw [flat_formula]
  refine ⟨le_add_right le_rfl,?_⟩
  rw [←pow_plus_nat_mul]
  have p : 0<ω^(links s:O)+(ends s:O) := (opow_pos _ omega0_pos).trans_le (le_add_right le_rfl)
  simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 p

def bits (s : List Bool) : Word := s.reverse.map (fun b=>if b then 3 else 0)

theorem bits_len (s : List Bool) : (bits s).length=s.length := by simp [bits]

theorem bits_cons (b : Bool) (s : List Bool) :
    bits (b::s)=bits s++[if b then 3 else 0] := by simp [bits]

theorem bits_append (s t : List Bool) : bits (s++t)=bits t++bits s := by simp [bits,List.reverse_append]

theorem bits_mem {s : List Bool} {p : ℕ} (h : p∈bits s) : p=0 ∨ p=3 := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  cases b <;> simp

theorem flats_width (s : List Bool) : (flat s).width=1+s.length := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [flat,edge,ih,Nat.add_assoc]

theorem flats_rows (s : List Bool) : (flat s).atRow 3=nodes 3 (0::bits s) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [flat]
    change (flat s).atRow 3++[nodeRow (if b then 3 else 0) (3+(flat s).width)]=_
    rw [ih,flats_width,bits_cons,←List.cons_append,nodes_append,List.length_cons,bits_len]
    rw [show 3+(s.length+1)=3+(1+s.length) by omega]
    rfl

def copies (band : List Bool) : ℕ→List Bool
  | 0 => []
  | n+1 => band++copies band n

theorem copies_links (band : List Bool) (n : ℕ) : links (copies band n)=links band*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copies,links_append,ih,Nat.mul_succ]; omega

theorem copies_bits {a : ℕ} (a4 : 4≤ a) (band : List Bool) (n : ℕ) :
    bits (copies band n)=RawPointerWords.blocks a (bits band) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,bits_append,ih,RawPointerWords.blocks]
    congr 1
    symm
    apply (List.map_congr_left (fun p hp=>show sh a ((bits band).length*n) p=p from
      if_pos (by rcases bits_mem hp with q|q <;> omega))).trans (List.map_id _)

def capWord (pre band : List Bool) : Word := (0::(bits pre++bits band))++[pre.length+4]

theorem capWord_allowed {pre band : List Bool} (nz : band≠[]) : Allowed (capWord pre band) := by
  intro i fit
  let b := 0::(bits pre++bits band)
  have bLen : b.length=1+pre.length+band.length := by simp [b,List.length_append,bits_len]; omega
  have grow : 0< band.length := List.length_pos_of_ne_nil nz
  by_cases old : i< b.length
  · have r : (capWord pre band)[i]=b[i] := by simp only [capWord,List.getElem_append_left old,b]
    rw [r]
    have inside : b[i]∈b := List.getElem_mem _
    change b[i]∈0::(bits pre++bits band) at inside
    simp only [List.mem_cons,List.mem_append] at inside
    rcases inside with h|h|h
    · exact .inl h
    · rcases bits_mem h with h|h
      · exact .inl h
      · have nz : i≠0 := by intro e; subst i; simp [b] at h
        exact .inr (by omega)
    · rcases bits_mem h with h|h
      · exact .inl h
      · have nz : i≠0 := by intro e; subst i; simp [b] at h
        exact .inr (by omega)
  · have l : i=b.length := by
      change i<(b++[pre.length+4]).length at fit
      simp only [List.length_append,List.length_singleton] at fit
      omega
    have r : (capWord pre band)[i]=pre.length+4 := by
      change (b++[pre.length+4])[i]=pre.length+4
      rw [List.getElem_append_right (by omega : b.length≤ i)]
      have cut : i-b.length=0 := by omega
      simp only [cut]
      rfl
    rw [r]
    exact .inr (by omega)

theorem capWord_step {pre band : List Bool} (m : ℕ) :
    step (capWord pre band) m=some (0::bits (copies band (2^(m+1))++pre)) := by
  let a := pre.length+4
  let u := 0::bits pre
  let b := bits band
  have nzA : a≠0 := by dsimp [a]; omega
  have eq : capWord pre band=(u++b)++[a] := rfl
  have nU : u.length=a-3 := by simp [u,a,bits_len]
  have t : (u++b).take (a-3)=u := by rw [←nU,List.take_left]
  have d : (u++b).drop (a-3)=b := by rw [←nU,List.drop_left]
  have last : (capWord pre band).getLast?=some a := by simp [eq]
  have stem : (capWord pre band).dropLast=u++b := by simp [eq]
  obtain ⟨k,ke⟩ := Nat.exists_eq_succ_of_ne_zero nzA
  simp only [step,last,ke,stem]
  rw [show k+1=a from ke.symm,t,d,bits_append,copies_bits (show 4≤ a by dsimp [a]; omega)]
  rfl

theorem cap_rank_sup {pre band : List Bool} (nz : band≠[]) :
    HasRankRaw (encode (capWord pre band))
      (⨆ m : ℕ, flatValue (copies band (2^(m+1))++pre)) := by
  have ac := capWord_allowed (pre:=pre) nz
  let f (m : ℕ) := flatValue (copies band (2^(m+1))++pre)
  let Q (m : ℕ) := base++(flat (copies band (2^(m+1))++pre)).atRow 3
  have caseSource : case (encode (capWord pre band))=.limit := by
    change case (encode ((0::(bits pre++bits band))++[pre.length+4]))=.limit
    rw [encode_snoc,encode,case_node,if_neg (by omega)]
  have actual (m : ℕ) : E (encode (capWord pre band)) (m+1)=some (Q m) := by
    have z := word_move ac m
    rw [rawStep,caseSource,capWord_step,Option.map_some] at z
    change E (encode (capWord pre band)) (m+1)=_ at z
    simpa only [Q,flats_rows,encode] using z
  have rank (m : ℕ) : HasRankRaw (Q m) (f m) := by
    have r0 : HasRankRaw (base++[]) 0 := .zero rfl
    have s0 : Stable (base++[]) := stable_of_local (by decide)
    have x := ((flat_adds (copies band (2^(m+1))++pre))
      (show (base++([]:Pat)).length+1=3 from rfl) s0 r0).2
    simpa only [Q,f,List.append_nil,zero_add] using x
  exact .lim f Q caseSource actual rank

theorem crossed_rank_family {pre band : List Bool} (used : true∈band) :
    HasRankRaw (encode (capWord pre band)) (ω^ω) := by
  have nz : band≠[] := by rintro rfl; simp at used
  let f (m : ℕ) := flatValue (copies band (2^(m+1))++pre)
  have supF : (⨆ m, f m)=ω^ω := by
    have lo : 0< links band := positive_links used
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro m
      exact (flat_bounds _).2.le.trans (opow_le_opow_right omega0_pos (natCast_lt_omega0 _).le)
    · have powSup : (⨆ m : ℕ, ω^(((2^(m+1) : ℕ):O)))=ω^ω := by
        have ix : (⨆ m : ℕ, ((2^(m+1) : ℕ):O))=ω := by
          simpa only [zero_add,one_mul] using Layout.dyadic_mul 0 (1:O)
        rw [←(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,ix]
      rw [←powSup]
      apply Ordinal.iSup_le
      intro m
      apply le_trans _ (Ordinal.le_iSup f m)
      refine (opow_le_opow_right omega0_pos ?_).trans (flat_bounds _).1
      rw [links_append,copies_links]
      exact_mod_cast (show 2^(m+1)≤ links band*2^(m+1)+links pre by
        have h := Nat.mul_le_mul_right (2^(m+1)) (show 1≤ links band by omega)
        omega)
  rw [←supF]
  exact cap_rank_sup nz

theorem no_link_add {band : List Bool} (zero : links band=0) (pre : List Bool) :
    flatValue (band++pre)=flatValue pre+(band.length:O) := by
  induction band with
  | nil => simp
  | cons bit band ih =>
    cases bit with
    | true => simp [links] at zero
    | false =>
      simp only [List.cons_append,flatValue,ih zero,List.length_cons,Nat.cast_succ,add_assoc]

theorem copies_len (band : List Bool) (k : ℕ) : (copies band k).length=band.length*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [copies,List.length_append,ih,Nat.mul_succ]; omega

theorem root_band_rank_family {pre band : List Bool} (nz : band≠[]) (zero : links band=0) :
    HasRankRaw (encode (capWord pre band)) (flatValue pre+ω) := by
  have role (m : ℕ) : flatValue (copies band (2^(m+1))++pre)=
      flatValue pre+(band.length:O)*((2^(m+1):ℕ):O) := by
    rw [no_link_add (by simp [copies_links,zero]) pre,copies_len,Ordinal.natCast_mul]
  have eq : (⨆ m : ℕ, flatValue (copies band (2^(m+1))++pre))=flatValue pre+ω := by
    simp only [role,Layout.dyadic_mul,natCast_mul_omega0 (List.length_pos_of_ne_nil nz)]
  exact eq ▸ cap_rank_sup nz


end LogicUnity.CrossRepo.RawCrossedFamilies

#print axioms LogicUnity.CrossRepo.RawCrossedFamilies.flat_formula
#print axioms LogicUnity.CrossRepo.RawCrossedFamilies.crossed_rank_family
