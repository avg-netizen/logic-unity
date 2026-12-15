import LogicUnity.CrossRepo.ReflectionFirstLongCover
import Mathlib.SetTheory.Ordinal.Notation

/-! Executable signed endpoint tests using normalized ordinal codes.
An input point is coded by the quotient in ω-blocks, its finite tail,
and the residual coordinate below ρ. No row table is supplied. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongCodes

open Ordinal Order FirstLongCover FirstLongWave ExactTerminalCover
open TransfiniteWaveInduction (D H cutoff rho)
abbrev O := Ordinal.{0}

def omegaN : NONote := ⟨ONote.omega,by decide⟩
def rhoN : NONote := NONote.opow omegaN omegaN
def cutN : NONote := rhoN*rhoN
def topN : NONote := cutN * NONote.ofNat 2

@[simp] theorem omegaN_repr : omegaN.repr=ω := by simp [omegaN,NONote.repr,ONote.omega]
@[simp] theorem rhoN_repr : rhoN.repr=rho := by simp [rhoN,NONote.repr_opow,rho]
@[simp] theorem cutN_repr : cutN.repr=cutoff := by
  change cutN.repr=D rho
  simp [cutN,NONote.repr_mul,D,(show 2*rho=rho from WaveGeometry.two_mul_rho)]
@[simp] theorem topN_repr : topN.repr=target := by
  rw [topN,NONote.repr_mul,cutN_repr,target_formula]
  rw [show (NONote.ofNat 2).repr=(2:O) from ONote.repr_ofNat 2]
  rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]

theorem repr_inj {a b : NONote} : a.repr=b.repr ↔ a=b := by
  constructor
  · intro eq; exact le_antisymm (show a.repr≤b.repr from eq.le) (show b.repr≤a.repr from eq.ge)
  · exact congrArg NONote.repr

structure Code where
  hi : NONote
  tail : ℕ
  rem : NONote
  small : rem.repr < rho

def Code.note (p : Code) : NONote :=
  rhoN*(omegaN*p.hi+NONote.ofNat p.tail)+p.rem

@[simp] theorem ofNat_repr (n : ℕ) : (NONote.ofNat n).repr=(n:O) :=
  ONote.repr_ofNat n

theorem note_repr (p : Code) : p.note.repr =
    rho*(ω*p.hi.repr+(p.tail:O))+p.rem.repr := by
  simp [Code.note,NONote.repr_add,NONote.repr_mul]

private theorem split_inj {b a c r s : O} (bp : 0<b) (rb : r<b) (sb : s<b)
    (eq : b*a+r=b*c+s) : a=c ∧ r=s := by
  have q := congrArg (fun x => x/b) eq
  have rem := congrArg (fun x => x%b) eq
  rw [mul_add_div _ bp.ne',mul_add_div _ bp.ne',div_eq_zero_of_lt rb,div_eq_zero_of_lt sb,add_zero,add_zero] at q
  rw [mul_add_mod_self,mul_add_mod_self,mod_eq_of_lt rb,mod_eq_of_lt sb] at rem
  exact ⟨q,rem⟩

private theorem coords_inj {p : Code} {k r : O} {t : ℕ}
    (small : r<rho)
    (eq : p.note.repr=rho*(ω*k+(t:O))+r) :
    p.hi.repr=k ∧ p.tail=t ∧ p.rem.repr=r := by
  rw [note_repr] at eq
  obtain ⟨quo,rem⟩ := split_inj WaveGeometry.rho_pos p.small small eq
  obtain ⟨hi,low⟩ := split_inj omega0_pos (natCast_lt_omega0 _) (natCast_lt_omega0 _) quo
  exact ⟨hi,Nat.cast_injective low,rem⟩

private theorem head_norm (k : O) (n : ℕ) :
    H (ω*k+(n:O))=rho*(ω*k+((2*n+1:ℕ):O))+0 := by
  rw [H,D,mul_add,←mul_assoc,(show (2:O)*ω=ω from natCast_mul_omega0 (show 0<2 by decide))]
  simp only [Nat.cast_add,Ordinal.natCast_mul,Nat.cast_ofNat,Nat.cast_one,add_zero]
  rw [←add_assoc,mul_add rho (ω*k+2*(n:O)) 1,mul_one]

private theorem roof_norm (k : O) (n : ℕ) :
    D ((ω*k+(n:O))+1)=rho*(ω*k+((2*n+2:ℕ):O))+0 := by
  rw [D,add_assoc,mul_add,←mul_assoc,(show (2:O)*ω=ω from natCast_mul_omega0 (show 0<2 by decide))]
  simp only [Nat.cast_add,Ordinal.natCast_mul,Nat.cast_ofNat,add_zero,mul_add,mul_one]

def bitsFor (a c : Code) : Bool :=
  decide (a.note=cutN ∧ c.note=topN) ||
  decide (c.note≠topN ∧ a.hi=c.hi ∧ a.tail%2=1 ∧
    c.tail=a.tail+1 ∧ a.rem=0 ∧ c.rem=0)

@[simp] theorem zero_note_repr : (0:NONote).repr=0 := rfl

theorem bitsFor_correct (a c : Code) (cb : c.note.repr≤target) :
    bitsFor a c=true ↔ Gate a.note.repr c.note.repr := by
  have neTop : c.note≠topN ↔ c.note.repr≠target := by
    simpa only [topN_repr] using (not_congr (repr_inj (a := c.note) (b := topN))).symm
  simp only [bitsFor,Bool.or_eq_true,decide_eq_true_eq,neTop,←repr_inj,cutN_repr,topN_repr,zero_note_repr]
  constructor
  · rintro (⟨ha,hc⟩|⟨hc,hk,parity,nt,ar,cr⟩)
    · exact Or.inr ⟨hc,ha⟩
    · refine Or.inl ⟨lt_of_le_of_ne cb hc,ω*a.hi.repr+((a.tail/2:ℕ):O),?_,?_⟩
      · rw [roof_norm,note_repr,←hk,show 2*(a.tail/2)+2=c.tail by omega]
        exact congrArg (fun r => rho*(ω*a.hi.repr+(c.tail:O))+r) cr
      · rw [head_norm,note_repr,show 2*(a.tail/2)+1=a.tail by omega,ar]
  · rintro (⟨lt,j,jc,ja⟩|⟨et,ea⟩)
    · obtain ⟨n,nj⟩ := lt_omega0.mp (mod_lt j omega0_ne_zero)
      have shape : ω*(j/ω)+(n:O)=j := by rw [←nj,div_add_mod]
      rw [←shape,head_norm] at ja
      rw [←shape,roof_norm] at jc
      obtain ⟨aq,an,ar⟩ := coords_inj (p:=a) WaveGeometry.rho_pos ja
      obtain ⟨cq,cn,cr⟩ := coords_inj (p:=c) WaveGeometry.rho_pos jc
      exact Or.inr ⟨ne_of_lt lt,aq.trans cq.symm,by omega,by omega,ar,cr⟩
    · exact Or.inl ⟨ea,et⟩

def codeLayout {n : ℕ} (xs : Fin n → Code) : Layout n :=
  compile (fun p => bitsFor (xs p.1) (xs p.2))

theorem codeCover {n m : ℕ} (xs : Fin n → Code) (ys : Fin m → Code)
    (xinc : StrictMono (fun i => (xs i).note.repr))
    (yinc : StrictMono (fun i => (ys i).note.repr))
    (xcap : ∀ i, (xs i).note.repr≤target) (ycap : ∀ i, (ys i).note.repr≤target) :
    coverExact (codeLayout xs) (codeLayout ys)=true ↔
      ∃ f : Fin n → Fin m, StrictMono f ∧
        ∀ (ps : List (Fin n)) (l : ℕ), Fact (ps.map fun i => (xs i).note.repr) l ↔
          Fact ((ps.map f).map fun i => (ys i).note.repr) l :=
  cover_native ⟨_,xinc,xcap⟩ ⟨_,yinc,ycap⟩ _ _
    (fun a c => bitsFor_correct (xs a) (xs c) (xcap c))
    (fun a c => bitsFor_correct (ys a) (ys c) (ycap c))

def ltN (a b : NONote) : Bool := decide (NONote.cmp a b = Ordering.lt)

theorem ltN_iff (a b : NONote) : ltN a b=true ↔ a.repr<b.repr := by
  have comp := NONote.cmp_compares a b
  cases e : NONote.cmp a b with
  | lt =>
    simp only [e,Ordering.Compares] at comp
    exact iff_of_true (by simp [ltN,e]) comp
  | eq =>
    simp only [e,Ordering.Compares] at comp
    subst b
    simp [ltN,e]
  | gt =>
    simp only [e,Ordering.Compares] at comp
    have rev : b.repr<a.repr := comp
    exact iff_of_false (by simp [ltN,e]) (not_lt_of_ge rev.le)

def admit {n : ℕ} (ps : Fin n → Code) : Bool :=
  ((List.finRange n).all fun i => !ltN topN (ps i).note) &&
  ((List.finRange n).all fun i =>
    (List.finRange n).all fun j => !(decide (i<j)) || ltN (ps i).note (ps j).note)

theorem admit_iff {n : ℕ} (ps : Fin n → Code) :
    admit ps=true ↔
      (∀ i, (ps i).note.repr≤target) ∧ StrictMono (fun i => (ps i).note.repr) := by
  simp only [admit,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.not_eq_true',Bool.or_eq_true,decide_eq_false_iff_not,StrictMono]
  constructor
  · rintro ⟨cap,inc⟩
    refine ⟨fun i => le_of_not_gt ?_,fun i j ij => (ltN_iff _ _).mp ((inc i j).resolve_left (fun h => h ij))⟩
    intro lt
    have h := (ltN_iff topN (ps i).note).mpr (topN_repr.symm ▸ lt)
    rw [cap i] at h
    cases h
  · rintro ⟨cap,inc⟩
    refine ⟨fun i => ?_,fun i j => ?_⟩
    · cases h : ltN topN (ps i).note
      · rfl
      · have q := (ltN_iff _ _).mp h
        rw [topN_repr] at q
        exact ((not_lt_of_ge (cap i)) q).elim
    · by_cases ij : i<j
      · exact Or.inr ((ltN_iff _ _).mpr (inc ij))
      · exact Or.inl ij

/-- Returns none for an unordered or out-of-fragment chart.
For accepted charts the Boolean decides the full induced cover. -/
def checkedCover {n m : ℕ} (xs : Fin n → Code) (ys : Fin m → Code) : Option Bool :=
  if admit xs && admit ys then some (coverExact (codeLayout xs) (codeLayout ys)) else none

theorem checkedCover_correct {n m : ℕ} (xs : Fin n → Code) (ys : Fin m → Code)
    (ax : admit xs=true) (ay : admit ys=true) :
    checkedCover xs ys=some true ↔
      ∃ f : Fin n → Fin m, StrictMono f ∧
        ∀ (ps : List (Fin n)) (l : ℕ), Fact (ps.map fun i => (xs i).note.repr) l ↔
          Fact ((ps.map f).map fun i => (ys i).note.repr) l := by
  obtain ⟨bx,ix⟩ := (admit_iff xs).mp ax
  obtain ⟨byy,iy⟩ := (admit_iff ys).mp ay
  simpa [checkedCover,ax,ay] using codeCover xs ys ix iy bx byy

def finitePiece (b : NONote) (n r : ℕ) : Code :=
  ⟨b,n,NONote.ofNat r,by
    rw [ofNat_repr]
    exact (natCast_lt_omega0 r).trans_le (Ordinal.right_le_opow ω one_lt_omega0)⟩

def nestedCodes : Fin 5 → Code :=
  ![finitePiece rhoN 0 0,finitePiece rhoN 1 0,finitePiece rhoN 1 1,
    finitePiece rhoN 2 0,finitePiece (rhoN*NONote.ofNat 2) 0 0]

def flatCodes : Fin 5 → Code :=
  ![finitePiece 0 0 0,finitePiece 0 1 0,finitePiece 0 1 1,
    finitePiece 0 1 2,finitePiece 0 2 0]

theorem nested_layout : (codeLayout nestedCodes).pairs=[(0,4),(1,3)] := by decide
theorem flat_layout : (codeLayout flatCodes).pairs=[(1,4)] := by decide
theorem nested_replay : checkedCover nestedCodes nestedCodes=some true := by decide
theorem flat_rejected_by_nested : checkedCover flatCodes nestedCodes=some false := by decide

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongCodes

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongCodes.bitsFor_correct
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongCodes.codeCover

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongCodes.checkedCover_correct
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongCodes.nested_layout
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongCodes.flat_rejected_by_nested
