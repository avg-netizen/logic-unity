-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceProduct; 39 of 76 lines, cut by cut.py.
-- Author: Codex (note A-R1818, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenTraceBudget

/-! # HeightWilkenTraceProduct

10 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Both`, `productSize`, `Budget.product`, `wordSize`, `lt_wordSize`, `wordSize_strict`, `product_below_eps`,
`mix_below_word`, `product_below_word`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal

open HeightWilkenPattern (O)

open scoped Ordinal

variable {a b c d x y : O}

variable {α β γ : Type 1} {E : α → α → Prop} {F : β → β → Prop}

variable {S T : Set α} {U : Set β}

def Both (E : α → α → Prop) (F : β → β → Prop) (x y : α × β) :=
  E x.1 y.1 ∧ F x.2 y.2

noncomputable def productSize (a b : O) : O := ω ^ mix a b

theorem Budget.product (p : Budget E S a) (q : Budget F U b) :
    Budget (Both E F) (S ×ˢ U) (productSize a b) := by
  unfold productSize
  generalize e : mix a b = c
  induction c using Ordinal.lt_wf.induction generalizing a b S U with
  | h c ih =>
    subst c
    apply of_rest
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨r,l,t⟩ := p.rest hx
    obtain ⟨s,m,w⟩ := q.rest hy
    have h := ih _ (mix_strict_left l b) t q rfl
    have g := ih _ (mix_strict_right a m) p w rfl
    refine ⟨_,?_,(h.union g).subset ?_⟩
    · exact mix_below_power ((isNormal_opow one_lt_omega0).strictMono (mix_strict_left l b))
        ((isNormal_opow one_lt_omega0).strictMono (mix_strict_right a m))
    · rintro ⟨u,v⟩ ⟨⟨hu,hv⟩,no⟩
      by_cases e : E x u
      · exact Or.inr ⟨hu,hv,fun f => no ⟨e,f⟩⟩
      · exact Or.inl ⟨⟨hu,e⟩,hv⟩

noncomputable def wordSize (a : O) : O := ε_ (a+1)

theorem lt_wordSize (a : O) : a < wordSize a :=
  (lt_add_one a).trans_le (right_le_veblen 1 _)

theorem wordSize_strict (h : a < b) : wordSize a < wordSize b :=
  veblen_right_strictMono 1 (Order.succ_lt_succ h)

theorem mix_below_eps (e : ω ^ c = c) (h : a < c) (g : b < c) : mix a b < c := by
  rw [← e] at h g ⊢
  exact mix_below_power h g

theorem product_below_eps (e : ω ^ c = c) (h : a < c) (g : b < c) :
    productSize a b < c :=
  ((isNormal_opow one_lt_omega0).strictMono (mix_below_eps e h g)).trans_eq e

theorem mix_below_word (h : a < wordSize c) (g : b < wordSize c) : mix a b < wordSize c :=
  mix_below_eps (omega0_opow_epsilon _) h g

theorem product_below_word (h : a < wordSize c) (g : b < wordSize c) :
    productSize a b < wordSize c :=
  product_below_eps (omega0_opow_epsilon _) h g

end LogicUnity.CrossRepo.HeightWilkenTrace
