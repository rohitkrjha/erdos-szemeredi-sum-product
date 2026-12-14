import CrossingProof.Strands
import CrossingProof.Triangulation

/- Chapter 8. §8.2. An exposed wire carries its common value as a cut index. Fixed indices keep the equality masks rectangular. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {X Y : Space} {N w s : ℕ} {e : Edge N}

namespace Web
variable (W : Web N X) (S : Slice)

abbrev Tag := ∀ e : {e : Edge N // e.cuts S}, Label (W.d e)

def tag (x : X.el) : W.Tag S := fun e => (W.strand e).a x

lemma card_tag : Fintype.card (W.Tag S) = 2^(∑ e, if Edge.cuts S e then W.d e else 0) := by
  rw [Fintype.card_pi]
  simp only [Label,Fintype.card_fin,Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · exact fun e he => ite_eq_right fun h => he ⟨⟨e,h⟩,rfl⟩
  exact fun e => (ite_eq_left e.property).symm

lemma rect {t : W.Tag S} {x y : X.el}
    (h : W.Ok x ∧ W.tag S x = t) (k : W.Ok y ∧ W.tag S y = t) :
    W.Ok (X.mix S x y) ∧ W.tag S (X.mix S x y) = t := by
  have hx (e : Edge N) := show (W.strand e).a x = (W.strand e).b x from h.1 e
  have hy (e : Edge N) := show (W.strand e).a y = (W.strand e).b y from k.1 e
  constructor
  · intro e
    rw [Strand.Ok,(W.strand e).la,(W.strand e).lb,← hx,← hy]
    by_cases a : S e.src = S e.tgt
    · rw [a]
    have cut : Edge.cuts S e := by simpa [Edge.cuts] using a
    have b : (W.strand e).a x = (W.strand e).a y :=
      congrFun (h.2.trans k.2.symm) ⟨e,cut⟩
    simp [b]
  funext e
  change (W.strand e).a (X.mix S x y) = _
  rw [(W.strand e).la]
  split
  · exact congrFun h.2 e
  exact congrFun k.2 e

end Web

def hit (i j : ℕ) : ℕ := if i = j then 1 else 0
def inc (i : ℕ) (e : Edge N) := hit i e.src + hit i e.tgt
def band (a b : ℕ) : Slice := fun i => decide (a ≤ i ∧ i < b)
def potential (e : Edge N) := (e.tgt-e.src)*(N-(e.tgt-e.src))

lemma thin_cut_bound (W : Web N X) {k a b : ℕ} (h : Allowed (W.Fat k) a b) :
    (∑ e, if Edge.cuts (band a b) e then W.d e else 0) ≤
      W.cost (inc a) + W.cost (inc b) + N*N*k := by
  have bound (e : Edge N) : (if e.cuts (band a b) then W.d e else 0) ≤
      W.d e * inc a e + W.d e * inc b e + k := by
    split
    next hc =>
      by_cases z : k ≤ W.d e
      · have f := h _ _ ⟨e,rfl,rfl,z⟩
        have u := e.le
        have r : ¬ ((a ≤ e.src ∧ e.src < b) ↔ (a ≤ e.tgt ∧ e.tgt < b)) := by
          intro ht
          simp [Edge.cuts,band,ht] at hc
        have cut : 0 < inc a e + inc b e := by
          unfold inc hit
          split_ifs <;> omega
        rw [← mul_add]
        exact (Nat.le_mul_of_pos_right _ cut).trans (Nat.le_add_right ..)
      omega
    exact Nat.zero_le _
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => bound e)).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    Finset.card_univ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ card_edge) _

end SumProductProof.Patch

end

