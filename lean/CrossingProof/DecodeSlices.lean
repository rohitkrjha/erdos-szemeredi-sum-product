import CrossingProof.Slices
import CrossingProof.ReadChildren
import CrossingProof.ReadRoot

/- Chapter 8. §8.2. Combine the two slice representations at a cut and expand the root in binary digits. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {w s d : ℕ}
variable {l r : List (Fin s)} {τ : Bdy w s → ℤ}

lemma Thin.fork (u : Thin τ d l) (v : Thin τ d r) (h : l.Disjoint r)
    (p : Spanned τ d (l++r)) : Thin τ d (l++r) := by
  obtain ⟨a,F,df,ef⟩ := u
  obtain ⟨b,G,dg,eg⟩ := v
  obtain ⟨c,q⟩ := p
  choose g hg eq using fun i j => q (splice l (a i) (b j))
  refine ⟨c,_,df.fork dg g hg,fun x y => ?_⟩
  have s : τ (splice (l++r) x y) =
      ∑ i, (∑ j, τ (splice (l++r) (splice l (a i) (b j)) y) * G x j) * F x i := by
    have z := splice_append l r x x y
    rw [splice_self] at z
    rw [← z,ef]
    apply Finset.sum_congr rfl
    intro i _
    rw [splice_comm h,eg]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← splice_comm h,splice_append]
  rw [s]
  simp only [eq,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]

lemma Thin.expand (h : Thin τ d (List.ofFn id)) (e : ℤ) (n : ℕ)
    (b : ∀ x, |τ x| ≤ 2^n) :
    ∃ t : Fin (n+1) → Piece s, (∀ k, (t k).small (3*d+2*w)) ∧
      (∀ k, (t k).e = e + k.val) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ k, (t k).term x := by
  obtain ⟨a,M,hM,basis⟩ := h
  choose f hf ef using fun i => digits n (τ (a i)) (b _)
  choose t ht st et using fun k => hM.finish (fun i => f i k) (fun i => hf i k) (e+k.val)
  refine ⟨t,st,ht,fun x => ?_⟩
  have use : ∀ u : Bdy w s, splice (List.ofFn id) u x = u := by
    intro u
    funext i
    simp [splice]
  have k : τ x = ∑ i : Fin (n+1), 2^i.val * (t i).eval (encode x) := by
    have r := basis x x
    simp only [use,ef,Finset.sum_mul] at r
    rw [r,Finset.sum_comm]
    simp only [et,Finset.mul_sum,mul_assoc]
  rw [k]
  simp only [Piece.term,ht,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,Int.cast_sum,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Finset.mul_sum,mul_assoc]

lemma wide (τ : Bdy w s → ℤ) (hs : 0 < s) : Thin τ (2*w*s) (List.ofFn id) := by
  have k (l : List (Fin s)) : Spanned τ (2*w*s) l := by
    apply Spanned.pad id card_bdy.le
    intro x
    refine ⟨fun j => if x = j then 1 else 0,fun i => ?_,fun y => ?_⟩
    · by_cases e : x = i <;> simp [e]
    simp
  suffices t : ∀ l : List (Fin s), l.Nodup → 0 < l.length → Thin τ (2*w*s) l from
    t _ (List.nodup_ofFn.mpr Function.injective_id) (by simpa)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro h _
    have u := Thin.leaf i (k [i])
    by_cases a : l = []
    · rwa [a]
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    have z : [i].Disjoint l := by
      intro j hj
      rwa [List.mem_singleton.mp hj]
    exact u.fork (ih hl (List.length_pos_iff.mpr a)) z (k _)

end SumProductProof.Patch

end

