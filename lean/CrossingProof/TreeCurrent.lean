import CrossingProof.PartialOrder

/- Chapter 8. §8.3. Send the sum of the remaining boundary currents across the inserted tree edge. This is linear, and keeps opposite values opposite. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Route

variable {V : Type} {G : Map V}

variable {d e : Dart V} {l : List (Dart V)}

def wire (d e : Dart V) (l : List (Dart V)) : Endo V where
  toFun x a := if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a
  map_add' x y := by
    have h : (l.map (x+y)).sum = (l.map x).sum + (l.map y).sum := List.sum_map_add
    funext a
    simp only [Pi.add_apply,h]
    split_ifs <;> abel
  map_smul' c x := by
    have h : (l.map (c • x)).sum = c • (l.map x).sum := List.sum_map_mul_left ..
    funext a
    simp only [Pi.smul_apply,h,RingHom.id_apply]
    split_ifs <;> simp

lemma wire_skip {a : Dart V} (h : a ≠ d) (k : a ≠ e) (x : Dart V → ℚ) :
    wire d e l x a = x a := by simp [wire,h,k]

lemma wire_skew (h : G.flip d = e) (n : e ≠ d) (x : Dart V → ℚ)
    (a) (hx : x (G.flip a) = -x a) :
    wire d e l x (G.flip a) = -wire d e l x a := by
  have hd : G.flip e = d := by rw [← h,G.flip_flip]
  by_cases ad : a = d
  · simp [ad,wire,h,n]
  by_cases ae : a = e
  · simp [ae,wire,hd,n]
  have nd : G.flip a ≠ d := fun k => ae (G.involutive.injective (k.trans hd.symm))
  have ne : G.flip a ≠ e := fun k => ad (G.involutive.injective (k.trans h.symm))
  rw [wire_skip nd ne,wire_skip ad ae,hx]

lemma area_tail {x y X Y : Dart V → ℚ}
    (a : ((d::l).map X).sum = 0) (b : ((d::l).map Y).sum = 0)
    (g : ∀ i ∈ l, X i = x i) (k : ∀ i ∈ l, Y i = y i) :
    area ((d::l).map (pair X Y)) = area (l.map (pair x y)) := by
  have h : ((d::l).map (pair X Y)).sum = 0 := by rw [list_sum_pair,a,b];rfl
  rw [List.map_cons,List.sum_cons] at h
  rw [List.map_cons,area_cons_closed _ _ h]
  exact congrArg area (List.map_congr_left (fun i hi => Prod.ext (g i hi) (k i hi)))

end SumProductProof.Map.Route

end

