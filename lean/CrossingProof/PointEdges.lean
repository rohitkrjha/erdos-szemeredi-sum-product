import CrossingProof.RotationNet

/- Chapter 8. §8.3. Single-edge probes have exactly two opposite imbalances. A terminal probe has just one. Connectedness then gives all vertex imbalances. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

lemma balance_delta (d : Dart V) (v : V) : ∑ i, delta d (v,i) = delta d.1 v := by
  rcases d with ⟨u,j⟩
  by_cases e : u = v <;> simp [delta,e]

def out (i : Fin b) : N.edges := by
  refine ⟨delta (N.t i),?_⟩
  intro d hd
  have a : N.t i ≠ d := fun e => hd (e ▸ N.mem i)
  have b : N.t i ≠ N.g.flip d := fun e => N.other hd (e ▸ N.mem i)
  simp [delta,a,b]

lemma out_total (i) : N.balance (N.out i) = delta (N.t i).1 :=
  funext (balance_delta _)

lemma flip_eq (d p : Dart V) : d = N.g.flip p ↔ N.g.flip d = p := by
  constructor
  · rintro rfl; rw [flip_flip]
  · rintro rfl; rw [flip_flip]

def along (d : Dart V) : N.edges := by
  refine ⟨delta d - delta (N.g.flip d),?_⟩
  intro p _
  simp only [Pi.sub_apply,delta,N.flip_eq d p,N.g.involutive.injective.eq_iff,neg_sub]
  split_ifs <;> rfl

lemma along_total (d) : N.balance (N.along d) = delta d.1 - delta (N.g.flip d).1 := by
  funext v
  change (∑ i, (delta d (v,i) - delta (N.g.flip d) (v,i))) = _
  rw [Finset.sum_sub_distrib,balance_delta,balance_delta]
  rfl

lemma along_terminal (d) (i) : (N.along d).val (N.t i) = 0 := by
  have e : N.g.flip d = N.t i ↔ d = N.t i := by rw [← N.flip_eq,N.fixed]
  change delta d _ - delta (N.g.flip d) _ = 0
  simp [delta,e]
  split_ifs <;> simp

lemma lift_vertex [NeZero b] (v : V) : ∃ x, N.balance x = delta v := by
  refine (N.conn (N.t 0).1 v).induct (P:=fun u => ∃ x, N.balance x = delta u)
    ⟨_,N.out_total 0⟩ ?_
  rintro u i ⟨x,hx⟩
  exact ⟨x-N.along (u,i),by rw [map_sub,hx,N.along_total]; simp⟩

lemma balance_surjective [NeZero b] [Fintype V] : Surjective N.balance := by
  choose x hx using N.lift_vertex
  intro u
  refine ⟨∑ v, u v • x v,?_⟩
  rw [map_sum]
  funext v
  simp [hx,delta]

end SumProductProof.Map.Euler.Net

end

