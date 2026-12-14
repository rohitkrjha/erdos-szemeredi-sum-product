import CrossingProof.ChordTable
import CrossingProof.Bundles

/- Chapter 8. §8.2. Encode each equality by the messages actually sent at one endpoint. An extra local test rejects unknown messages. This keeps each chord at w bits. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {X : Space} {N i j w : ℕ} {u v : X.el → Signal}

def Alphabet (u : X.el → Signal) (w : ℕ) :=
  ∃ T : Finset Signal, T.card ≤ 2^w ∧ ∀ z, u z ∈ T

lemma Alphabet.encode (h : Alphabet u w) :
    ∃ (f : Signal → Label w) (A : Signal → Prop), ∀ x z, u x = z ↔ f (u x) = f z ∧ A z := by
  obtain ⟨T,b,k⟩ := h
  obtain ⟨e⟩ : Nonempty (↥T ↪ Label w) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Label] using b)
  let f (z : Signal) := if p : z ∈ T then e ⟨z,p⟩ else (0 : Label w)
  refine ⟨f,fun z => z ∈ T,fun x z => ⟨?_,?_⟩⟩
  · rintro rfl;exact ⟨rfl,k x⟩
  rintro ⟨eq,p⟩
  simp only [f,dite_eq_left (k x),dite_eq_left p] at eq
  exact congrArg Subtype.val (e.injective eq)

lemma Web.link (W : Web N X) (hi : i < N) (hj : j < N)
    (a : Local i u) (b : Local j v) (c : Alphabet u w) :
    ∃ (Z : Web N X) (A : X.el → Prop), Stable A ∧
      (∀ x, Z.Ok x ∧ A x ↔ W.Ok x ∧ u x = v x) ∧
      ∀ p, Z.cost (inc p) = W.cost (inc p) + w * (hit p i + hit p j) := by
  obtain ⟨f,A,g⟩ := c.encode
  rcases le_total i j with k|k
  · let e : Edge N := ⟨i,j,k,hj⟩
    let t : Strand X e := ⟨w,_,_,a.post f,b.post f⟩
    obtain ⟨Z,h,d⟩ := W.add t
    refine ⟨Z,_,b.test A,fun x => ?_,fun p => d _⟩
    rw [h,g,and_assoc]
    rfl
  let e : Edge N := ⟨j,i,k,hi⟩
  let t : Strand X e := ⟨w,_,_,b.post f,a.post f⟩
  obtain ⟨Z,h,d⟩ := W.add t
  refine ⟨Z,_,b.test A,fun x => ?_,fun p => ?_⟩
  · rw [h,g,and_assoc]
    exact and_congr_right fun _ => and_congr_left fun _ => eq_comm
  rw [add_comm (hit p i)]
  exact d _

end SumProductProof.Patch

end

