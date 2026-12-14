import PolynomialVectors
import SubsetShift

/- A condition on sections which suffices to bound leakage.
At each node only a slightly smaller family of independent
columns needs to extend along the whole line of centers. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
namespace SmoothSections
noncomputable section
open Classical Finset Polynomial JetRecurrence JetTranslation PolynomialVectors
  ArrayActions SubsetShift

variable {ι K B V I : Type} [DecidableEq ι] [Field K] [Fintype B]
  {q c C z b : ℕ}

structure Smooth (q c C : ℕ) (F : G ι ℤ → (B → K) →ₗ[K] (V → K)) : Prop where
  sections : ∃ π : (V → K) →ₗ[K] (B → K), ∀ g, Function.LeftInverse π (F g)
  regular : ∀ m ≤ c*q^2, ∀ b : ℕ, (factor m b:K) ≠ 0
  lines : ∀ z, 0 < z → C ≤ z → z ∣ q → ∀ g : G ι ℤ, ∀ e : Option ι,
    ∃ (S : Type) (_ : Fintype S), (Fintype.card B - Fintype.card S)*z ≤ C*Fintype.card B ∧
      ∃ w : ℤ → S → V → K[X],
        (∀ i a v, (w i a v).natDegree ≤ c*q) ∧
        (∀ i : ℤ, LinearIndependent K (fun a => atWord (i:K) 0 (w i a))) ∧
        (∀ i a (t : ℤ) j, j < q/z →
          atWord (t:K) j (w i a) ∈ LinearMap.range (F (g*move e t)))

def line (m b : ℕ) (g : G ι ℤ) (e : Option ι) (t : ℤ) :
    Index m b → G ι ℤ := fun j => g * move e (node j.1 + t)

lemma shrink (hz : 0 < z) (hd : z ∣ q) (c : ℕ) :
    (c*z^2-c*z)*(q/z)+c*q ≤ c*z^2*(q/z) := by
  have hm : c*z ≤ c*z^2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hz)
  have he : c*z*(q/z) = c*q := by rw [mul_assoc,Nat.mul_div_cancel' hd]
  rw [Nat.sub_mul,he]
  exact (Nat.sub_add_cancel (he ▸ Nat.mul_le_mul_right (q/z) hm)).le

lemma fraction {R x y : ℕ}
    (hu : R + (c*z^2-c*z)*b*y ≤ c*z^2*b*x)
    (hy : (x-y)*z ≤ C*x) :
    R*z ≤ (C+1)*(c*z^2*b)*x := by
  have hv : R ≤ c*z*b*x + (c*z^2-c*z)*b*(x-y) := by
    rw [Nat.mul_sub]
    rw [Nat.sub_mul,Nat.sub_mul] at hu
    simp only [Nat.sub_mul]
    omega
  have hs := Nat.mul_le_mul_left ((c*z^2-c*z)*b) hy
  have hs' := hs.trans (Nat.mul_le_mul_right (C*x)
    (Nat.mul_le_mul_right b (Nat.sub_le (c*z^2) (c*z))))
  refine (Nat.mul_le_mul_right z hv).trans ?_
  rw [add_mul,mul_assoc ((c*z^2-c*z)*b)]
  refine (Nat.add_le_add_left hs' _).trans_eq ?_
  ring

lemma by_ratio {u v n : ℕ} (hd : z ∣ q) (h : u*z ≤ v*n) :
    u*q ≤ (v*(q/z))*n := by
  calc
    _ = u*z*(q/z) := by rw [mul_assoc,Nat.mul_div_cancel' hd]
    _ ≤ v*n*(q/z) := Nat.mul_le_mul_right _ h
    _ = _ := mul_right_comm .. 

theorem sample {F : G ι ℤ → (B → K) →ₗ[K] (V → K)} (hF : Smooth q c C F)
    (hq : 0 < q) (hz : 0 < z) (hC : C ≤ z) (hd : z ∣ q)
    (g : G ι ℤ) (e : Option ι) (t : ℤ) :
    cost (matrix (c*z^2) (q/z) t) (F ∘ line (c*z^2) (q/z) g e 0)
      (F ∘ line (c*z^2) (q/z) g e t) * q ≤
      (C+1)*(q/z) * (Fintype.card (Index (c*z^2) (q/z)) * Fintype.card B) := by
  obtain ⟨π,hπ⟩ := hF.sections
  obtain ⟨S,fS,hs,w,hw,hi,hx⟩ := hF.lines z hz hC hd g e
  have hm := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_of_dvd hq hd) 2)
  have hn := Nat.sub_le (c*z^2) (c*z)
  apply by_ratio hd
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← mul_assoc (C+1)]
  refine fraction ?_ hs
  refine apply_nodes t hn (shrink hz hd c) (hF.regular _ (hn.trans hm) _) (hF.regular _ hm _)
    _ _ π (fun _ => hπ _) (fun _ => hπ _) (fun i => w (node i)) (fun i => hw (node i))
      (fun i => hi (node i)) ?_ ?_
  · intro i a j k hk
    simpa only [Function.comp_apply,line,add_zero] using hx (node i) a (node j.1) k hk
  intro i a j k hk
  simpa only [Function.comp_apply,line,Int.cast_add] using hx (node i) a (node j.1+t) k hk

end
end SmoothSections
