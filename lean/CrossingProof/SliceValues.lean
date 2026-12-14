import CrossingProof.BasisRows
import CrossingProof.Slices

/- Chapter 8. §8.2. Integer spanning of summary vectors and lifting to rectangular slices. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {X T : Type} [Fintype T] {b d : ℕ}

lemma signed_family [Fintype X] (f : X → T → ℤ) (h : ∀ x i, |f x i| ≤ 2^b)
    (a : (b+d+2)*Fintype.card T ≤ 2^d) :
    ∃ (I : Type) (_ : Fintype I) (rep : I → X), Fintype.card I ≤ 2^d ∧
      ∀ x, ∃ c : I → ℤ, (∀ i, |c i| ≤ 1) ∧ ∀ t, f x t = ∑ i, f (rep i) t * c i := by
  obtain ⟨S,hS,hu,g⟩ := signed_basis (Finset.univ.image f)
  choose rep _ e using fun i : ↥S => Finset.mem_image.mp (hS i.property)
  have card : Fintype.card S ≤ 2^d := by rw [Fintype.card_coe];exact max_rows f h a S hS hu
  refine ⟨S,inferInstance,rep,card,fun x => ?_⟩
  obtain ⟨L,hl,R,hr,eq⟩ := g _ (Finset.mem_image_of_mem f (Finset.mem_univ x))
  let c (i : S) : ℤ := (if i.val ∈ L then 1 else 0) - (if i.val ∈ R then 1 else 0)
  refine ⟨c,?_,fun t => ?_⟩
  · intro i
    unfold c
    split_ifs <;> norm_num
  rw [rewrite_subset hl,rewrite_subset hr,← Finset.sum_sub_distrib,← S.sum_attach] at eq
  rw [eq,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e]
  simp [c,Pi.sub_apply,ite_apply,mul_sub]

variable {w s : ℕ} {τ : Bdy w s → ℤ} {l : List (Fin s)}

lemma spanning (p : T → Bdy w s → ℤ)
    (hp : ∀ x, τ x = ∑ t, p t x) (hb : ∀ t x, |p t x| ≤ 2^b)
    (hr : ∀ t x y, p t (splice l x y) * p t (splice l y x) = p t x * p t y)
    (a : (b+d+2)*Fintype.card T ≤ 2^d) : Spanned τ d l := by
  let z (t : T) := if h : ∃ x, p t x ≠ 0 then h.choose else default
  let f (x : Bdy w s) (t : T) := p t (splice l x (z t))
  obtain ⟨I,_,r,hI,e⟩ := signed_family f (fun _ _ => hb ..) a
  apply Spanned.pad r hI
  intro x
  obtain ⟨c,hc,g⟩ := e x
  refine ⟨c,hc,fun y => ?_⟩
  simp only [hp,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases u : ∃ x, p t x ≠ 0
  · have ne : p t (z t) ≠ 0 := by simpa only [z,dite_eq_left u] using u.choose_spec
    have key (v : Bdy w s) :
        p t (splice l v y) * p t (z t) = f v t * p t (splice l (z t) y) := by
      rw [← hr]
      have a : splice l (splice l v y) (z t) = splice l v (z t) := by
        funext i; by_cases k : i ∈ l <;> simp [splice,k]
      have b : splice l (z t) (splice l v y) = splice l (z t) y := by
        funext i; by_cases k : i ∈ l <;> simp [splice,k]
      rw [a,b]
    apply mul_right_cancel₀ ne
    rw [key,g,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_right_comm _ (c i) _,← key,mul_right_comm]
  push Not at u
  simp [u]

end SumProductProof.Patch

end

