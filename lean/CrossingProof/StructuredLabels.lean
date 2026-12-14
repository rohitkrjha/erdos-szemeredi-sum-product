import CrossingProof.LabelTests

/- Chapter 8. §8.3. Cost of accessing and validating paired values and indexed arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {c : Codec α} {d : Codec β} {x y : σ → α}

namespace Codec

lemma Easy.fst {p : σ → α × β} (h : (c.prod d).Easy w S k p) :
    c.Easy w S k (fun s => (p s).1) := fun i => h (.inl i)
lemma Easy.snd {p : σ → α × β} (h : (c.prod d).Easy w S k p) :
    d.Easy w S k (fun s => (p s).2) := fun i => h (.inr i)
lemma Easy.prod {z : σ → β} (h : c.Easy w S k x) (g : d.Easy w S k z) :
    (c.prod d).Easy w S k (fun s => (x s,z s)) := by
  rintro (i|j)
  · exact h i
  · exact g j

lemma Fast.prod (h : c.Fast w k) (g : d.Fast w l) : (c.prod d).Fast w (k+l+1) where
  len_le := by rw [len_prod]; exact (Nat.add_le_add h.len_le g.len_le).trans (by omega)
  test := by
    let u (t : (c.prod d).idx → Bool) i := t (Sum.inl i)
    let v (t : (c.prod d).idx → Bool) j := t (Sum.inr j)
    refine ((h.check_input u (fun _ => .coord _)).and
      (g.check_input v (fun _ => .coord _))).congr ?_
    intro t
    constructor
    · rintro ⟨⟨a,e⟩,⟨b,f⟩⟩
      refine ⟨(a,b),funext ?_⟩
      rintro (i|j)
      · exact congrFun e i
      · exact congrFun f j
    · rintro ⟨p,rfl⟩
      exact ⟨⟨p.1,rfl⟩,⟨p.2,rfl⟩⟩

variable {A : I → Type} {e : ∀ i, Codec (A i)}
lemma len_pi [Fintype I] : (pi e).len = ∑ i, (e i).len := Nat.card_sigma

variable [Finite I]
lemma Easy.apply {u : σ → ∀ i, A i} (h : (Codec.pi e).Easy w S k u) (i : I) :
    (e i).Easy w S k (fun s => u s i) := fun j => h ⟨i,j⟩
lemma Easy.pi {u : ∀ i, σ → A i} (h : ∀ i, (e i).Easy w S k (u i)) :
    (Codec.pi e).Easy w S k (fun s i => u i s) := fun ij => h ij.1 ij.2

lemma Fast.pi (h : ∀ i, (e i).Fast w k) : (Codec.pi e).Fast w (Nat.card I*(k+1)) where
  len_le := by
    let _ := Fintype.ofFinite I
    rw [len_pi]
    calc
      _ ≤ ∑ _ : I, (k+1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans (Nat.le_succ _)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  test := by
    let read (i : I) (t : (Codec.pi e).idx → Bool) j := t ⟨i,j⟩
    apply (Test.all (fun i => (h i).check_input (read i) (fun _ => .coord _))).congr
    intro t
    constructor
    · intro hs
      choose a ha using hs
      exact ⟨a,funext fun ij => congrFun (ha ij.1) ij.2⟩
    · rintro ⟨a,rfl⟩ i
      exact ⟨a i,rfl⟩

end Codec

end SumProductProof

end

