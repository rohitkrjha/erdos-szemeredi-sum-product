import CrossingProof.GradedTests

/- Chapter 8. §8.3. Cost and width of intermediate labels. Equality includes the cost of reading the complete label. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Graded

variable {σ α β I : Type} {b : Budget} {S : Source σ} {n m l k : ℕ}
variable {c : Codec α} {d : Codec β} {P Q : σ → Prop}

namespace Access
variable {x y : σ → α}

lemma mono (h : Access S n c x) (e : n ≤ m) : Access S m c x :=
  ⟨h.len.trans (S.b.span_mono e),h.easy.mono (S.b.mono e)⟩
lemma prod {u : σ → β} (h : Access S n c x) (g : Access S m d u) :
    Access S (max n m + 1) (c.prod d) (fun s => (x s,u s)) := by
  have h' := S.b.add_two n m
  refine ⟨?_,(h.easy.mono (by omega)).prod (g.easy.mono (by omega))⟩
  rw [Codec.len_prod]
  exact (Nat.add_le_add h.len g.len).trans (S.b.widths n m)

lemma fst {p : σ → α × β} (h : Access S n (c.prod d) p) : Access S n c (fun s => (p s).1) :=
  ⟨le_trans (by rw [Codec.len_prod]; omega) h.len,h.easy.fst⟩
lemma snd {p : σ → α × β} (h : Access S n (c.prod d) p) : Access S n d (fun s => (p s).2) :=
  ⟨le_trans (by rw [Codec.len_prod]; omega) h.len,h.easy.snd⟩

lemma get [Finite I] {p : σ → I → α} (h : Access S n (Codec.pi fun _ : I => c) p) (i : I) :
    Access S n c (fun s => p s i) := by
  refine ⟨le_trans ?_ h.len,h.easy.apply i⟩
  exact Nat.card_le_card_of_injective (fun j => ⟨i,j⟩) (fun _ _ e => congrArg (fun z => z.2) e)
lemma eq (h : Access S n c x) (g : Access S m c y) :
    Query S (max n m + 1) (fun s => x s = y s) := by
  have e := S.b.mono (le_max_left n m)
  have f := S.b.mono (le_max_right n m)
  have u := h.len.trans (S.b.span_mono (le_max_left n m))
  exact ⟨(h.easy.eq g.easy).mono (S.b.cost (by omega) (by omega)).le⟩
lemma eq_const (h : Access S n c x) (a : α) : Query S (n+1) (fun s => x s = a) := by
  have u := h.len
  exact ⟨(h.easy.eq_const a).mono (S.b.cost (by omega) (by omega)).le⟩
lemma ite [DecidablePred P] (h : Query S n P) (g : Access S m c x) (a : Access S l c y) :
    Access S (max n (max m l) + 1) c (fun s => if P s then x s else y s) :=
  ⟨g.len.trans (S.b.span_mono (by omega)),(Codec.Easy.ite h.test g.easy a.easy).mono (S.b.add_three ..)⟩

end Access

end SumProductProof.Graded

end

