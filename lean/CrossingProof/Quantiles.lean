import CrossingProof.Histogram

/- Chapter 8. §8.3. The k-th report is the key at position ceil((k+1)d/64). Multiplicities count parallel edges, and an empty row has a prescribed report. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {M : ℕ}

abbrev Trial := Fin 64

def Hit (i : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (left mass : ℕ) :=
  (d = 0 → x = i) ∧ (d ≠ 0 → 64*left < (k.val+1)*d ∧ (k.val+1)*d ≤ 64*(left+mass))

variable (w : Fin M → ℕ)

def below (x : Fin M) := ∑ j, if j < x then w j else 0

lemma inclusive (x : Fin M) : below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below,show w x = ∑ j, if j = x then w j else 0 by simp,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> omega

lemma prior {x y : Fin M} (h : x < y) : below w x + w x ≤ below w y := by
  rw [inclusive]
  exact sum_le_sum fun j _ => by split_ifs <;> omega

lemma locate {n : ℕ} (hn : 0 < n) (t : Fin M) (h : n ≤ 64*(below w t+w t)) :
    ∃ x, 64*below w x < n ∧ n ≤ 64*(below w x+w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    by_cases e : 64*below w t < n
    · exact ⟨t,e,h⟩
    have pos : 0 < t.val := by
      by_contra no
      have a : below w t = 0 := sum_eq_zero fun _ _ => ite_eq_right (by omega)
      omega
    let y : Fin M := ⟨t.val-1,by omega⟩
    have : y.val = t.val-1 := rfl
    apply ih y (by omega)
    rw [inclusive,show (∑ j, if j ≤ y then w j else 0) = below w t from
      sum_congr rfl fun _ _ => if_congr (by omega) rfl rfl]
    omega

lemma hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit,hd]
  let t : Fin M := ⟨M-1,by have := i.isLt;omega⟩
  have ht : t.val = M-1 := rfl
  have last : below w t + w t = ∑ j, w j := by
    rw [inclusive]
    exact sum_congr rfl fun j _ => ite_eq_left (by omega)
  have pos := Nat.pos_of_ne_zero hd
  obtain ⟨x,a,b⟩ := locate w (n:=(k.val+1)*(∑ j,w j)) (by positivity) t
    (by rw [last];exact Nat.mul_le_mul_right _ k.isLt)
  refine ⟨x,⟨fun z => (hd z).elim,fun _ => ⟨a,b⟩⟩,?_⟩
  intro y h
  obtain ⟨u,v⟩ := h.2 hd
  rcases lt_trichotomy y x with g|g|g
  · have := prior w g;omega
  · exact g
  have := prior w g;omega

def quantile (i : Fin M) (k : Trial) := (hit w i k).exists.choose

lemma hit_iff (i x : Fin M) (k) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun g => (hit w i k).unique g (hit w i k).exists.choose_spec,
    fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩

end SumProductProof.Separator

end

