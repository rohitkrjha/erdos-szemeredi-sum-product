import IntegerBook

/- Combine integral approximations at a finite family of pairwise
coprime moduli. A single choice of coefficients works in every coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X I : Type} {s : Finset I} {m : I → ℕ} {c : ℝ}
  {H : Book S} {B : Board S X} {D : Finset S} {x : X → ℤ}

lemma coefficients (hm : ∀ i ∈ s, m i ≠ 0)
    (hc : (↑s : Set I).Pairwise (Function.onFun Nat.Coprime m)) :
    ∃ a : I → ℤ, ∀ i ∈ s, ∀ j, a j ≡ (if j = i then 1 else 0) [ZMOD m i] := by
  refine ⟨fun j => (Nat.chineseRemainderOfFinset (fun i => if j = i then 1 else 0)
    m s hm hc).val,?_⟩
  intro i hi j
  have h := (Nat.chineseRemainderOfFinset (fun i => if j = i then 1 else 0)
    m s hm hc).property i hi
  apply Int.modEq_iff_dvd.mpr
  simpa only [apply_ite (Nat.cast : ℕ → ℤ),Nat.cast_one,Nat.cast_zero] using h.dvd

theorem combine {z : I → X → ℤ} (hm : ∀ i ∈ s, m i ≠ 0)
    (hc : (↑s : Set I).Pairwise (Function.onFun Nat.Coprime m))
    (hz : ∀ i ∈ s, ∀ u, (m i:ℤ) ∣ x u - z i u) :
    ∃ a : I → ℤ, ∀ u, ((∏ i ∈ s, m i:ℕ):ℤ) ∣ x u - (∑ i ∈ s, a i • z i) u := by
  obtain ⟨a,ha⟩ := coefficients hm hc
  refine ⟨a,fun u => ?_⟩
  rw [Nat.cast_prod,Finset.sum_apply]
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    have e : Nat.gcd (m i) (m j) = 1 := hc hi hj hij
    have h := Nat.gcd_eq_gcd_ab (m i) (m j)
    rw [e,Nat.cast_one] at h
    exact ⟨(m i).gcdA (m j),(m i).gcdB (m j),by rw [mul_comm,mul_comm _ (m j : ℤ)]; exact h.symm⟩
  intro i hi
  have hi' := Int.ModEq.sum (s:=s) (fun j _ => (ha i hi j).mul_right (z j u))
  have hn : ∑ j ∈ s, (a j • z j) u ≡ z i u [ZMOD m i] := by
    simpa [ite_mul,hi] using hi'
  exact Int.modEq_iff_dvd.mp (hn.trans (Int.modEq_iff_dvd.mpr (hz i hi u)))

variable [Finite X]
lemma Book.scale_le {b : ℝ} (h : H.val B x ≤ ↑b) (a : ℤ) :
    H.val B (a • x) ≤ ↑b := by
  by_cases ha : a = 0
  · simp [ha]
  exact (H.scale B x ha).le.trans h

theorem book_crt (hD : D.Nonempty) (hL : B.supp ⊆ D) (hm : ∀ i ∈ s, m i ≠ 0)
    (hc : (↑s : Set I).Pairwise (Function.onFun Nat.Coprime m))
    (hz : ∀ i ∈ s, ∃ y : X → ℤ, (∀ u, (m i:ℤ) ∣ x u - y u) ∧ H.val B y ≤ ↑c) :
    ∃ y : X → ℤ, (∀ u, ((∏ i ∈ s, m i:ℕ):ℤ) ∣ x u-y u) ∧
      H.val B y ≤ ↑(c+H.width D*log s.card) := by
  choose! z hv hp using hz
  obtain ⟨a,ha⟩ := combine hm hc hv
  exact ⟨_,ha,H.total hD hL s (fun i => a i • z i)
    (fun i hi => Book.scale_le (hp i hi) _)⟩

end
end Ledger
