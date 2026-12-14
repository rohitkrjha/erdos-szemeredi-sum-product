import KeyDecomposition

/- A fixed support and fixed archimedean exponent suffice on arbitrarily high powers. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S X Y : Type} [Finite X] [Finite Y] {P : Board S X} {p : Tariff S}
  {x y z : X → ℤ} {a b c d : ℝ} {n m k : ℕ}

lemma Book.real_power (H : Book S) (P : Board S X) (hx : x ≠ 0) (n : ℕ) :
    H.real (P.pow n) (tpow x n) = n * H.real P x := by
  apply WithBot.coe_eq_coe.mp
  rw [← H.val_eq_real _ (tensor_nonzero hx n),H.power,H.val_eq_real _ hx,
    ← WithBot.coe_nsmul,nsmul_eq_mul]

lemma many_splits [Nonempty S] (u : ¬ Tested p.book) :
    ∃ (D : Finset S) (a : ℝ), D.Nonempty ∧ 0 ≤ a ∧ ∀ n, 0 < n → Nonempty (Split p D n a) := by
  unfold Tested at u
  push Not at u
  obtain ⟨X,_,B,T,ht,m,hm,h⟩ := u
  obtain ⟨a,ha,l⟩ := Arch.exists_rate T
  let D := insert (Classical.arbitrary S) B.finite_supp.toFinset
  have hd : D.Nonempty := Finset.insert_nonempty ..
  have hs : B.supp ⊆ D := fun x hx => Finset.mem_insert_of_mem
    (B.finite_supp.mem_toFinset.mpr hx)
  refine ⟨D,a,hd,ha,?_⟩
  intro n hn
  obtain ⟨E,Z,e,k,c⟩ := h n
  rw [← Nat.cast_pow] at e
  refine create_split (tensor_nonzero ht n) hd ((B.supp_pow n).trans hs) hn
    (pow_pos hm n) ha (l.tpow n) e ?_ ?_
  · rw [Nat.cast_pow,Real.log_pow,← mul_sub_one]
    exact k
  rw [p.book.real_power _ ht,← mul_sub_one]
  exact c


end
end Ledger
