import LayerProducts

/- Products add the lower bounds for integral divisibility. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Shred
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}

lemma mul (h : Shred w μ γ x c a n) (g : Shred w μ γ y e b m) :
    Shred w μ γ (x*y) (c+e) (a+b) (n+m) := by
  obtain ⟨U,rfl,u,k,t⟩ := h
  obtain ⟨V,rfl,v,l,s⟩ := g
  refine ⟨U.pair V,rfl,fun i => ?_,k+l,fun d => (t d).some.pair (s d).some⟩
  rw [pow_add]
  exact mul_dvd_mul (u i.1) (v i.2)

lemma one : Shred w μ γ 1 0 0 0 := by
  apply plain (U:=Pack.idle S)
  · intro i
    simp [Tariff.cost]
  change Arch (1 : Unit → ℤ) 0
  simp [Arch,weight_eq]

lemma power (h : Shred w μ γ x c a n) (k : ℕ) :
    Shred w μ γ (x^k) (fun i => k*c i) (k*a) (k*n) := by
  induction k with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact one
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    simp_rw [add_mul,one_mul]
    exact ih.mul h

lemma prod {J : Type} {f : J → Tile S} (u : Finset J)
    (h : ∀ j ∈ u, Shred w μ γ (f j) c a n) :
    Shred w μ γ (∏ j ∈ u, f j) (fun i => u.card*c i) (u.card*a) (u.card*n) := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact one
  | @insert j u hj ih =>
    have e := (h j (Finset.mem_insert_self ..)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,Nat.succ_mul,Nat.cast_succ,
      Nat.add_comm (_*n) n,add_mul,one_mul,add_comm (_*a) a]
    simp_rw [add_mul,one_mul,add_comm (_ * c _) (c _)]
    exact e

end
end Ledger.Shred
