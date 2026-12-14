import LayerTransfers
import LayerSize

/- Shared flags and powers chosen from an arbitrary fixed menu. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Shred
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}
open Menu
open scoped Pointwise

lemma flags {J : Type} (d : J → Finset S) (u : Finset J)
    (h : ∀ j ∈ u, (d j).Nonempty) :
    Shred w μ γ (∏ j ∈ u, flag (d j)) (fun i => (w i).tile (∏ j ∈ u, flag (d j))) u.card 0 := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero,Tariff.tile_one]
    exact one
  | @insert j u hj ih =>
    have v := (flagged (w:=w) (μ:=μ) (γ:=γ) (d j) (h j (Finset.mem_insert_self ..))).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,
        add_comm _ (1:ℝ)]
    simp_rw [Tariff.tile_mul]
    exact v

lemma of_power {B : Menu S} (h : B.Limited a) (u : x ∈ (B^n).val) :
    Shred w μ γ x (fun i => n*(w i) B) (n*a) 0 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at u
    simp only [u,Nat.cast_zero,zero_mul]
    exact one
  | succ n ih =>
    rw [pow_succ] at u
    obtain ⟨y,g,z,l,rfl⟩ := mem_mul.mp u
    have f : Shred w μ γ z (fun i => w i B) a 0 := by
      have r : ∀ i, (w i).cost z.read ≤ w i B := by
        intro i
        rw [Tariff.cost,Tile.make_read]
        exact (w i).given (Gives.of_mem l)
      simpa only [Tile.make_read] using (plain (γ:=γ) (μ:=μ) r (h z l))
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (ih g).mul f

lemma sent {B : Menu R} (v : R → S) (h : B.Limited a) (u : x ∈ (Menu.send v (B^n)).val) :
    Shred w μ γ x (fun i => n*(w i).pull v B) (n*a) 0 := by
  obtain ⟨y,g,rfl⟩ := Finset.mem_image.mp u
  apply Shred.send
  exact of_power h g

end
end Ledger.Shred
