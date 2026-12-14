import PriceLayers

/- Layer multiplication preserves the same grade coefficient at every price. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}

def unzipPower {X Y : Type} (n : ℕ) :
    (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
  ⟨fun f => (Prod.fst ∘ f, Prod.snd ∘ f),fun t i => (t.1 i,t.2 i),fun _ => rfl,fun _ => rfl⟩

lemma unzip_rel (s : S) (x y : Fin n → U.X × V.X) :
    ((U.B.prod V.B).pow n).rel s x y ↔
    ((U.B.pow n).prod (V.B.pow n)).rel s (unzipPower n x) (unzipPower n y) :=
  ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
    fun h i => ⟨h.1 i,h.2 i⟩⟩

lemma Arch.rename {X Y : Type} [Finite X] [Finite Y] {f : X → ℤ}
    (h : Arch f a) (t : Y ≃ X) : Arch (f ∘ t) a := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [Arch,weight_eq] at h ⊢
  exact (Equiv.sum_comp t (fun x => (f x:ℝ)^2)).le.trans h

lemma Layer.pair (u : Layer w μ γ U c a k n) (v : Layer w μ γ V e b m n) :
    Nonempty (Layer w μ γ (U.pair V) (c+e) (a+b) (k+m) n) := by
  let f (ij : u.J × v.J) := tmul (u.term ij.1) (v.term ij.2) ∘ unzipPower n
  refine ⟨⟨u.J × v.J,?_,u.d*v.d,mul_pos u.pos v.pos,f,
    fun ij => u.grade ij.1 + v.grade ij.2,?_,?_,?_⟩⟩
  · rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul u.small v.small
  · funext z
    change Fin n → U.X × V.X at z
    have p := congrFun u.total (unzipPower n z).1
    have q := congrFun v.total (unzipPower n z).2
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at p q
    change ((↑(u.d*v.d):ℤ) * ∏ i, U.x (z i).1 * V.x (z i).2) = (∑ ij, f ij) z
    rw [Nat.cast_mul,Finset.prod_mul_distrib,mul_mul_mul_comm,Finset.sum_apply,
      Fintype.sum_prod_type]
    have r := congrArg₂ (· * ·) p q
    rw [Finset.sum_mul_sum] at r
    exact r
  · rintro ⟨j,h⟩ i
    apply le_trans ((w i).book.val_eq (e:=unzipPower n) (unzip_rel (U:=U) (V:=V))
      (x:=tmul (u.term j) (v.term h)) (fun _ => rfl)).le
    apply le_trans ((w i).book.product (u.cost j i) (v.cost h i))
    exact WithBot.coe_le_coe.mpr (by simp only [Pi.add_apply,Int.cast_add]; linarith)
  rintro ⟨i,j⟩
  apply (((u.size i).tmul (v.size j)).rename (unzipPower n)).mono
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast u.pos.ne') (by exact_mod_cast v.pos.ne'),
    Int.cast_add]
  linarith

end
end Ledger
