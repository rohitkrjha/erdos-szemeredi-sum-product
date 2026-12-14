import PriceSplit

/- Polynomially many integer arrays with opposite bounds for cost and real size. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}

structure Layer (w : I → Tariff S) (μ : I → ℝ) (γ : ℝ)
    (U : Pack S) (c : I → ℝ) (a : ℝ) (k n : ℕ) where
  J : Type
  [finite : Fintype J]
  small : Fintype.card J ≤ (n+1)^k
  d : ℕ
  pos : 0 < d
  term : J → (Fin n → U.X) → ℤ
  grade : J → ℤ
  total : (d:ℤ) • tpow U.x n = ∑ j, term j
  cost : ∀ j i, (w i).val (U.B.pow n) (term j) ≤ ↑(n*c i - μ i*grade j)
  size : ∀ j, Arch (term j) (log d + n*a + γ*grade j)

attribute [instance] Layer.finite

def Shred (w : I → Tariff S) (μ : I → ℝ) (γ : ℝ)
    (x : Tile S) (c : I → ℝ) (a : ℝ) (l : ℕ) : Prop :=
  ∃ U : Pack S, Tile.make U = x ∧ (∀ i, (2:ℤ)^l ∣ U.x i) ∧
    ∃ k : ℕ, ∀ n : ℕ, Nonempty (Layer w μ γ U c a k n)

lemma Layer.weaken (u : Layer w μ γ U c a k n)
    (h : ∀ i, c i ≤ e i) (g : a ≤ b) : Nonempty (Layer w μ γ U e b k n) :=
  ⟨{ u with
    cost := fun j i => (u.cost j i).trans (WithBot.coe_le_coe.mpr
      (by gcongr; exact h i))
    size := fun j => (u.size j).mono (by gcongr) }⟩

lemma Shred.mono (u : Shred w μ γ x c a n)
    (h : ∀ i, c i ≤ e i) (g : a ≤ b) (r : m ≤ n) : Shred w μ γ x e b m := by
  obtain ⟨U,s,v,k,t⟩ := u
  exact ⟨U,s,fun i => (pow_dvd_pow 2 r).trans (v i),k,fun d => (t d).some.weaken h g⟩

lemma Shred.plain (h : ∀ i, (w i).cost U ≤ c i) (hu : Arch U.x a) :
    Shred w μ γ (Tile.make U) c a 0 := by
  refine ⟨U,rfl,by simp,0,fun n => ⟨⟨Unit,by simp,1,by decide,
    fun _ => tpow U.x n,fun _ => 0,by simp,?_,?_⟩⟩⟩
  · intro _ i
    simp only [Int.cast_zero,mul_zero,sub_zero]
    apply (w i).book.power_le
    rw [Tariff.to_book,Tariff.known]
    exact WithBot.coe_le_coe.mpr (h i)
  intro _
  simpa using hu.tpow n

end
end Ledger
