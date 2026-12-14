import CrossingProof.PanelContract

/- Chapter 8. §8.4. A record identifier, eight endpoint fields, terminal, input bit, level, integer contributions and signed weight. The identifier retains multiplicity even for states with identical fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

abbrev Interval (Z : ℕ) := ↥(Finset.Icc (-(Z:ℤ)) (Z:ℤ))
abbrev Payload (b : ℕ) (D : Type) (c Z : ℕ) :=
  Option (Fin b) × Bool × Fin (c+1) × (D → Interval Z) × Interval 1
abbrev Block (b : ℕ) (D : Type) (c Z u : ℕ) :=
  Fin (2^u) × (Port → Socket (Fin (2^u))) × Payload b D c Z

def dataSize (b d c Z : ℕ) := (b+1)*(2*((c+1)*((2*Z+1)^d*3)))
lemma interval_card (Z : ℕ) : Nat.card (Interval Z) = 2*Z+1 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]
  omega

lemma block_card (b : ℕ) (D : Type) [Finite D] (c Z u : ℕ) :
    Nat.card (Block b D c Z u) = 2^(9*u)*dataSize b (Nat.card D) c Z := by
  unfold Block Payload dataSize
  simp only [Nat.card_prod,Nat.card_fun,Nat.card_fin,interval_card,show Nat.card Bool = 2 by simp,
    show Nat.card (Option (Fin b)) = b+1 by simp]
  rw [← mul_assoc,← pow_add,← pow_mul,← pow_add,show u+(u+u)*4 = 9*u by omega]

variable {b : ℕ} {D : Type} (L : Kit b D)
structure Fields (c Z u : ℕ) where
  label : L.R ↪ Fin (2^u)
  name : L.K ↪ Fin (2^u)
  level : ∀ r, L.heat r ≤ c
  amount : ∀ r d, |L.charge r d| ≤ Z

namespace Fields
variable {L} {c Z u : ℕ} (f : Fields L c Z u)
def block (r : L.R) : Block b D c Z u :=
  (f.label r,fun i => (f.name (L.sock r i).1,f.name (L.sock r i).2),L.terminal r,L.bit r,
    ⟨_,Nat.lt_succ_of_le (f.level r)⟩,fun d => ⟨_,Finset.mem_Icc.mpr (abs_le.mp (f.amount r d))⟩,
    ⟨L.wt r,Finset.mem_Icc.mpr (abs_le.mp (by simpa using L.cheap r))⟩)

lemma block_injective : Function.Injective f.block :=
  fun _ _ e => f.label.injective (congrArg Prod.fst e)

lemma balance_iff (r s : L.R) (i j : Port) :
    (f.block r).2.1 i = ((f.block s).2.1 j).swap ↔ L.sock r i = (L.sock s j).swap := by
  simp [block,Prod.ext_iff,f.name.injective.eq_iff]
end Fields

end SumProductProof.Grammar

end

