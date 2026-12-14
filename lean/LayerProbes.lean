import GradeByCount
import LayerTransfers

/- The three arrays which control every grouped summand. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Fork
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}
variable {p q : Tariff S} {T : Pack S} (f : Fork p T)

def Reads (q : Tariff S) (c μ : ℝ) : Prop :=
  q.val T.B f.E ≤ ↑(c - q.tile (flag f.D) + μ) ∧
  q.val T.B f.Z ≤ ↑(c - q.tile (flag f.D) - μ*(f.b-1:ℝ))

def probes : Finset (Pack S) :=
  {Pack.letter T.B f.error,Pack.letter T.B f.main,(flag f.D).read}

lemma free (v : Tariff R) (r : R) :
    f.Reads (v.pull (fun _ => r)) 0 0 := by
  have eq := v.at_one_site r (flag f.D).read
  rw [Tariff.cost,Tile.make_read] at eq
  simp [Reads,eq,Tariff.live _ _ f.error,Tariff.live _ _ f.main,v.at_one_site]

lemma read_of_probes (h : ∀ W ∈ f.probes, a*q.cost W ≤ p.cost W + 1) (ha : 0 < a) :
    f.Reads q ((p.cost T-7)/a) (f.beta/a) := by
  have l := h (flag f.D).read (by simp [probes])
  simp only [Tariff.cost,Tile.make_read] at l
  have e := f.feeE
  have z := f.feeZ
  rw [p.live _ f.error,WithBot.coe_le_coe] at e
  rw [p.live _ f.main,WithBot.coe_le_coe] at z
  unfold Reads
  rw [q.live _ f.error,q.live _ f.main,WithBot.coe_le_coe,WithBot.coe_le_coe]
  have d := h (Pack.letter T.B f.error) (by simp [probes])
  have g := h (Pack.letter T.B f.main) (by simp [probes])
  constructor
  · field_simp
    linarith only [d,l,e]
  field_simp
  linarith only [g,l,z]

lemma shred (h : ∀ i, f.Reads (w i) (c i) (μ i)) :
    Shred w μ f.gamma (Tile.make T) c (-90) 1 := by
  refine ⟨T,rfl,fun i => by simpa using f.even i,1,fun n =>
    ⟨⟨Fin (n+1),by simp,f.m^n,pow_pos f.pos _,f.part,f.grade,
      f.assemble n,fun j i => f.part_cost j (h i).1 (h i).2,f.part_size⟩⟩⟩

end
end Ledger.Fork
