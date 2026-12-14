import CrossingProof.AssemblyEdges
import CrossingProof.PanelCert
import CrossingProof.CutGoal
import CrossingProof.PriorityCoding
import CrossingProof.Weights

/- Chapter 8. §8.4. The retained information consists of the optional terminal, its bit, a bounded level and a vector of bounded integers. Both local certificates are read from a single neighborhood. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

set_option exponentiation.threshold 1200 in
def overhead (K e n Z d : ℕ) :=
  let p := (n+1)*(2*((K+1)*(2*Z+1)^d))
  let l := p*((n+n+2)^1000*(n+2)^e)
  (l*(l*4)^4+2)^K

set_option exponentiation.threshold 1200 in
lemma overhead_mono {e n' Z' d d' : ℕ}
    (i : n ≤ n') (j : Z ≤ Z') (k : d ≤ d') : overhead K e n Z d ≤ overhead K e n' Z' d' := by
  unfold overhead
  dsimp only
  gcongr <;> omega

variable [NeZero b] {U : Kit b D}
structure Reset (U : Kit b D) (rate K w Z n : ℕ) where
  well : Well U K w Z n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send : ∀ r i, max (send r i).1 (send r i).2 < 2^((K+1)*(2*w))
  max_clean : ∀ r, U.heat r = 0 → ∀ i, max (send r i).1 (send r i).2 < 2^(2*w)

namespace Reset
variable (p : Reset U rate K w Z n)
abbrev Profile (b : ℕ) (D : Type) (K Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K+1) × (D → (Finset.Icc (-(Z:ℤ)) (Z:ℤ)))

def profile (s : U.R) : Profile b D K Z :=
  (U.terminal s,U.bit s,⟨_,Nat.lt_succ_of_le (p.well.heat s)⟩,
    fun d => ⟨_,Finset.mem_Icc.mpr (abs_le.mp (p.well.charge s d))⟩)

abbrev Label := Profile b D K Z × p.cert.alphabet × p.sep.alphabet
def test (e : Env p.Label) : Prop :=
  p.cert.test (e.map fun y => (y.1.1,y.2.1)) ∧
  p.sep.test (e.map fun y => (p.cert.name y.2.1,y.2.2))
abbrev Tile := {e // p.test e}
abbrev data (r : p.Tile) := r.1.self.1
def terminal (r : p.Tile) := (p.data r).1
def name (r : p.Tile) := p.cert.name r.1.self.2.1
def part (r : p.Tile) := p.sep.key r.1.self.2.2
abbrev sock (r : p.Tile) := r.1.sock

def rule (r : p.Tile) : LocalRule where
  state := {s : U.R // p.profile s = p.data r}
  msg s := p.send s.1
  wt s := U.wt s.1
end Reset

end SumProductProof.Grammar

end

