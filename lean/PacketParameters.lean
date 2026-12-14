import SignPolarization
import MatrixRoutes

/- A single set of integer degree choices, independent of the
number of labels and the dimensions of the original probes. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace PacketParameters
noncomputable section
open Classical Finset ChartIndex WittChart SectionRoutes

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
  {C n t p u : ℕ} {β : ℝ}

def base (C : ℕ) := 400*(C+1)
def rate (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) := base C * slots ι
def size (ι : Type) [Fintype ι] := stepCount ι * (stepCount ι + 1)
def loss (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) := penalty ι (rate ι C)
def order (ι : Type) [Fintype ι] [DecidableEq ι] (n t : ℕ) := 2*n*(slots ι*t)
def count (ι : Type) [Fintype ι] [DecidableEq ι] (C t : ℕ) := rate ι C * t
def limit (ι : Type) [Fintype ι] (C : ℕ) := base C * size ι
def ratio (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) :=
  aspect ι (rate ι C) (size ι)

lemma base_pos (C : ℕ) : 2 ≤ base C := by unfold base; omega

lemma size_pos (ι : Type) [Fintype ι] : 0 < size ι := by
  unfold size stepCount
  positivity

lemma rate_ge (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) :
    2 ≤ rate ι C :=
  (base_pos C).trans (Nat.le_mul_of_pos_right _ (slots_pos ι))

lemma count_ge (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) (ht : 0 < t) :
    2 ≤ count ι C t := (rate_ge ι C).trans (Nat.le_mul_of_pos_right _ ht)

def plan (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) (ht : 0 < t) : Budget where
  q := count ι C t
  c := size ι
  C := loss ι C
  qpos := (by decide : 0 < 2).trans_le (count_ge ι C ht)
  cpos := size_pos ι

lemma allowance (ι : Type) [Fintype ι] [DecidableEq ι] (C n t : ℕ) :
    200 * (C * order ι n t) ≤ n * count ι C t := by
  unfold order count rate base
  rw [show 200 * (C * (2*n*(slots ι*t))) = n*(400*C*slots ι*t) by ring]
  gcongr
  omega

lemma degree (ι : Type) [Fintype ι] [DecidableEq ι] (C t : ℕ) :
    stepCount ι * (slots ι*t + (Dim ι+1)*count ι C t) ≤ size ι * count ι C t := by
  rw [size, mul_assoc, add_mul (stepCount ι) 1, one_mul, add_comm (_ * count ι C t) (count ι C t)]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  unfold count rate
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ ((by decide : 0 < 2).trans_le (base_pos C)))

lemma contain (ι : Type) [Fintype ι] [DecidableEq ι] (C t : ℕ) :
    stepCount ι * (slots ι*t) ≤ size ι * count ι C t :=
  (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (degree ι C t)

lemma room (hβ : β * limit ι C ≤ 1) (hu : (u:ℝ) ≤ β * n) (t : ℕ) :
    n*(slots ι*t)+u*(size ι*count ι C t) ≤ order ι n t := by
  have hl : u*limit ι C ≤ n := by
    have h : (u:ℝ)*limit ι C ≤ n :=
      calc _ ≤ β*n*limit ι C := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
           _ = (β*limit ι C)*n := by ring
           _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) hβ
    exact_mod_cast h
  rw [show u*(size ι*count ι C t) = u*limit ι C*(slots ι*t) by
    unfold limit count rate; ring, order, two_mul, add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _

lemma polynomial (ι : Type) [Fintype ι] [DecidableEq ι] (C t : ℕ)
    [Fact p.Prime] (hp : size ι * (count ι C t)^2 < p) :
    (large ι p (size ι * count ι C t)).card ≤ p^((1+Dim ι)*slots ι) := by
  apply (large_le _ _ _).trans
  rw [pow_mul,pow_add,pow_one]
  have hx : count ι C t ≤ (count ι C t)^2 := by nlinarith
  have hy := (Nat.mul_le_mul_left (size ι) hx).trans_lt hp
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hy) _

end
end PacketParameters
