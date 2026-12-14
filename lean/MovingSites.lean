import PlaneSource

/- Two unit segments followed by the long segment. Distances and
charges use the given plane throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace Ledger.Placement
noncomputable section
open Classical
open Real (log exp)

variable [F : Drawing]

def pt (x y : ℝ) : Plane := x • axisX + y • axisY
def A := pt 0 0
def L (t : ℝ) := pt 1 t
def M (t : ℝ) := pt 2 t
def T (g : ℝ) := pt (2+g) 0
def sites (g t : ℝ) : Finset Plane := {T g,M t,L t,A}
def tri (t : ℝ) : Finset Plane := {A,M t,L t}
def pads (g t : ℝ) : Finset Plane := insert (M (2*t)) (insert (M 0) (insert (L 0) (sites g t)))
def fee (t : ℝ) := dist A (L t) + dist (M t) (L t)

variable {g t : ℝ}
@[simp] lemma amem : A ∈ sites g t := by simp [sites]
@[simp] lemma lmem : L t ∈ sites g t := by simp [sites]
@[simp] lemma mmem : M t ∈ sites g t := by simp [sites]
@[simp] lemma tmem : T g ∈ sites g t := by simp [sites]
lemma ne : (sites g t).Nonempty := ⟨_,amem⟩
lemma larger : sites g t ⊆ pads g t :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
lemma nonempty : (pads g t).Nonempty := ne.mono larger
@[simp] lemma apad : A ∈ pads g t := larger amem
@[simp] lemma lpad : L t ∈ pads g t := larger lmem
@[simp] lemma mpad : M t ∈ pads g t := larger mmem
@[simp] lemma tpad : T g ∈ pads g t := larger tmem
@[simp] lemma lflat : L 0 ∈ pads g t := by simp [pads]
@[simp] lemma mflat : M 0 ∈ pads g t := by simp [pads]
@[simp] lemma mtop : M (2*t) ∈ pads g t := by simp [pads]

lemma horiz (x y z : ℝ) : dist (pt x z) (pt y z) = |x-y| := by
  rw [pt,pt,dist_eq_norm,add_sub_add_right_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
  rw [show ‖axisX‖ = 1 from F.one_u,mul_one]

lemma vert (x y z : ℝ) : dist (pt x y) (pt x z) = |y-z| := by
  rw [pt,pt,dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
  rw [show ‖axisY‖ = 1 from F.one_v,mul_one]

@[simp] lemma LM (t : ℝ) : dist (L t) (M t) = 1 := by norm_num [L,M,horiz]
@[simp] lemma AL₀ : dist A (L 0) = 1 := by norm_num [A,L,horiz]
@[simp] lemma AM₀ : dist A (M 0) = 2 := by norm_num [A,M,horiz]

lemma MT₀ (hg : 1 ≤ g) : dist (M 0) (T g) = g := by
  rw [M,T,horiz,show 2-(2+g) = -g by ring, abs_neg,abs_of_nonneg (by linarith)]

lemma AT (hg : 1 ≤ g) : dist A (T g) = 2+g := by
  rw [A,T,horiz,zero_sub,abs_neg,abs_of_nonneg (by linarith)]

end
end Ledger.Placement
