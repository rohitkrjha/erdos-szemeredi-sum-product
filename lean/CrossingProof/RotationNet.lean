import CrossingProof.CyclicValues
import CrossingProof.DartChecks
import CrossingProof.Neighbors

/- Chapter 8. §8.3. Cut a face immediately after each marked terminal. A corner function constant along these cut faces has a balanced difference at each vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

open Function
variable {V : Type}

def rot : Equiv.Perm (Dart V) := (Equiv.refl V).prodCongr (Equiv.addRight 1)
def face (G : Map V) : Equiv.Perm (Dart V) := G.involutive.toPerm.trans rot
lemma rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl
lemma face_apply (G : Map V) (d : Dart V) : face G d = rot (G.flip d) := rfl

structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn

namespace Net
variable {b : ℕ} (N : Net V b)
def boundary := List.ofFn N.t
lemma mem (i) : N.t i ∈ N.boundary := List.mem_ofFn.mpr ⟨i,rfl⟩
lemma nodup : N.boundary.Nodup := List.nodup_ofFn.mpr N.inj
lemma fixed_of_mem (d : Dart V) (h : d ∈ N.boundary) : N.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact N.fixed i
lemma other {d} (h : d ∉ N.boundary) : N.g.flip d ∉ N.boundary := by
  intro e
  exact h (by rwa [← N.g.flip_flip d,N.fixed_of_mem _ e])

def edges : Submodule ℚ (Dart V → ℚ) where
  carrier := {x | ∀ d ∉ N.boundary, x (N.g.flip d) = -x d}
  zero_mem' := fun _ _ => by simp
  add_mem' ha hb := fun d e => by simp [ha d e,hb d e,add_comm]
  smul_mem' r _ ha := fun d e => by simp [ha d e]

def balance : N.edges →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]
lemma balanced (x : N.edges) :
    N.g.Flow N.boundary x.val ↔ N.balance x = 0 :=
  ⟨fun h => funext h.sum,fun h => ⟨fun v => congrFun h v,x.property⟩⟩

def faces : Submodule ℚ (Dart V → ℚ) where
  carrier := {c | ∀ d ∉ N.boundary, c (face N.g d) = c d}
  zero_mem' := fun _ _ => rfl
  add_mem' ha hb := fun d e => by simp [ha d e,hb d e]
  smul_mem' r _ ha := fun d e => by simp [ha d e]

lemma cross (c : N.faces) {d} (e : d ∉ N.boundary) : c.val (rot d) = c.val (N.g.flip d) := by
  simpa only [face_apply,flip_flip] using c.property _ (N.other e)
def deriv (c : Dart V → ℚ) (d : Dart V) := c (rot d) - c d
lemma flow (c : N.faces) : N.g.Flow N.boundary (deriv c.val) := by
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib,sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight 1) (fun p => c.val (v,p))
  intro d hd
  have e : c.val (rot (N.g.flip d)) = c.val d := c.property d hd
  rw [deriv,deriv,e,N.cross c hd,neg_sub]
end Net

end SumProductProof.Map.Euler

end

