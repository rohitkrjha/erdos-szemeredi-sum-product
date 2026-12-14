import CrossingProof.PanelVerification
import CrossingProof.PanelCert
import CrossingProof.SumLabels
import CrossingProof.NameLabels

/- Chapter 8. §8.3. The unique radius-one certificate for panel membership and distinct names, assuming precisely one terminal zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}
variable (N : NameScheme M) (S : SumScheme M 5)

set_option exponentiation.threshold 1200 in
def cert (b : ℕ) [NeZero b] : PanelCert M b where
  alphabet := alphabet N S b
  finite := inferInstance
  card := card N S
  test e := Fill N S e ∧ Accept N S e
  name a := N.name a.1
  valid {V} _ G t hm h := by
    let _ := Fintype.ofFinite V
    obtain ⟨c,g,u⟩ := fill_unique N S G t (h.each 0) hm h.preconn
    have a := ((fill_sound N S G t (h.each 0) c g).2.2).mp h
    exact ⟨c,fun v => ⟨g v,a v⟩,fun y hy => u y fun v => (hy v).1⟩
  sound {V} _ G t hr c hc := by
    let _ := Fintype.ofFinite V
    obtain ⟨i,m,e⟩ := fill_sound N S G t hr c (fun v => (hc v).1)
    exact ⟨e.mpr (fun v => (hc v).2),i,m⟩
  rooted G t c hc v := by
    obtain ⟨w,h⟩ := N.rooted G (root ∘ t) (fun x => (c x).1)
      (fun x => (hc x).1.names) v
    exact ⟨w,of_decide_eq_true h⟩

def panel_certificate (M b : ℕ) [NeZero b] : PanelCert M b :=
  cert (Separator.Parent.nameScheme M) (Separator.Parent.sumScheme M 5) b

end SumProductProof.PanelChecker

end

