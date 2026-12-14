import KernelLaws
import LocalFactors

/- Passing to merged sites preserves separate linear maps. Injective placements reflect the same condition. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S T X Y : Type} {B : Board S X} {C : Board S Y}
    {x : X → ℚ} {y : Y → ℚ}

lemma At.forward {s : S} {f : X → ℚ} (h : B.At s f) (g : S → T) :
    (B.map g).At (g s) f := fun a b k => h a b (k s rfl)

lemma Pure.forward (h : B.Pure x) (g : S → T) :
    (B.map g).Pure x := by
  obtain ⟨D,c,f,hf,hx⟩ := h.factors
  rw [show x = fun z => c * ∏ t ∈ D, f t z from funext hx]
  exact ((B.map g).pure_const c).mul
    (Pure.prod (fun i _ => ((hf i).forward g).pure))

lemma Pure.reflect {g : S → T} (hg : Function.Injective g)
    (h : (B.map g).Pure x) : B.Pure x := by
  obtain ⟨D,c,f,hf,hx⟩ := h.factors
  rw [show x = fun z => c * ∏ t ∈ D, f t z from funext hx]
  apply (B.pure_const c).mul
  apply Pure.prod
  intro t _
  by_cases k : ∃ s, g s = t
  · obtain ⟨s,rfl⟩ := k
    apply At.pure (s:=s)
    intro a b r
    exact hf _ _ _ (fun i hi => (hg hi).symm ▸ r)
  intro s a b
  have u (a b : X) : f t a = f t b := hf t _ _ (fun i hi => (k ⟨i,hi⟩).elim)
  exact congrArg₂ (· * ·) (u _ _) (u _ _)

lemma send_pair (B : Board S X) (C : Board S Y) (g : S → T) :
    (B.prod C).map g = (B.map g).prod (C.map g) := by
  ext
  simp only [rel_map,rel_prod,forall_and]

lemma Res.forward (h : B.Res x C y) (g : S → T) :
    (B.map g).Res x (C.map g) y := by
  obtain ⟨u,hu,hx⟩ := h
  exact ⟨u,by rw [← send_pair];exact hu.forward g,hx⟩

lemma Res.reflect {g : S → T} (hg : Function.Injective g)
    (h : (B.map g).Res x (C.map g) y) : B.Res x C y := by
  obtain ⟨u,hu,hx⟩ := h
  rw [← send_pair] at hu
  exact ⟨u,hu.reflect hg,hx⟩


end
end Ledger.Board
