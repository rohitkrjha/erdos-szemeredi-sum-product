import PriceHomogeneity
import RationalNodes

/- Integer weights that separate into contributions from individual sites. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S X J : Type} {P : Board S X} {f g : X → ℤ} {s : S}

def LocalWeight (P : Board S X) (f : X → ℤ) :=
  ∀ s x y, f x + f y = f (P.replace s x y) + f (P.replace s y x)

lemma At.weight (h : P.At s f) : P.LocalWeight f := by
  intro t x y
  by_cases e : s = t
  · subst t
    rw [h _ _ (P.part ..),h _ _ (P.part ..),add_comm]
  rw [h _ _ (P.rest e ..),h _ _ (P.rest e ..)]

lemma LocalWeight.add (a : P.LocalWeight f) (b : P.LocalWeight g) :
    P.LocalWeight (fun x => f x + g x) := by
  intro s x y
  linarith only [a s x y,b s x y]

lemma LocalWeight.sub (a : P.LocalWeight f) (b : P.LocalWeight g) :
    P.LocalWeight (fun x => f x - g x) := by
  intro s x y
  linarith only [a s x y,b s x y]

lemma LocalWeight.sum [Fintype J] {v : J → X → ℤ} (h : ∀ j, P.LocalWeight (v j)) :
    P.LocalWeight (fun x => ∑ j, v j x) := by
  intro s x y
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => h j s x y

lemma LocalWeight.pow (a : P.LocalWeight f) {r : ℚ} (hr : 0 < r) :
    P.Pure (fun x => r ^ f x) := by
  intro s x y
  rw [← zpow_add₀ hr.ne',← zpow_add₀ hr.ne',a s x y]


end
end Ledger.Board
