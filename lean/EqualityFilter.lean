import LocalWeights

/- An exact equality filter funded by one common index. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Menu
variable {S X I J : Type} {U V : Pack S} {n m : ℕ}
variable [Finite J] [Nonempty J] {P : Board S X} {u : J → S}

lemma Board.LocalWeight.filter {f : X → ℤ} (a : P.LocalWeight f)
    (e : P.supp ⊆ Set.range u) (b : ∀ x, |f x| ≤ m) :
    (Board.shared u (Fin (2*m+1))).Res (Ledger.shared J (Fin (2*m+1)) ℚ)
      P (fun x => if f x = 0 then 1 else 0) := by
  obtain ⟨v,hv⟩ := extract_int m
  let g (i : Fin (2*m+1)) (x : X) := v i * node i ^ f x
  have z : (fun x => if f x = 0 then 1 else 0) = ∑ i, g i := by
    funext x
    rw [Finset.sum_apply]
    exact (hv _ (b x)).symm
  rw [z]
  exact Board.Res.pure_label e (fun i => (P.pure_const (v i)).mul (a.pow (node_pos i)))

omit [Finite J] [Nonempty J] in
lemma Board.Res.weight [Finite I] [Finite X] {Q : Board S I} {f : I → ℚ} {g : X → ℚ}
    (a : Q.Res f P g) {w : X → ℤ} (h : P.LocalWeight w) {r : ℚ} (hr : 0 < r) :
    Q.Res f P (fun x => g x * r ^ w x) :=
  a.trans (Board.res_pull_mul (B:=P) g (f:=id) (fun _ _ _ h => h) (h.pow hr))


end
end Ledger
