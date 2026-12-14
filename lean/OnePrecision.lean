import ExtraCost

/- Chapter 7. A single batched simulation at the required precision suffices. Eliminate any extra supply copies by exact coordinate expansion and round once. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {g : Stretch i}
    {A B : Menu R} {C D : Menu S} {a b : ℝ} {n m : ℕ}

open Filter Dyad
variable {J : Finset (ℕ × Tile S)} {ε : ℝ} {L : Menu S}

def Prepared (J : Finset (ℕ × Tile S)) (B : Menu S) (ε : ℝ) (a : ℕ) :=
  ∃ E, Valid E B ∧ ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, Run J E n (a*n) (b*n) (exp (ε*n))

lemma Prepared.finish {p : ℕ} (q : Prepared (raised J m) L (ε/2*m) (p*m+1))
    (hm : 0 < m) (h : Pieces L (C^m) (exp (ε/2*m))) :
    Batches J C ε p := by
  obtain ⟨E,hE,b,hb⟩ := q
  obtain ⟨F,hF,hg⟩ := Combo.given hE h hm (Real.exp_pos _).le
  obtain ⟨l,hl⟩ := hF.output_bound
  obtain ⟨K,hK⟩ := rate_bound ε
  refine ⟨m,hm,F,hF,p*m+K*m+l*m+b+2,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with j hj hp x hx U hu
  have hw : Word (raised J m) j (Tile.make U) := hu.symm ▸ hx.raised m
  have e := hj _ U.B U.x (outputs_pack.mpr hw)
  have z : p*(m*j)+1 ≤ (p*m+1)*j := by rw [Nat.succ_mul,← Nat.mul_assoc]; omega
  have t := hK (m*j)
  rw [← rate_split] at t
  have v := Approx.convert_cost (U:=U) (e.weaken (Finset.Subset.refl E) z le_rfl le_rfl)
    (by positivity) t (fun _ g => hg g) (l:=l*(m*j)) (fun {_ _ _ _} => hl)
  rw [rate_split] at v
  refine v.weaken (Finset.Subset.refl F) le_rfl ?_ le_rfl
  simp only [Nat.add_mul,← Nat.mul_assoc]
  omega

end Ledger

end

