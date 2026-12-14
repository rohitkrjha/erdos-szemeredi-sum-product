import RestoringShortWords
import UniformPowerLetters

/- A batched simulation followed by a bounded list of exact expansions. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

open Filter
variable {ε δ : ℝ}

lemma Approx.convert_cost {U : Pack S} {k l : ℕ} (q : Approx D n U.B U.x (a+1) b r)
    (hs : 0 ≤ s) (hr : r*s ≤ box k)
    (t : ∀ y, Outputs D n U.B y → Combo E m U.B y s)
    (hl : ∀ {Y : Type} [Finite Y] {Q : Board S Y} {y}, Outputs E m Q y →
      ∀ j, |(y j:ℝ)| ≤ box l) :
    Approx E m U.B U.x a (a+1+k+l+b+1) (r*s) := by
  let V := Pack.idle S
  have h : V.Small 0 := by
    intro i
    change |((1:ℤ):ℝ)| ≤ box 0
    simp
  have p : ∀ y, Outputs D n U.B y → Combo E m (U.B.prod V.B) (tmul y V.x) s := by
    intro y hy
    simpa only [Nat.add_zero,mul_one] using
      (t _ hy).join (Combo.unit (Outputs.identity E) le_rfl)
  have a := Approx.attach (c:=0) (a:=a) q h hs hr p (fun _ hv => hl hv)
  exact a.same (V:=U.pair V) (Tile.make_eq.mpr U.pair_idle).symm

lemma rate_split (ε : ℝ) (m i : ℕ) :
    exp (ε/2*m*i) * exp (ε/2*m)^i = exp (ε*↑(m*i)) := by
  rw [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_mul]
  congr 1
  ring

theorem Batches.of_pieces {C L : Menu S} (hd : Valid D A) (he : 0 < ε)
    (hm : 0 < m) (ha : Menu.Raises A C m) (h : Sim C L)
    (k : Menu.Pieces L (B^m) (exp (ε/2*m))) (a : ℕ) :
    Batches D B ε a := by
  obtain ⟨E,hE,b,hb⟩ := h _ (hd.raised ha) (ε/2*m) (by positivity) (a*m+1)
  obtain ⟨F,hF,hg⟩ := Combo.given hE k hm (Real.exp_pos _).le
  obtain ⟨l,hl⟩ := hF.output_bound
  obtain ⟨K,hK⟩ := rate_bound ε
  refine ⟨m,hm,F,hF,a*m+K*m+l*m+b+2,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with i hi hp x hx U hu
  have hw : Word (raised D m) i (Tile.make U) := hu.symm ▸ hx.raised m
  have u := hi _ U.B U.x (outputs_pack.mpr hw)
  have ho : a*(m*i)+1 ≤ (a*m+1)*i := by rw [Nat.succ_mul,← Nat.mul_assoc];omega
  have q := u.weaken (Finset.Subset.refl E) ho le_rfl le_rfl
  have ht := hK (m*i)
  rw [← rate_split] at ht
  have v := Approx.convert_cost (U:=U) q (by positivity) ht (fun _ g => hg g)
    (l:=l*(m*i)) (fun {_ _ _ _} => hl)
  rw [rate_split] at v
  refine v.weaken (Finset.Subset.refl F) le_rfl ?_ le_rfl
  simp only [Nat.add_mul,← Nat.mul_assoc]
  omega

end
end Ledger
