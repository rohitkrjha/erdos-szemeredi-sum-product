import TraceTransfer

/- Chapter 7. When each letter of a finite dictionary meets its price bound, raise each to a common total length. The maximum over these equal-length options meets the same bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Filter Menu Dyad
open scoped Pointwise
variable {S : Type} {A B C : Menu S} {D E : Finset (ℕ × Tile S)}
    {m n p k : ℕ} {x y : Tile S} {ε : ℝ}

def packOptions (v : Finset (Tile S)) : Menu S := ⟨insert 1 v, Finset.insert_nonempty ..⟩

def Affordable (D : Finset (ℕ × Tile S)) (C : Menu S) :=
  ∀ d ∈ D, 0 < d.1 ∧ ∀ q : Tariff S, q.tile d.2 ≤ d.1*q C

lemma sim_of_prices (h : ∀ q : Tariff S, q A ≤ q B) : Sim A B := by
  rcases isEmpty_or_nonempty S with z|z
  · refine Sim.basic (fun x _ => ?_)
    rw [← Tile.make_read x]
    exact Built.pack.mp (Built.pure B (fun s => isEmptyElim s))
  exact Compare.everywhere (all_tariffs h)

lemma give_sized (e : Gives A x) (h : 0 < n) : Gives (A^n) x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [pow_succ]
  simpa using (Gives.minimum (A^j)).mul e

lemma Affordable.funded (h : Affordable D C) : ∃ U, Valid D U := by
  refine ⟨packOptions (D.image Prod.snd),fun d hd =>
    ⟨(h d hd).1,give_sized (.of_mem ?_) (h d hd).1⟩⟩
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd)

lemma Affordable.level (h : Affordable D C) :
    ∃ m : ℕ, 0 < m ∧ ∃ U, Valid (raised D m) U ∧ Sim U (C^m) := by
  let m := ∏ d ∈ D, d.1
  have hm : 0 < m := Finset.prod_pos fun d hd => (h d hd).1
  have divides (d) (hd : d ∈ D) : m / d.1 * d.1 = m :=
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem Prod.fst hd)
  let f (d : ℕ × Tile S) := d.2^(m/d.1)
  let U := packOptions (D.image f)
  refine ⟨m,hm,U,?_,sim_of_prices ?_⟩
  · rintro _ hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have a : Gives U (f d) :=
      .of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd))
    refine ⟨(h d hd).1,?_⟩
    have b := a.pow d.1
    dsimp only [f] at b
    rw [← pow_mul,divides d hd] at b
    exact b
  intro q
  refine q.upper (fun x hx => ?_)
  rcases Finset.mem_insert.mp hx with rfl|e
  · rw [Tariff.tile_one]
    exact q.positive _
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp e
  dsimp only [f]
  rw [q.tile_pow,q.power]
  refine (mul_le_mul_of_nonneg_left ((h _ hd).2 q) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc,← Nat.cast_mul,divides _ hd]

end Ledger

end

