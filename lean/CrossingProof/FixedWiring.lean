import CrossingProof.RealizePart
import CrossingProof.UniqueParts
import CrossingProof.ContractWindows

/- Chapter 8. §8.4. Fix the representation by parts and the matching between exposed ports. Statistics add over parts. A single wiring suffices for computing the old weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}

structure Exhibit (L : CutDeck b D rate cap) (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : flat (Multiset.tab d) = c.rows
  φ : Stubs (arity d) → Stubs (arity d)
  inv : Involutive φ
  fits : Fits φ (stubs d)
attribute [instance] Exhibit.finite

lemma exhibit (c : L.Cfg x) : Nonempty (L.Exhibit c) := by
  obtain ⟨m,h⟩ := cover c
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab m
  have a := (bal_flat f).mp (h.symm ▸ c.valid.bal)
  obtain ⟨φ,inv,fit⟩ := (inBal_tab _).mp a
  exact ⟨⟨I,f,h,φ,inv,fit⟩⟩

def Desc.value (d : L.Desc) : (Fin d.k → Socket ℕ) → ℤ := d.W.part d.rule
namespace Exhibit
variable {c : L.Cfg x} (P : L.Exhibit c)

lemma valid : L.Valid x (flat (Multiset.tab P.d)) := P.rows.symm ▸ c.valid
lemma inj : Injective P.d := desc_injective P.d P.valid
lemma tab : Multiset.tab (present P.d) = c.rows := (tab_present _).trans P.rows
lemma tab_unique {p : Multiset L.Desc} (hp : flat p = c.rows) :
    p = Multiset.tab P.d := (unique P.valid (P.rows.trans hp.symm)).symm

abbrev disk := glue (windows P.d) P.φ P.inv
lemma realized : P.disk.Match (onPorts L.sock (present P.d)) := glue_match P.d P.inv P.fits
lemma panel : P.disk.Panel (terminals (windows P.d)) :=
  by rw [← terminal_present]; exact (c.valid.sound P.tab P.realized).2
lemma stubs_inj : Injective (stubs P.d) :=
  (c.valid.sock_inj P.tab).comp (embedStub_injective (windows P.d))

lemma size : ∑ i, (P.d i).size = c.rows.card := by
  rw [← P.rows,flat,Multiset.card_bind,Multiset.map_tab,Multiset.sum_tab]
  rfl
lemma parts : Fintype.card P.I ≤ c.rows.card := by
  rw [← P.size]
  simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ => show 1 ≤ (P.d i).size from
    (P.d i).size_pos
lemma terms : ∑ i, (P.d i).terms = b := by
  apply Eq.trans _ c.valid.terms
  rw [← P.rows,flat,Knit.terms_bind,Multiset.map_tab,Multiset.sum_tab]
lemma mass (q : ℕ) : ∑ i, (P.d i).mass q = L.mass q c.rows := by
  rw [← P.rows,flat,Knit.mass_bind,Multiset.map_tab,Multiset.sum_tab]
lemma cost : ∑ i, (P.d i).cost = L.cost c.rows := by
  rw [← P.rows,flat,Knit.cost_bind,Multiset.map_tab,Multiset.sum_tab]

lemma bound : rate * ∑ i, (P.d i).k ≤ c.rows.card := by
  let key := L.part ∘ present P.d
  have cut := (L.guarantee (P.tab.symm ▸ c.valid) P.realized).2
  have lim := cut.bound 0 P.panel.sparse
  rw [mul_zero,add_zero] at lim
  obtain ⟨e,_⟩ := stub_bijective (windows P.d)
    (p:=fun d => key d.1 ≠ key (P.disk.flip d).1)
    (fun i t => (L.outer_iff P.realized _).symm.trans (cross P.d i t))
  have count : P.disk.cross key = ∑ i, (P.d i).k := by
    rw [Map.cross,← Nat.card_congr e,Nat.card_sigma]
    simp [arity]
  rw [← count,← P.tab,Multiset.card_tab]
  exact lim

abbrev Data (l : ℕ) := Boundary P.φ l
lemma data_card (l : ℕ) : Fintype.card (P.Data l) ≤ 2^(2*l * ∑ i, (P.d i).k) :=
  Boundary.card ..
lemma weight {l : ℕ} (h : ∀ r, (L.rule r).Small l) :
    L.weight c = ∑ y : P.Data l, ∏ i, (P.d i).value (y.get i) :=
  deck_factor (windows P.d) P.inv L.toDeck c P.tab P.realized (fun _ => h _)
end Exhibit

end SumProductProof.Grammar.CutDeck

end

