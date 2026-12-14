import SeriesOverlays
import TwoLetters
import WordParts

/- The price of an entire group of words of weight j uses one
product budget. No exponential loss in term count occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} {B : Board S X} {n : ℕ}
def indexOfWord (u : Fin n → Bool) : Fin (n+1) := ⟨counts u, Nat.lt_succ_of_le (counts_le u)⟩

abbrev wordsOf (j : Fin (n+1)) := {u : Fin n → Bool // indexOfWord u = j}

lemma word_arrangement (B : Board S X) (x y : X → ℤ)
    {j : Fin (n+1)} (u : wordsOf j) :
    ∃ f : (Fin n → X) → (Fin j.val → X) × (Fin (n-j.val) → X),
      (B.pow n).Local ((B.pow j.val).prod (B.pow (n-j.val))) f ∧
      ∀ z, strand x y u.val z = tmul (tpow y j.val) (tpow x (n-j.val)) (f z) := by
  let q : Fin n → Prop := fun i => u.val i = true
  have h : Fintype.card {i // q i} = j.val := by
    rw [Fintype.card_subtype, Finset.card_filter]
    exact congrArg Fin.val u.property
  have h' : Fintype.card {i // ¬q i} = n-j.val := by
    rw [Fintype.card_subtype_compl, h, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq h).symm
  let d := (Fintype.equivFinOfCardEq h').symm
  refine ⟨fun z => (fun k => z (e k).val,fun k => z (d k).val),
    fun _ _ _ hr => ⟨fun k => hr (e k).val,fun k => hr (d k).val⟩,fun z => ?_⟩
  rw [strand,← Fintype.prod_subtype_mul_prod_subtype q]
  simp only [tmul_apply,tpow_apply]
  congr 1
  · refine Eq.trans (b:=∏ i : {i // q i}, y (z i.val)) ?_
      (Equiv.prod_comp e (fun i => y (z i.val))).symm
    exact Finset.prod_congr rfl (fun i _ => congrFun (ite_eq_left i.property) _)
  · refine Eq.trans (b:=∏ i : {i // ¬q i}, x (z i.val)) ?_
      (Equiv.prod_comp d (fun i => x (z i.val))).symm
    exact Finset.prod_congr rfl (fun i _ => congrFun (ite_eq_right i.property) _)

variable [Finite X] {H : Book S} {D : Finset S}
    {x y : X → ℤ} {p : ℕ} {a b u v ρ : ℝ}

lemma Budget.by_count (hD : D.Nonempty) (hs : B.supp ⊆ D) (j : Fin (n+1))
    (hx : Budget H p ρ (B.pow (n-j.val)) (tpow x (n-j.val)) a u)
    (hy : Budget H p ρ (B.pow j.val) (tpow y j.val) b v) :
    Budget H p ρ (B.pow n) (∑ w : wordsOf j, strand x y w.val)
      (b+a+n*H.toll D) (v+u) := by
  choose f hf he using fun w : wordsOf j => word_arrangement B x y w
  have hc : log (Finset.univ : Finset (wordsOf j)).card ≤ n * log 2 := by
    rw [Finset.card_univ, Fintype.card_subtype]
    exact card_log_bound _
  rw [Book.toll,mul_left_comm (n:ℝ)]
  exact (hy.product hx).overlay hD ((B.supp_pow n).trans hs) Finset.univ f
    (fun i _ => hf i) (fun z => by simp only [Finset.sum_apply,he]) hc


end
end Ledger
