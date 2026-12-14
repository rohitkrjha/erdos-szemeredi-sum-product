import CrossingProof.InitialStage
import CrossingProof.Refresh
import CrossingProof.PanelRound

/- Chapter 8. §8.4. Refresh the labels for the entire family and make a fresh common gate. The strict drop in the quota leaves enough space for the old error plus the current round error. -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Plan

variable (p : Params) (m z t : ℕ) (s : Scale)
variable {X : Type} {b : X → ℕ} (S : ∀ a, Slab (b a))
variable {S}
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π

lemma advance {r : ℕ} (hr : r < s.T) (u : p.Stage m z t s S r)
    (hb : ∀ a, b a ≤ area m s r) (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r+2)^e) :
    Nonempty (p.Stage m z t s S (r+1)) := by
  have hw := π.basic_width r
  have hw4 : 4 ≤ width t s r := by have := p.kpos; omega
  have pos : 0 < width t s r := by omega
  choose L maps ready using fun a =>
    reset (u.well a) hw4 (hb a) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun a =>
    p.catalog (ready a) (π.patch _ (start_width t s r)) u.G
  let f a := choice (maps a)
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (width t s r) (p.quota z s r) u.G
    ok := p.gate_ok u.ok pos (π.depth_ok hr.le)
    U := fun a => (A a).output.full
    well := ?_
    invariant := ?_ }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 4).trans (by unfold dim; omega)
  · intro a
    unfold width cap area
    rw [pow_succ' (2^20:ℕ) r,pow_succ' (p.K+2) r,pow_succ' 12 r,
      mul_assoc (2^20:ℕ),mul_assoc (p.K+2),mul_assoc 12]
    exact (h a).well hw (π.buffer_le_cap hr.le)
  intro I _ a ha x j hj
  obtain ⟨value,budget⟩ := u.invariant a ha x j hj
  have bound := budget.of_proj (fun i => (f (a i)).toProj)
  have ht : 4*p.a*p.K*∑ i, b (a i) ≤ p.quota z s r :=
    (Nat.mul_le_mul_left _ ha).trans (π.terminals_le_quota r)
  have count : ∑ i, b (a i) ≤ p.quota z s r :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
  constructor
  · rw [← Kit.Refines.value (fun i => f (a i))] at value
    have drop := π.quota_drop hr
    exact value.trans_budget (Step.near (fun i => h (a i)) pos count u.ok bound) drop (by omega)
  rw [ite_eq_right (by omega)]
  exact Step.budgeted (fun i => h (a i)) pos ht (p.quota_step _ _ hr).le (π.depth_ok hr.le)

lemma iterate (sep : ∀ n, ∃ s : SepScheme n p.rate p.K, Nat.card s.alphabet ≤ (n+2)^e)
    (hb : ∀ a, 0 < b a) (hs : ∀ a, (S a).Small (s.B m) (s.B t))
    (r : ℕ) (hr : r ≤ s.T) : Nonempty (p.Stage m z t s S r) := by
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨scheme,h⟩ := sep (area m s r)
    refine π.advance hr u ?_ scheme h
    intro a
    have bnd : b a ≤ Nat.card (S a).V := by
      simpa using Nat.card_le_card_of_injective _ (S a).panel.root_injective
    apply (bnd.trans (hs a).size).trans
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

end SumProductProof.Grammar.Params.Plan

end

