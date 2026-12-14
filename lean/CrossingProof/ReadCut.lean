import CrossingProof.OneVertex

/- Chapter 8. §8.2. Tree tables with one distinguished output port. The input order is a sublist of the polygon sites. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {w s d : ℕ}

def Decoder (l : List (Fin s)) (M : Bdy w s → Label d → ℤ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List (Dart V)),
    A.Good (p::t) ∧ (∀ v, (A.rule v).Small (3*d+2*w)) ∧
    (∀ a, A.msg a p ∈ Set.range (@diag d)) ∧
    t.length = l.length ∧ Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, A.eval (p::t) (diag i::l.map (encode x)) = M x i

namespace Decoder
open Node

lemma leaf (k : Fin s) (g : Msg w → Label d → ℤ) (h : ∀ x i, |g x i| ≤ 1) :
    Decoder [k] (fun x i => g (x k) i) := by
  let f : Msg w × Label d → List Signal := fun a => [diag a.2,send a.1]
  have emb : Function.Injective f := by
    intro a b e
    have p := List.cons.inj e
    exact Prod.ext (send_inj (List.cons.inj p.2).1) (diag_inj p.1)
  have c : Nat.card (Msg w × Label d) ≤ 2^(3*d+2*w) := by
    simp only [Msg,Label,Nat.card_prod,Nat.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ok (a : Msg w × Label d) : ∀ i ∈ f a, Fits (3*d+2*w) i := by
    simp only [f,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact (fits_diag _).mono (by omega)
    exact (fits_send _).mono (by omega)
  let u := Function.uncurry g
  refine ⟨Unit,inferInstance,box f u,port 0,[port 1],good f u (k:=2) (by decide),
    small f u c ok (fun a => h _ _),fun a => ⟨(a ()).2,rfl⟩,rfl,by simp,?_⟩
  exact fun x i => eval f u (k:=2) (by decide) (fun _ => rfl) emb (x k,i)

abbrev Triple (d : ℕ) := Label d × Label d × Label d
def outputs (a : Triple d) := [diag a.1,diag a.2.1,diag a.2.2]

lemma output_inj : Function.Injective (@outputs d) := by
  intro a b h
  simp only [outputs,List.cons.injEq,diag_inj.eq_iff,and_true] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

lemma join_width (g : Label d → Label d → Label d → ℤ) (h : ∀ i j k, |g i j k| ≤ 1)
    (w : ℕ) : ∀ v, ((box outputs (fun a : Triple d => g a.2.1 a.2.2 a.1)).rule v).Small
      (3*d+2*w) := by
  refine small _ _ ?_ ?_ (fun a => h _ _ _)
  · simp only [Triple,Label,Nat.card_prod,Nat.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro a i hi
  simp only [outputs,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> exact (fits_diag _).mono (by omega)

end Decoder

end SumProductProof.Patch

end

