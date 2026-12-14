import CrossingProof.LocalTables
import CrossingProof.Boundary
import CrossingStatement

/- Chapter 8. §8.2. Our replacement specifies the ordered tree itself along with its boundary identity. The dyadic bounds use the patch convention of OpenAI. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

namespace Map

/-- A drawing by single vertices, insertion along one exposed port and renaming.
    The inserted boundary replaces the attachment port in cyclic order. -/
inductive Tree : {V : Type} → Map V → List (Dart V) → Prop
  | node (k : ℕ) : Tree (⟨id,fun _ => rfl⟩ : Map Unit)
      ((List.ofFn (fun i : Port => ((),i))).take k)
  | insert {V W : Type} {A : Map V} {B : Map W} {C : Map (V ⊕ W)}
      {p : Dart V} {q : Dart W} {l r : List (Dart V)} {t : List (Dart W)}
      (a : Tree A (l++p::r)) (b : Tree B (q::t))
      (e : A.flip p = p) (f : B.flip q = q)
      (left : ∀ d, C.flip (onDart Sum.inl d) =
        if d = p then onDart Sum.inr q else onDart Sum.inl (A.flip d))
      (right : ∀ d, C.flip (onDart Sum.inr d) =
        if d = q then onDart Sum.inl p else onDart Sum.inr (B.flip d)) :
      Tree C (l.map (onDart Sum.inl) ++ t.map (onDart Sum.inr) ++ r.map (onDart Sum.inl))
  | rename {V W : Type} {A : Map V} {l : List (Dart V)} (a : Tree A l) (e : V ≃ W) :
      Tree (A.rename e) (l.map (onDart e))

end Map

abbrev Signal := ℕ × ℕ

namespace Patch

structure Piece (s : ℕ) where
  n : ℕ
  size : n ≤ 3*s
  G : Map (Fin n)
  rule : Fin n → LocalRule
  leg : Fin s → Dart (Fin n)
  inj : Function.Injective leg
  fixed : ∀ i, G.flip (leg i) = leg i
  preconn : G.Preconn
  disk : G.Disk (List.ofFn leg)
  tree : G.Tree (List.ofFn leg)
  e : ℤ

variable {s : ℕ}

def Piece.eval (p : Piece s) := p.G.partition p.rule p.leg

structure Piece.Bounds (p : Piece s) (K M L H w : ℕ) : Prop where
  lower : -(L:ℤ)*w ≤ p.e
  upper : p.e ≤ ((H:ℤ)+M)*w
  wide : ∀ v, (p.rule v).Small (1000*(K+1)*w)
  narrow : (-(L:ℤ)+M)*w < p.e → p.e < H*w → ∀ v, (p.rule v).Small (1000*w)

def CanExpand (K M L H w : ℕ) : Prop :=
  ∀ {V : Type} [Finite V], Nat.card V ≤ K → ∀ (G : Map V) (r : V → LocalRule),
    (∀ v, (r v).Small w) → ∀ {s : ℕ}, 0 < s → ∀ leg : Fin s → Dart V,
    Function.Injective leg → (∀ i, G.flip (leg i) = leg i) →
    ∃ (c : ℕ) (t : Fin c → Piece s), c ≤ 2^(2*w) ∧
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → Signal, (G.partition r leg x : ℝ) =
        ∑ i, (2:ℝ)^(t i).e * (t i).eval x

end Patch

def PatchRule : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ L H : ℕ, 2*M < L → 2*M < H →
    ∀ᶠ w in Filter.atTop, Patch.CanExpand K M L H w

end SumProductProof

end

