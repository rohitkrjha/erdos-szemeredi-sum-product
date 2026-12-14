import CrossingProof.PanelNames

/- Chapter 8. §8.3. A permissible substitution preserves terminal occurrences, and every new flow pulls back with identical exposed values and identical area. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

structure Window (b k : ℕ) where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : Function.Injective stub
  fixed : ∀ i, G.flip (stub i) = stub i
  terminal : V → Option (Fin b)
  term_fixed : ∀ v, terminal v ≠ none → G.flip (v,0) = (v,0)
  sep : ∀ v, terminal v ≠ none → (v,0) ∉ Set.range stub

namespace Window
open SumProductProof.Map
attribute [instance] finite nonempty
variable {b k : ℕ}

inductive Subs (A : Window b k) : Window b k → Prop
  | refl : Subs A A
  | replace (B : Window b k) (old : ∀ v, A.terminal v = none) (new : ∀ v, B.terminal v = none)
      (lift : A.G.OpenLift (List.ofFn A.stub)) (disk : B.G.Disk (List.ofFn B.stub)) : Subs A B

structure Admissible (A : Window b k) (z : Fin b → Plane) (u : Dart A.V → Plane) : Prop where
  sum : ∀ v, ∑ i, u (v,i) = 0
  neg : ∀ d, d ∉ Set.range A.stub → (d.2 = 0 → A.terminal d.1 = none) → u (A.G.flip d) = -u d
  val : ∀ v i, A.terminal v = some i → u (v,0) = z i

variable {A B : Window b k} {z : Fin b → Plane}
lemma empty_iff (h : ∀ v, A.terminal v = none) {u : Dart A.V → Plane} :
    A.Admissible z u ↔ A.G.Flow (List.ofFn A.stub) u :=
  ⟨fun a => ⟨a.sum, fun d hd => a.neg d (by simpa using hd) (fun _ => h _)⟩,
   fun g => ⟨g.sum, fun d hd _ => g.neg d (by simpa using hd),by simp [h]⟩⟩

lemma Subs.pull (h : A.Subs B) {u : Dart B.V → Plane} (a : B.Admissible z u) :
    ∃ v, A.Admissible z v ∧ (∀ i, v (A.stub i) = u (B.stub i)) ∧ totalArea v = totalArea u := by
  cases h with
  | refl => exact ⟨_,a,fun _ => rfl,rfl⟩
  | replace B old new lift disk =>
    have g := (empty_iff new).mp a
    have hs := g.boundary_sum (List.nodup_ofFn.mpr B.inj) (by simp [B.fixed])
    obtain ⟨v,hv,eq,area⟩ := lift _ (by simp) hs
    rw [List.map_ofFn,List.map_ofFn] at eq
    exact ⟨v,(empty_iff old).mpr hv,congrFun (List.ofFn_injective eq),area.trans (disk u g).symm⟩

lemma Subs.exists_iff (h : A.Subs B) (j : Fin b) :
    (∃ v, B.terminal v = some j) ↔ ∃ v, A.terminal v = some j := by
  cases h with
  | refl => rfl
  | replace _ old new => simp [old,new]

lemma Subs.unique (h : A.Subs B) {j : Fin b}
    (u : ∀ v w, A.terminal v = some j → A.terminal w = some j → v = w) :
    ∀ v w, B.terminal v = some j → B.terminal w = some j → v = w := by
  cases h with
  | refl => exact u
  | replace _ _ new => simp [new]
end Window

end SumProductProof

end

