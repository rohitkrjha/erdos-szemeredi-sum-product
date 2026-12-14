import CrossingProof.Sockets

/- Chapter 8. §8.4. The local edge agreement test reconstructs the actual neighborhood. If all signed port colors are distinct they force the entire pairing. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable {K K' X : Type*} {V W : Type}

lemma Map.Match.unique {s : Dart V → Socket K} {G H : Map V} (h : G.Match s) (k : H.Match s)
    (inj : Function.Injective s) : G = H := Map.ext (funext fun d => inj ((h d).trans (k d).symm))
lemma Map.Match.rename {s : Dart V → Socket K} {G : Map V} (h : G.Match s) (e : V ≃ W) :
    (G.rename e).Match (s ∘ onDart e.symm) := by
  intro d
  simpa [Map.rename_flip,onDart] using h (onDart e.symm d)

variable {A : Type}
def Env.sock (e : Env A) (i : Port) : Socket (Dart A) := ((e.self,i),e.nbr i)
lemma Map.match_env_of (G : Map V) (f : V → A) :
    G.Match (onPorts Env.sock (G.env f)) := by
  intro d
  simp [onPorts,Env.sock]
lemma Map.match_env {G : Map V} {e : V → Env A} :
    G.Match (onPorts Env.sock e) ↔ ∀ v, e v = G.env (fun x => (e x).self) v := by
  constructor
  · intro h v
    exact Env.ext rfl (funext fun i => congrArg Prod.fst (h (v,i)).symm)
  intro h
  let f v := (e v).self
  have eq : e = G.env f := funext h
  rw [eq]
  exact G.match_env_of f

end SumProductProof

end

