import CrossingProof.BasicCodes
import CrossingProof.Neighbors

/- Chapter 8. §8.3. Encoding a neighborhood by a vertex label and four pairs consisting of a neighbor and a return port. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {c : Codec α} {d : Codec β} {x y : σ → α}

namespace Codec
abbrev port : Codec Port := fin 4
def env (c : Codec α) : Codec (Env α) :=
  (c.prod (Codec.pi fun _ => c.prod port)).equiv Env.equiv

lemma len_port : port.len = 2 := by rw [port,len_fin]; decide
lemma fast_port : port.Fast w 3 where
  len_le := by rw [len_port]; decide
  test := by
    refine (Test.const True).congr fun u => ?_
    exact iff_of_true trivial ((range_fin (m:=4) u).mpr (Nat.ofBits_lt_two_pow u))

lemma Fast.env (h : c.Fast w k) : c.env.Fast w (5*k+24) := by
  have r := (h.prod (.pi fun _ : Port => h.prod fast_port)).equiv Env.equiv
  exact r.mono (by rw [Nat.card_fin]; omega)

variable {u : σ → Env α}
lemma Easy.self (h : c.env.Easy w S k u) : c.Easy w S k (fun s => (u s).self) :=
  (easy_equiv_iff.mp h).fst
lemma Easy.nbr (h : c.env.Easy w S k u) (i : Port) :
    (c.prod port).Easy w S k (fun s => (u s).nbr i) := (easy_equiv_iff.mp h).snd.apply i
lemma easy_env_iff :
    c.env.Easy w S k u ↔ c.Easy w S k (fun s => (u s).self) ∧
      ∀ i, (c.prod port).Easy w S k (fun s => (u s).nbr i) := by
  refine ⟨fun g => ⟨g.self,g.nbr⟩,fun ⟨a,g⟩ => ?_⟩
  exact a.prod (Easy.pi g)
lemma len_env : c.env.len = c.len + 4*(c.len+2) := by
  change (c.prod (Codec.pi fun _ : Port => c.prod port)).len = _
  simp [len_prod,len_pi,Port]
  decide

end Codec

end SumProductProof

end

