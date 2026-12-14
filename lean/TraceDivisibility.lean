import TraceRing
import DyadicError

/- Chapter 7. Keep all evaluation coordinates together until the trace is taken. Products add the number of guaranteed factors of two. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

open Dyad
variable {n m : ℕ} {u v : Row d}

def Multiple (n : ℕ) (u : Row d) := ∃ x ∈ alg d, ∀ i, u i = box n * x i

lemma Multiple.zero (d n : ℕ) : Multiple n (0 : Row d) :=
  ⟨0,(alg d).zero_mem,by simp⟩

lemma Multiple.bare (h : u ∈ alg d) : Multiple 0 u :=
  ⟨u,h,by simp⟩

lemma Multiple.add (h : Multiple n u) (k : Multiple n v) : Multiple n (u+v) := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨y,hy,f⟩ := k
  exact ⟨x+y,(alg d).add_mem hx hy,fun i => by simp [e,f,mul_add]⟩

lemma Multiple.mul (h : Multiple n u) (k : Multiple m v) : Multiple (n+m) (u*v) := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨y,hy,f⟩ := k
  exact ⟨x*y,(alg d).mul_mem hx hy,fun i => by simp [e,f,Dyad.add]; ring⟩

lemma Multiple.scale (h : Multiple n u) (k : v ∈ alg d) : Multiple n (u*v) := by
  simpa using h.mul (Multiple.bare k)

lemma Multiple.int {z : ℤ} (h : (2:ℤ)^n ∣ z) : Multiple n (fun _ : Fin (d+1) => (z:ℝ)) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨(t:Row d),by simp,fun i => by simp [box]⟩

lemma Multiple.sum {I : Type} [Fintype I] (v : I → Row d) (h : ∀ i, Multiple n (v i)) :
    Multiple n (fun j => ∑ i, v i j) := by
  unfold Multiple at h
  choose x hx he using h
  refine ⟨∑ i, x i, (alg d).sum_mem (fun i _ => hx i), fun j => ?_⟩
  simp only [he,Finset.sum_apply,Finset.mul_sum]

lemma Multiple.trace (h : Multiple n u) : ∃ z : ℤ, ∑ i, u i = box n * z := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨z,hz⟩ := integral hx
  exact ⟨z,by simp only [e,← Finset.mul_sum,hz]⟩

end Ledger.Lift

end

