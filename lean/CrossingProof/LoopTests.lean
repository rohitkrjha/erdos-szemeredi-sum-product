import CrossingProof.DirectedEdges

/- Chapter 8. §8.2. Absorb loops at their own vertices and use one directional test on each remaining edge. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {V : Type} [Fintype V] {s w N : ℕ} {X : Space}
    (G : Map V) (pos : V → ℕ) (leg : Fin s → Dart V)

def loopTest (m : Dart V → Signal) :=
  ∀ d, d ∉ Set.range leg → (G.flip d).1 = d.1 → m d = (m (G.flip d)).swap

omit [Fintype V] in
lemma loop_stable {m : Dart V → X.el → Signal} (l : ∀ d, Local (pos d.1) (m d)) :
    Stable (fun x => loopTest G leg (fun d => m d x)) := by
  intro s x y h k d a b
  beta_reduce
  rw [l d,l (G.flip d),b]
  split
  · exact h _ a b
  exact k _ a b

lemma directed (hp : Function.Injective pos) (hf : ∀ i, G.flip (leg i) = leg i)
    (m : Dart V → Signal) (x : Fin s → Signal) :
    G.Matched leg x m ↔
      ((∀ d ∈ forward G pos, m d = (m (G.flip d)).swap) ∧ (∀ i, m (leg i) = x i))
        ∧ loopTest G leg m := by
  constructor
  · intro a
    have t (d) (hd : d ∉ Set.range leg) : m d = (m (G.flip d)).swap := by
      rw [a.flip d hd,Prod.swap_swap]
    refine ⟨⟨fun d h => t d ?_,a.leg⟩,fun d e _ => t d e⟩
    rintro ⟨i,rfl⟩
    rw [forward_iff,hf] at h
    exact (lt_irrefl _) h
  rintro ⟨⟨k,p⟩,z⟩
  refine ⟨fun d hd => ?_,p⟩
  rcases lt_trichotomy (pos d.1) (pos (G.flip d).1) with u|u|u
  · exact (congrArg Prod.swap (k d ((forward_iff ..).mpr u))).symm
  · exact (congrArg Prod.swap (z d hd (hp u.symm))).symm
  have h := k (G.flip d) (by rw [forward_iff,G.flip_flip];exact u)
  rwa [G.flip_flip] at h

lemma wireframe (hp : Function.Injective pos) (hs : ∀ v, s ≤ pos v) (hn : ∀ v, pos v < N)
    (hi : Function.Injective leg) (hf : ∀ i, G.flip (leg i) = leg i) (hN : s ≤ N)
    (m : Dart V → X.el → Signal) (a : ∀ d, Local (pos d.1) (m d))
    (c : ∀ d, Alphabet (m d) w) (b : Fin s → X.el → Signal) (hb : ∀ i, Local i.val (b i)) :
    ∃ (W : Web N X) (P : X.el → Prop), Stable P ∧
      (∀ x, W.Ok x ∧ P x ↔ G.Matched leg (fun i => b i x) (fun d => m d x)) ∧
      ∀ i, W.cost (inc i) ≤ 4*w := by
  obtain ⟨L,A,t,e,h⟩ := (Web.blank N X).links (forward G pos) (fun d => pos d.1)
    (fun d => pos (G.flip d).1) m (fun d x => (m (G.flip d) x).swap)
    (fun _ _ => hn _) (fun _ _ => hn _) (fun d _ => a d)
    (fun d _ => (a _).post Prod.swap) (fun d _ => c d)
  obtain ⟨W,B,r,v,k⟩ := L.links Finset.univ (fun i => pos (leg i).1)
    (fun i => i.val) (fun i => m (leg i)) b (fun _ _ => hn _) (fun i _ => i.isLt.trans_le hN)
    (fun _ _ => a _) (fun i _ => hb i) (fun _ _ => c _)
  refine ⟨W,_,(r.and t).and (loop_stable G pos leg a),fun x => ?_,fun i => ?_⟩
  · rw [directed G pos leg hp hf,← and_assoc,← and_assoc,v]
    have f := e x
    rw [and_iff_right (Web.blank_ok _)] at f
    simp only [Finset.mem_univ,forall_const]
    tauto
  rw [k,h,Web.blank_cost,zero_add,← mul_add,mul_comm 4]
  exact Nat.mul_le_mul_left _ (load_bound G pos leg hp hs hi hf i)

end SumProductProof.Patch

end

