import CrossingProof.Totals

/- Chapter 8. §8.3. The position of a child is the first position after its parent and its earlier siblings’ subtrees. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

variable {s n : V → ℕ}

def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v) (i : Port) :=
  1 + ∑ j, if j < i then subpay G p s v j else 0

def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v,i)).1 = n v + start G p s v i

lemma prefix_exists (h : Valid G root p) (s : V → ℕ) : ∃ n, Prefix G root p s n := by
  let up v := G.flip (v,(p v).2)
  let F (n : V → ℕ) v := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n,hn,_⟩ := triangular (measure (fun x => depth (p x))).wf F (by
    intro v a b e
    unfold F
    split
    · rfl
    next g =>
      have lt := h.send_lt (v,(p v).2) ⟨mt (h.root_iff v).mpr g,rfl⟩
      rw [e (up v).1 lt])
  refine ⟨n,fun v => ⟨fun hv => (hn v).trans (ite_eq_left hv),?_⟩⟩
  intro i c
  have g := mt (h.root_iff (G.flip (v,i)).1).mp c.1
  have eq : up (G.flip (v,i)).1 = (v,i) := by simp [up,← c.2]
  exact (hn _).trans (by simp [F,g,eq])

lemma Prefix.unique (t : Prefix G root p s n) (h : Valid G root p)
    {m} (u : Prefix G root p s m) : n = m :=
  funext fun v => h.topDown (P:= fun y => n y = m y)
    (fun x e => ((t x).1 e).trans ((u x).1 e).symm)
    (fun x i c e => by rw [(t x).2 i c,(u x).2 i c,e]) v

lemma four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a+(1+∑ i, f i)) :
    ∃ i : Port, (let b := a + (1+∑ j, if j < i then f j else 0); b ≤ x ∧ x < b + f i) := by
  by_contra h
  have h0 := not_exists.mp h 0
  have h1 := not_exists.mp h 1
  have h2 := not_exists.mp h 2
  have h3 := not_exists.mp h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega

end SumProductProof.Separator.Parent

end

