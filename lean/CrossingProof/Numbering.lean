import CrossingProof.Preorder

/- Chapter 8. §8.3. Every integer in a subtree's interval is attained. At the root this exhausts all vertices, so preorder names are distinct. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

variable {n s : V → ℕ}

lemma Prefix.window (a : Prefix G root p s n) (t : Totals G p (fun _ => 1) s)
    (x : ℕ) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with eq|strict
    · exact ⟨v,eq⟩
    rw [t v] at hi
    obtain ⟨i,b,c⟩ := four _ (subpay G p s v) _ strict hi
    change n v + start G p s v i ≤ x at b
    change x < n v + start G p s v i + subpay G p s v i at c
    have edge : child G p v i := by
      by_contra no
      rw [subpay,ite_eq_right no] at c
      omega
    rw [← (a v).2 i edge] at b c
    rw [subpay,ite_eq_left edge] at c
    refine ih _ ?_ b c
    change x - n _ < x - n _
    rw [(a v).2 i edge,start]
    omega

lemma Prefix.numbering [Fintype V] (a : Prefix G root p s n) (h : Valid G root p)
    (t : Totals G p (fun _ => 1) s) (u : ∃! v, root v = true) :
    Function.Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r,hr⟩ := u.exists
  have l := (a r).1 hr
  have b : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using t.root_val h u r hr
  choose f hf using fun i : Fin (Nat.card V) =>
    a.window t i.val r (by simp [l]) (by simpa [l,b] using i.isLt)
  have inj : Function.Injective f := fun i j e =>
    Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i,rfl⟩ := onto v
    obtain ⟨j,rfl⟩ := onto w
    rw [hf,hf] at e
    exact congrArg f (Fin.ext e)
  intro v
  obtain ⟨i,rfl⟩ := onto v
  rw [hf]
  exact i.isLt

end SumProductProof.Separator.Parent

end

