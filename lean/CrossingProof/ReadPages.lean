import CrossingProof.PageMembers

/- Chapter 8. §8.7. The pages determine the profile by membership alone. The proof needs neither a sorting convention for different keys nor an order on the rows in the multiset. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

lemma in_data (k : B.A.Key) (j : B.Job) :
    (k,j) ∈ p.data ↔ Sum.inl (B.mark k j) ∈ p.pages ∧
      ∀ t, Sum.inr (B.line k j t) ∈ p.pages := by
  constructor
  · intro e
    let i : p.Used := ⟨(k,j),e⟩
    exact ⟨(p.has_mark _).mpr ⟨i,rfl⟩,fun t => (p.has_line _).mpr ⟨i,t,rfl⟩⟩
  rintro ⟨a,g⟩
  obtain ⟨⟨⟨l,m,c,v⟩,h⟩,f⟩ := (p.has_mark _).mp a
  rcases j with ⟨n,b,w⟩
  change ((k,n),b) = ((l,m),c) at f
  cases f
  have e : w = v := funext fun t =>
    p.read_line ⟨_,h⟩ t (w t) (g t)
  rwa [e]

lemma pages_inj : Function.Injective (pages (B:=B)) := by
  intro p q h
  apply Profile.ext
  ext ⟨k,j⟩
  rw [p.in_data,q.in_data,h]

end SumProductProof.Second.Book.Profile

end

