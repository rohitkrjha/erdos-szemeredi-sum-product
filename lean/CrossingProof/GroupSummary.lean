import CrossingProof.GroupFormat

/- Chapter 8. §8.7. A nonempty group of a fixed key determines one full summary including the cardinality, signed exponent and type. No permutations of equal entries are counted. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


variable {g : Multiset B.A.Row} {u v : B.Job}

lemma reports_unique (hu : B.reports u g) (hv : B.reports v g) : u = v := by
  have e : u.1 = v.1 := Fin.ext ((B.reported_length hu).symm.trans (B.reported_length hv))
  rcases u with ⟨m,p,a⟩
  rcases v with ⟨l,q,b⟩
  change m = l at e
  subst l
  have count : p.1 = q.1 := Fin.ext (hu.2.1.trans hv.2.1.symm)
  have exp : p.2 = q.2 := Subtype.ext (hu.2.2.1.trans hv.2.2.1.symm)
  let := B.fmt.coord.order
  have eq : a = b := Canonical.unique hu.1 hv.1 (hu.2.2.2.trans hv.2.2.2.symm)
  rw [Prod.ext count exp,eq]

variable [s.Ample]
lemma summary_of (d : g.card ≤ groupCap s) :
    ∃! j, B.reports j g := by
  let := B.fmt.coord.order
  have len : supportSize (B.A.charges g) ≤ listCap s :=
    (B.list_support g).trans ((Nat.mul_le_mul_right _ d).trans (capacity_slots s))
  obtain ⟨val,rows⟩ := B.group_abs d
  obtain ⟨v,sorted,r⟩ := canonical_vector _ rows
  let u : B.Job := ⟨⟨_,Nat.lt_succ_of_le len⟩,(⟨_,Nat.lt_succ_of_le d⟩,⟨_,val⟩),v⟩
  have hu : B.reports u g := ⟨sorted,rfl,rfl,r⟩
  exact ⟨u,hu,fun _ h => B.reports_unique h hu⟩

end SumProductProof.Second.Book

end

