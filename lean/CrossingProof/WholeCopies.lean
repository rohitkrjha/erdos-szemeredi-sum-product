import CrossingProof.WindowLabels

/- Chapter 8. §8.4. Internal balance forces a constant number of copies throughout a window. Count the copies at just one selected vertex. Conversely expanding an arbitrary multiset recovers its count at every vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Zipper

open Function Window
variable {T K I : Type} {b : ℕ} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

def leader (t : T) : Vert w := ⟨t,ofNonempty⟩
def pack (m : Multiset (Vert w)) := (m.filter fun r => leader w r.1 = r).map Sigma.fst

lemma count_pack (m : Multiset (Vert w)) (t : T) :
    (pack w m).count t = m.count (leader w t) := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons r m ih =>
    have e : leader w t = r ↔ t = r.1 ∧ leader w r.1 = r := by
      refine ⟨fun a => ?_,fun h => by rw [h.1,h.2]⟩
      subst r
      exact ⟨rfl,rfl⟩
    unfold pack at *
    by_cases h : leader w r.1 = r <;> simp [h,Multiset.count_cons,e,ih]

lemma count_rows (u t : T) (v : (w t).V) :
    (rows w u).count ⟨t,v⟩ = if t = u then 1 else 0 := by
  rw [rows,Multiset.count_tab]
  by_cases h : t = u
  · subst u
    simp
  simp [h,Ne.symm h]

lemma count_flat (m : Multiset T) (t : T) (v : (w t).V) :
    (m.bind (rows w)).count ⟨t,v⟩ = m.count t := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    rw [Multiset.cons_bind,Multiset.count_add,count_rows,ih,Multiset.count_cons,add_comm]

@[simp] lemma pack_flat (m : Multiset T) : pack w (m.bind (rows w)) = m := by
  apply Multiset.ext.mpr
  exact fun t => (count_pack w _ t).trans (count_flat w _ _ _)

lemma flat_pack {m : Multiset (Vert w)} (h : Bal (sock w edge) m) :
    (pack w m).bind (rows w) = m := by
  apply Multiset.ext.mpr
  rintro ⟨t,v⟩
  rw [count_flat,count_pack]
  exact count_eq w edge h t _ v

end SumProductProof.Grammar.Zipper

end

