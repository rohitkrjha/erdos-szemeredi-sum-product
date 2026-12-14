import CrossingProof.DecodeSlices

/- Chapter 8. §8.2. The last heavy neighbor in an interval gives its two child intervals. This proves the required part of polygon triangulation. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {w s d : ℕ}
variable {l r : List (Fin s)} {τ : Bdy w s → ℤ}

def Noncrossing (E : ℕ → ℕ → Prop) :=
  ∀ a i b j, a < i → i < b → b < j → E a b → E i j → False

def Allowed (E : ℕ → ℕ → Prop) (a b : ℕ) :=
  ∀ i j, E i j → (¬(a < i ∧ i < b ∧ b < j)) ∧ (¬(i < a ∧ a < j ∧ j < b))

variable {E : ℕ → ℕ → Prop} {a b m : ℕ}

lemma Allowed.split (u : Allowed E a b) (h : Noncrossing E) (e : a+1 < b) :
    ∃ m, a < m ∧ m < b ∧ Allowed E a m ∧ Allowed E m b := by
  let S := (Finset.Icc (a+1) (b-1)).filter (fun i => i=a+1 ∨ E a i)
  have p : a+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,.inl rfl⟩
  let m := S.max' ⟨_,p⟩
  obtain ⟨v,w⟩ := Finset.mem_filter.mp (show m ∈ S from Finset.max'_mem ..)
  obtain ⟨left,right⟩ := Finset.mem_Icc.mp v
  have good : Allowed E a m := by
    intro i j hij
    rcases w with k|k
    · omega
    exact ⟨fun ⟨x,y,z⟩ => h _ _ _ _ x y z k hij,fun ⟨x,y,z⟩ => h _ _ _ _ x y z hij k⟩
  refine ⟨m,left,by omega,good,fun i j hij => ?_⟩
  have z := good i j hij
  have y := u i j hij
  refine ⟨by omega,fun t => ?_⟩
  have eq : i = a := by omega
  have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),Or.inr (eq ▸ hij)⟩
  exact (not_le.mpr t.2.1) (Finset.le_max' S j hj)

def interval (s a b : ℕ) : List (Fin s) := ((List.ofFn id).take b).drop a

lemma mem_interval (i : Fin s) : i ∈ interval s a b ↔ a ≤ i.val ∧ i.val < b := by
  rw [interval,List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j,h,rfl⟩
    simp only [List.getElem_take,List.getElem_ofFn,id_eq]
    rw [List.length_take,List.length_ofFn] at h
    omega
  rintro ⟨h,k⟩
  refine ⟨i.val-a,by rw [List.length_take,List.length_ofFn];omega,?_⟩
  simp only [List.getElem_take,List.getElem_ofFn,id_eq]
  exact Fin.ext (by dsimp;omega)

lemma interval_append (x : a ≤ m) (y : m ≤ b) :
    interval s a b = interval s a m ++ interval s m b := by
  conv_lhs => rw [← List.take_append_drop (m-a) (interval s a b)]
  simp only [interval,List.drop_take,List.take_take,min_eq_left (show m-a ≤ b-a by omega),
    List.drop_drop,Nat.add_sub_of_le x]
  rw [show b-a-(m-a) = b-m by omega]

lemma interval_thin {a b : ℕ} (h : Noncrossing E)
    (span : ∀ i j, Allowed E i j → Spanned τ d (interval s i j))
    (ha : a < s) (hab : a < b) (u : Allowed E a b) : Thin τ d (interval s a b) := by
  by_cases k : a+1 < b
  · obtain ⟨m,x,y,c,g⟩ := u.split h k
    have root := interval_thin h span ha x c
    by_cases hs : m < s
    · have second := interval_thin h span hs y g
      have z : (interval s a m).Disjoint (interval s m b) := by
        intro i hi hj
        exact (not_le.mpr ((mem_interval i).mp hi).2) ((mem_interval i).mp hj).1
      have top := span a b u
      rw [interval_append x.le y.le] at top ⊢
      exact root.fork second z top
    have emp : interval s m b = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [interval,List.length_drop,List.length_take,List.length_ofFn]
      omega
    rwa [interval_append x.le y.le,emp,List.append_nil]
  have e : (interval s a b).length = 1 := by
    simp only [interval,List.length_drop,List.length_take,List.length_ofFn]
    omega
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp e
  have p := span _ _ u
  rw [hi] at p ⊢
  exact Thin.leaf i p
termination_by b-a
decreasing_by all_goals omega

lemma triangulate {N : ℕ} (h : Noncrossing E) (hs : 0 < s) (hn : s ≤ N)
    (he : ∀ i j, E i j → j < N)
    (span : ∀ a b, Allowed E a b → Spanned τ d (interval s a b)) :
    Thin τ d (List.ofFn id) := by
  have k : Allowed E 0 N := fun i j e => by have := he i j e;omega
  have f := interval_thin h span hs (lt_of_lt_of_le hs hn) k
  rwa [interval,List.drop_zero,List.take_of_length_le (by simpa)] at f

end SumProductProof.Patch

end

