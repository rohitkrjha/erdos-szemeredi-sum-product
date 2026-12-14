import BlockWords

/- Batch identical bounded blocks. Regardless of their order, at most a fixed total length remains outside the batches. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

namespace Word

theorem chunks (D : Finset (ℕ × Tile S)) (k : ℕ) (hk : 0 < k) :
    ∃ L : ℕ, ∀ {n x}, Word D n x → ∃ (i j : ℕ) (y z : Tile S),
      n = k*i+j ∧ x = y^k*z ∧ Word D i y ∧ Word D j z ∧ j ≤ L := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨0,fun h => ?_⟩
    obtain ⟨rfl,rfl⟩ := h.empty
    exact ⟨0,0,1,1,by simp,by simp,nil,nil,le_rfl⟩
  | @insert d D _ ih =>
    obtain ⟨L,hh⟩ := ih
    refine ⟨k*d.1+L,fun {n x} h => ?_⟩
    obtain ⟨a,b,u,hn,hx,hu⟩ := extract h
    obtain ⟨i,j,y,z,rfl,rfl,hy,hz,hl⟩ := hh hu
    have hd := atom d (Finset.mem_insert_self d D)
    refine ⟨(a/k)*d.1+i,(a%k)*d.1+j,d.2^(a/k)*y,d.2^(a%k)*z,?_,?_,
      (hd.power _).join (hy.mono (Finset.subset_insert ..)),
      (hd.power _).join (hz.mono (Finset.subset_insert ..)),?_⟩
    · rw [hn]
      conv_lhs => lhs; lhs; rw [← Nat.mod_add_div a k]
      ring
    · rw [hx,mul_pow,← pow_mul,mul_comm (a/k) k]
      conv_lhs => lhs; rw [← Nat.mod_add_div a k,pow_add]
      ac_rfl
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mod_lt a hk).le) hl

def values (D : Finset (ℕ × Tile S)) (L : ℕ) : Set (ℕ × Tile S) :=
  {t | Word D t.1 t.2 ∧ t.1 ≤ L}

lemma finite_values (hd : Valid D A) (L : ℕ) : (values D L).Finite := by
  induction D using Finset.induction_on with
  | empty =>
    refine (Set.finite_singleton (0,1)).subset ?_
    rintro ⟨n,x⟩ ⟨h,_⟩
    exact Prod.ext h.empty.1 h.empty.2
  | @insert d D _ ih =>
    have hh := ih (hd.reduce (Finset.subset_insert ..))
    let F := fun p : ℕ × (ℕ × Tile S) => (p.1*d.1+p.2.1,d.2^p.1*p.2.2)
    refine (((Set.finite_Iic L).prod hh).image F).subset ?_
    rintro ⟨n,x⟩ ⟨h,hL⟩
    obtain ⟨a,b,v,he,hx,g⟩ := extract h
    have hm : a ≤ a*d.1 := Nat.le_mul_of_pos_right a (hd _ (Finset.mem_insert_self ..)).1
    change n = _ at he
    change n ≤ _ at hL
    exact ⟨⟨a,⟨b,v⟩⟩,⟨show a ≤ L by omega,g,show b ≤ L by omega⟩,Prod.ext he.symm hx.symm⟩

end Word


end
end Ledger
