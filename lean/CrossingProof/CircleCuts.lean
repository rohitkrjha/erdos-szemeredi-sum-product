import CrossingProof.SlotCounts

/- Chapter 8. §8.5. At a Boolean threshold the ones form one circular interval. On opposite points, OR keeps up to half the ones and AND keeps the excess. This includes both constant words. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

def arc (n start len j : ℕ) := decide ((j+start) % n < len)

lemma antipodes (h : 0 < n) (z : ℕ) :
    let r := z % n
    (z % (2*n) = r ∧ (z+n) % (2*n) = r+n) ∨ (z % (2*n) = r+n ∧ (z+n) % (2*n) = r) := by
  have d : n ∣ 2*n := dvd_mul_left .. 
  have e := Nat.mod_mod_of_dvd z d
  have g : (z % (2*n)+n) % (2*n) = (z+n) % (2*n) := Nat.mod_add_mod ..
  dsimp
  rw [← e,← g]
  set x := z % (2*n)
  have u : x < 2*n := Nat.mod_lt _ (by omega)
  by_cases k : x < n
  · exact .inl (by rw [Nat.mod_eq_of_lt k,Nat.mod_eq_of_lt (show x+n < 2*n by omega)]; exact ⟨rfl,rfl⟩)
  · have s : x % n = x-n := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have t : (x+n) % (2*n) = x-n := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    exact .inr (by omega)

lemma split_arc (h : 0 < n) (s k i : ℕ) :
    (min (arc (2*n) s k i) (arc (2*n) s k (i+n)) = arc n s (k-n) i) ∧
    (max (arc (2*n) s k i) (arc (2*n) s k (i+n)) = arc n s (min k n) i) := by
  have a (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
  have b (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl
  simp only [a,b,arc,← Bool.decide_and,← Bool.decide_or,decide_eq_decide]
  rw [show i+n+s = i+s+n by omega]
  have r := Nat.mod_lt (i+s) h
  rcases antipodes h (i+s) with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> omega

lemma joined_arc {a b i : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hi : i < 2*n) :
    arc (2*n) (n+a) (a+b) i =
      if i < n then decide (n-a ≤ i) else decide (i-n < b) := by
  unfold arc
  by_cases h : i < n-a
  · rw [ite_eq_left (by omega),Nat.mod_eq_of_lt (by omega),decide_eq_decide]
    omega
  have u : (i+(n+a)) % (2*n) = i+a-n := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [u]
  split <;> rw [decide_eq_decide] <;> omega

end SumProductProof.Bitonic

end

