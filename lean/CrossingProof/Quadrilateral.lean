import CrossingProof.ChordTable

/- Chapter 8. §8.2. Both exact differences of chord energies, including the factor two in the depth argument. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

structure Quad (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N

namespace Quad
variable {N k u v : ℕ} (q : Quad N)

def e12 : Edge N := ⟨q.a,q.b,q.ab.le,q.bc.trans (q.cd.trans q.bound)⟩
def e23 : Edge N := ⟨q.b,q.c,q.bc.le,q.cd.trans q.bound⟩
def e34 : Edge N := ⟨q.c,q.d,q.cd.le,q.bound⟩
def e14 : Edge N := ⟨q.a,q.d,((q.ab.trans q.bc).trans q.cd).le,q.bound⟩
def e13 : Edge N := ⟨q.a,q.c,(q.ab.trans q.bc).le,q.cd.trans q.bound⟩
def e24 : Edge N := ⟨q.b,q.d,(q.bc.trans q.cd).le,q.bound⟩

def cross (f : Edge N → ℕ) := f q.e13 + f q.e24
def horiz (f : Edge N → ℕ) := f q.e12 + f q.e34
def vert (f : Edge N → ℕ) := f q.e23 + f q.e14

lemma horiz_inc (i) : q.horiz (inc i) = q.cross (inc i) := by
  simp only [horiz,cross,inc,e12,e34,e13,e24]
  ac_rfl
lemma vert_inc (i) : q.vert (inc i) = q.cross (inc i) := by
  simp only [vert,cross,inc,e23,e14,e13,e24]
  ac_rfl

lemma energy_cast (e : Edge N) :
    (potential e:ℤ) = ((e.tgt:ℤ)-e.src)*(N-((e.tgt:ℤ)-e.src)) := by
  unfold potential
  rw [Nat.cast_mul,Nat.cast_sub ((Nat.sub_le ..).trans e.lt.le),Nat.cast_sub e.le]

lemma horiz_eq : q.cross potential = q.horiz potential + 2*(q.c-q.b)*(N-(q.d-q.a)) := by
  apply Int.ofNat_inj.mp
  have e := ((q.ab.trans q.bc).trans q.cd).le
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub q.bc.le,
    Nat.cast_sub ((Nat.sub_le ..).trans q.bound.le),Nat.cast_sub e]
  simp only [cross,horiz,Nat.cast_add,energy_cast,e12,e34,e13,e24,Nat.cast_ofNat]
  ring

lemma vert_eq : q.cross potential = q.vert potential + 2*(q.b-q.a)*(q.d-q.c) := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub q.ab.le,Nat.cast_sub q.cd.le]
  simp only [cross,vert,Nat.cast_add,energy_cast,e23,e14,e13,e24,Nat.cast_ofNat]
  ring

lemma savings : q.horiz potential + 2 ≤ q.cross potential ∧
    q.vert potential + 2 ≤ q.cross potential := by
  have aux {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 2 ≤ 2*a*b :=
    (Nat.le_mul_of_pos_right _ ha).trans (Nat.le_mul_of_pos_right _ hb)
  constructor
  · rw [q.horiz_eq]
    exact Nat.add_le_add_left (aux (Nat.sub_pos_of_lt q.bc)
      (Nat.sub_pos_of_lt ((Nat.sub_le ..).trans_lt q.bound))) _
  rw [q.vert_eq]
  exact Nat.add_le_add_left (aux (Nat.sub_pos_of_lt q.ab) (Nat.sub_pos_of_lt q.cd)) _

lemma drop (h : u+v ≤ k) : u*q.horiz potential + v*q.vert potential + 2*k ≤ k*q.cross potential := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  rw [hr,add_mul,add_mul]
  have a := Nat.mul_le_mul_left u q.savings.1
  have b := Nat.mul_le_mul_left v q.savings.2
  have g : 2 ≤ q.cross potential := (Nat.le_add_left ..).trans q.savings.1
  have c := Nat.mul_le_mul_left r g
  rw [mul_add] at a b
  omega

end Quad

end SumProductProof.Patch

end

