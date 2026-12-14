import SquareProducts

/- Clearing local denominators on each of the four finite tables. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}
variable {P : Board Site X} {Q : Board Site Y} {f : X → ℤ} {g : Y → ℤ} {s : Site}
    {A : Table X ℤ u v} {A' : Table Y ℤ i j} {U V : Pack Site}
variable [Finite X]

lemma clear (s : Site) (T : Table X ℚ u v) (h : Local P s T) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Table X ℤ u v, Local P s A ∧
      ∀ x i j, (A x i j : ℚ) = (d:ℚ) * T x i j := by
  let g := fun a : X × Label u × Label v => T a.1 a.2.1 a.2.2
  obtain ⟨d,a,hd,e⟩ := clearable g
  let A : Table X ℤ u v := fun x i j => a (x,i,j)
  have b (x : X) (i : Label u) (j : Label v) : (A x i j : ℚ) = (d:ℚ)* T x i j := e (x,i,j)
  refine ⟨d,hd,A,?_,b⟩
  intro i j x y r
  apply Int.cast_injective (α:=ℚ)
  exact (b x i j).trans ((congrArg ((d:ℚ) * ·) (h i j x y r)).trans (b y i j).symm)

lemma bounded (A : Table X ℤ u v) : ∃ c : ℕ, Fits A c := by
  let := Fintype.ofFinite X
  choose k e using fun z : X × Label u × Label v => unbounded |(A z.1 z.2.1 z.2.2:ℝ)|
  exact ⟨Finset.univ.sup k,fun x i j => (e (x,i,j)).trans
    (Dyad.mono (Finset.le_sup (f:=k) (Finset.mem_univ _)))⟩

lemma rational {A B C D : Table X ℚ u v}
    (ha : Local P 0 A) (hb : Local P 1 B) (hc : Local P 2 C) (hd : Local P 3 D)
    (h : ∀ x, (f x:ℚ) = value A B C D x) : ∃ c, Has P f (u+v) c := by
  obtain ⟨a,pa,T,h₁,g₁⟩ := clear _ A ha
  obtain ⟨b,pb,U,h₂,g₂⟩ := clear _ B hb
  obtain ⟨c,pc,V,h₃,g₃⟩ := clear _ C hc
  obtain ⟨d,pd,W,h₄,g₄⟩ := clear _ D hd
  obtain ⟨i,i'⟩ := bounded T
  obtain ⟨j,j'⟩ := bounded U
  obtain ⟨k,k'⟩ := bounded V
  obtain ⟨l,l'⟩ := bounded W
  obtain ⟨m,m'⟩ := unbounded ((a*b*c*d:ℕ):ℝ)
  refine ⟨i+j+k+l+m,u,v,rfl,a*b*c*d,by positivity,m'.trans (Dyad.mono (by omega)),
    T,U,V,W,h₁,h₂,h₃,h₄,i'.mono (by omega),j'.mono (by omega),k'.mono (by omega),l'.mono (by omega),?_⟩
  intro x
  apply Int.cast_injective (α:=ℚ)
  simp only [h,value,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    Finset.mul_sum,g₁,g₂,g₃,g₄]
  iterate 4 (apply Finset.sum_congr rfl; intro _ _)
  ring


end
end Ledger.Square
