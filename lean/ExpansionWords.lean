import IntegralLetters
import RoundingOutputs

/- Expansions at the letter level give one common dictionary for all words. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

lemma Expansion.issue {U : Pack S} (h : Expansion (A^n) U.B U.rat r) (hn : 0 < n) :
    ∃ D, Valid D A ∧ Combo D n U.B U.x r := by
  obtain ⟨I,F,w,hi,hw,he⟩ := h
  choose G hG c v hc hv hk using fun i => (hw i).issue hn
  obtain ⟨D,hD,t⟩ := Valid.gather hG
  refine ⟨D,hD,I,F,c,v,hi,hc,fun i => (hv i).mono (t i),fun j => ?_⟩
  have k := congrArg (fun f : U.X → ℚ => (f j : ℝ)) he
  simp only [Pack.rat,Function.comp_apply,Rat.cast_intCast,Finset.sum_apply,Rat.cast_sum,hk] at k
  exact k

lemma Combo.all (h : ∀ d ∈ D, Combo E (m*d.1) d.2.read.B d.2.read.x (r^d.1))
    {U : Pack S} (k : Word D n (Tile.make U)) :
    Combo E (m*n) U.B U.x (r^n) := by
  generalize he : Tile.make U = x at k
  induction k generalizing U with
  | nil =>
    rw [Nat.mul_zero,pow_zero]
    exact (Combo.unit (Outputs.identity E) le_rfl).same he
  | @step i j x y _ ht ih =>
    have a := ih (U:=x.read) (Tile.make_read _)
    have b := h _ ht
    rw [Nat.mul_add,pow_add]
    exact (a.join b).same (V:=x.read.pair y.read) (by simp [he])

lemma Valid.unite {I : Type*} [Fintype I] {F : I → Finset (ℕ × Tile S)}
    (h : ∀ i, Valid (F i) A) : ∃ D, Valid D A ∧ ∀ i, F i ⊆ D := by
  refine ⟨Finset.univ.biUnion F,fun d k => ?_,fun i d k =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,k⟩⟩
  obtain ⟨i,_,g⟩ := Finset.mem_biUnion.mp k
  exact h i _ g

lemma Combo.translate (hd : Valid D A) (k : Menu.Pieces A (B^m) r) (hm : 0 < m) :
    ∃ E, Valid E B ∧ ∀ {n : ℕ} {U : Pack S},
      Word D n (Tile.make U) → Combo E (m*n) U.B U.x (r^n) := by
  have h (d : ↥D) : Expansion (B^(m*d.val.1)) d.val.2.read.B d.val.2.read.rat (r^d.val.1) := by
    rw [pow_mul]
    exact (k.power _).get (by simpa using (hd _ d.property).2)
  choose G hG g using fun d => (h d).issue (Nat.mul_pos hm (hd _ d.property).1)
  obtain ⟨E,hE,e⟩ := Valid.unite hG
  exact ⟨E,hE,fun {_ _} => Combo.all (fun d l => (g ⟨d,l⟩).weaken (e _) le_rfl)⟩

lemma Combo.given (hd : Valid D A) (k : Menu.Pieces A (B^m) r) (hm : 0 < m) (hr : 0 ≤ r) :
    ∃ E, Valid E B ∧ ∀ {n : ℕ} {X : Type} [Finite X] {P : Board S X} {f : X → ℤ},
      Outputs D n P f → Combo E (m*n) P f (r^n) := by
  obtain ⟨E,hE,g⟩ := Combo.translate hd k hm
  refine ⟨E,hE,?_⟩
  intro n X _ P f hf
  by_cases t : f = 0
  · rw [t]
    exact Combo.zero P E _ (by positivity)
  exact g (U:=⟨X,P,f,t⟩) (hf t)

end
end Ledger
