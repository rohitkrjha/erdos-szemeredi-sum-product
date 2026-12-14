import EqualBatches

/- Membership of integer output arrays in a block language. Test the actual coefficients and permit zero terms. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ}

def Outputs (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) (f : X → ℤ) :=
  ∀ h : f ≠ 0, Word D n (Tile.make ⟨X,P,f,h⟩)

lemma Outputs.zero (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) :
    Outputs D n P 0 := fun h => (h rfl).elim

@[simp] lemma outputs_pack {U : Pack S} : Outputs D n U.B U.x ↔ Word D n (Tile.make U) :=
  ⟨fun h => h U.live,fun h _ => h⟩

lemma Outputs.mono (h : Outputs D n P f) (hd : D ⊆ E) :
    Outputs E n P f := fun l => (h l).mono hd

lemma Outputs.back (h : Outputs D n Q g) {e : X ≃ Y}
    (he : ∀ s a b, P.rel s a b ↔ Q.rel s (e a) (e b))
    (hf : ∀ x, f x = g (e x)) : Outputs D n P f := by
  intro k
  have l : g ≠ 0 := by
    intro t
    exact k (funext fun x => (hf x).trans (congrFun t _))
  have hr : Pack.Rename (S:=S) ⟨X,P,f,k⟩ ⟨Y,Q,g,l⟩ := ⟨e,he,hf⟩
  rw [Tile.make_eq.mpr hr]
  exact h l

lemma Outputs.join (h : Outputs D n P f) (k : Outputs D m Q g) :
    Outputs D (n+m) (P.prod Q) (tmul f g) := by
  intro l
  have u : f ≠ 0 := by rintro rfl;exact l (by ext; simp)
  have v : g ≠ 0 := by rintro rfl;exact l (by ext; simp)
  exact (h u).join (k v)

lemma Outputs.rename {U V : Pack S} (h : U.Rename V) (f : V.X → ℤ)
    (k : Outputs D n V.B f) : ∃ e : U.X ≃ V.X, (∀ x, U.x x = V.x (e x)) ∧
      Outputs D n U.B (f ∘ e) := by
  obtain ⟨e,a,b⟩ := h
  exact ⟨e,b,k.back (e:=e) a (fun _ => rfl)⟩

lemma Outputs.identity (D : Finset (ℕ × Tile S)) :
    Outputs D 0 (Pack.idle S).B (Pack.idle S).x := outputs_pack.mpr Word.nil


end
end Ledger
