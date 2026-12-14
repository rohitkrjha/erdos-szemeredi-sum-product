import SimulationBatches

/- Change of site set for dictionaries, words and approximations. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

def sent (f : S → R) (D : Finset (ℕ × Tile S)) := D.image (fun d => (d.1,Tile.send f d.2))

lemma Valid.send (h : Valid D A) (f : S → R) : Valid (sent f D) (Menu.send f A) := by
  intro d hd
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
  refine ⟨(h _ hz).1,?_⟩
  rw [← map_pow]
  exact (h _ hz).2.send f

lemma Word.send (h : Word D n x) (f : S → R) : Word (sent f D) n (Tile.send f x) := by
  induction h with
  | nil => rw [map_one];exact nil
  | step _ k ih =>
    rw [map_mul]
    exact ih.step (Finset.mem_image.mpr ⟨_,k,rfl⟩)

lemma Menu.retrace (e : Function.LeftInverse g f) (A : Menu S) :
    Menu.send g (Menu.send f A) = A := by
  rw [send_send,show g ∘ f = id from funext e,send_id]

lemma Approx.unsend {U : Pack S} {a b : ℕ} {r : ℝ}
    (h : Approx E n (U.send f).B (U.send f).x a b r)
    (k : ∀ x : Tile S, Word E n (Tile.send f x) → Word D n x) :
    Approx D n U.B U.x a b r := by
  obtain ⟨I,F,u,v,hi,hu,hv,hz⟩ := h
  exact ⟨I,F,u,v,hi,hu,fun i l => k _ (hv i l),hz⟩

end
end Ledger
