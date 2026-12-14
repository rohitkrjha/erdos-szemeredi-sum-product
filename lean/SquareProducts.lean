import SquareNetwork

/- Certificates for produced arrays survive local reindexing and multiplication. -/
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

lemma Local.joined (h : Local P s A) (h' : Local Q s A') :
    Local (P.prod Q) s (join A A') := by
  intro a b x y e
  simp only [join]
  exact congrArg₂ (· * ·) (h _ _ _ _ e.1) (h' _ _ _ _ e.2)

lemma Fits.joined (h : Fits A c) (h' : Fits A' b) : Fits (join A A') (c+b) := by
  intro x a d
  rw [join,Int.cast_mul,abs_mul,Dyad.add]
  exact mul_le_mul (h ..) (h' ..) (abs_nonneg _) (pos _).le

lemma Fits.mono (h : Fits A c) (e : c ≤ b) : Fits A b := fun _ _ _ => (h ..).trans (Dyad.mono e)

lemma Has.mono (h : Has P f n c) (e : c ≤ b) : Has P f n b := by
  obtain ⟨u,v,k,d,hd,hb,A,B,C,D,a,g,l,r,m,f,z,w,y⟩ := h
  exact ⟨u,v,k,d,hd,hb.trans (Dyad.mono e),A,B,C,D,a,g,l,r,m.mono e,f.mono e,z.mono e,w.mono e,y⟩

lemma Has.prod (h : Has P f n c) (t : Has Q g m b) :
    Has (P.prod Q) (tmul f g) (n+m) (c+b) := by
  obtain ⟨u,v,k,d,hd,hb,A,B,C,D,a,a',l,l',i₁,i₂,i₃,i₄,x⟩ := h
  obtain ⟨u',v',k',d',hd',hb',F,G,H,I,r,r',s,s',j₁,j₂,j₃,j₄,y⟩ := t
  refine ⟨u+u',v+v',by omega,d*d',Nat.mul_pos hd hd',by
    rw [Nat.cast_mul,Dyad.add]
    exact mul_le_mul hb hb' (by positivity) (pos _).le,_,_,_,_,a.joined r,a'.joined r',
    l.joined s,l'.joined s',i₁.joined j₁,i₂.joined j₂,i₃.joined j₃,i₄.joined j₄,?_⟩
  intro z
  rw [product,← x,← y,tmul_apply,Nat.cast_mul]
  ring

lemma Has.back (h : Has P f n c) {e : Y → X} (he : Q.Local P e)
    (eq : ∀ i, g i = f (e i)) : Has Q g n c := by
  obtain ⟨u,v,k,d,hd,hb,A,B,C,D,a,w,l,r,i,j,m,t,z⟩ := h
  have a₁ {F : Table X ℤ u v} {s : Site} (q : Local P s F) :
      Local Q s (F ∘ e) := fun _ _ _ _ h => q _ _ _ _ (he _ h)
  have a₂ {F : Table X ℤ u v} (q : Fits F c) : Fits (F ∘ e) c := fun _ _ _ => q .. 
  refine ⟨u,v,k,d,hd,hb,_,_,_,_,a₁ a,a₁ w,a₁ l,a₁ r,a₂ i,a₂ j,a₂ m,a₂ t,fun y => ?_⟩
  rw [eq]
  exact z _


end
end Ledger.Square
