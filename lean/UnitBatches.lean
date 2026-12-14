import UnitCosts
import RestoringShortWords

/- Chapter 7. Use common-length comparisons at a single accuracy. Short leftovers are expanded exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Filter Menu Dyad
open scoped Pointwise
variable {S : Type} {A B C : Menu S} {D E : Finset (ℕ × Tile S)}
    {m n p k : ℕ} {x y : Tile S} {ε : ℝ}

lemma Prepared.restore {a : ℕ} (hd : Valid D A) (he : 0 < ε)
    (q : Batches D B (ε/2) (a+1)) : Prepared D B ε a := by
  obtain ⟨m,hm,E,hE,b,hq⟩ := q
  obtain ⟨G,hG,k,hg⟩ := hd.spare B
  let F := E ∪ G
  have hF : Valid F B := hE.union hG
  obtain ⟨l,hl⟩ := hF.output_bound
  obtain ⟨C,hC⟩ := hd.bound
  obtain ⟨K,hK⟩ := rate_bound ε
  obtain ⟨N,hN⟩ := eventually_atTop.1 hq
  obtain ⟨L,hL⟩ := Word.chunks D m hm
  refine ⟨F,hF,a+K+l+b+2,?_⟩
  filter_upwards [eventually_ge_atTop (m*N+(a+C)*L+L+2),rate_tail he k L]
    with n hn ht
  apply run_of_packs (Real.one_le_exp (by positivity))
  intro U hu
  obtain ⟨i,j,y,z,en,ex,p,q,hj⟩ := hL hu
  have hi : N ≤ i := by
    by_contra! ht
    have := Nat.mul_lt_mul_of_pos_left ht hm
    omega
  have r := hN i hi p (y^m).read (Tile.make_read _)
  have w : Combo F j z.read.B z.read.x (box (k*j)) := by
    have zq := (outputs_pack (U:=z.read)).mpr (by simpa using q : Word D j (Tile.make z.read))
    exact (hg zq).weaken Finset.subset_union_right le_rfl
  have hx : Tile.make U = Tile.make ((y^m).read.pair z.read) := by simp [ex]
  have hy : a*n+1+C*j ≤ (a+1)*(m*i) := by
    have h := Nat.mul_le_mul_left (a+C) hj
    rw [Nat.add_mul] at h
    rw [Nat.succ_mul,en,Nat.mul_add]
    omega
  have hr := r.weaken (Finset.Subset.refl E) hy le_rfl le_rfl
  have hz := ht (m*i) j (by omega) hj
  have hp := approx_tail hr (E:=F) Finset.subset_union_left w (hC q)
    (pos _).le (hz.trans (hK n)) (l:=l*n) (fun v hv => hl (P:=(y^m).read.B.prod z.read.B) (f:=v) (n:=n) (by rw [en];exact hv))
  rw [← en] at hp
  refine (hp.weaken (Finset.Subset.refl F) le_rfl ?_ hz).same hx
  have hl : i ≤ m*i := Nat.le_mul_of_pos_left i hm
  have hbi := Nat.mul_le_mul_left b (show i ≤ n by omega)
  simp only [Nat.add_mul]
  omega

lemma Affordable.prepared (h : Affordable D C) (he : 0 < ε) (a : ℕ) :
    Prepared D C ε a := by
  obtain ⟨U,hU⟩ := h.funded
  obtain ⟨m,hm,V,hV,t⟩ := h.level
  refine Prepared.restore hU he (Prepared.finish (L:=C^m) ?_ hm ?_)
  · exact t _ hV _ (by positivity) _
  exact (Pieces.id _).bigger (Real.one_le_exp (by positivity))

end Ledger

end

