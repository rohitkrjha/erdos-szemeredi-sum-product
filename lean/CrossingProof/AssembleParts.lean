import CrossingProof.PartType
import CrossingProof.OuterBalance

/- Chapter 8. §8.4. Balance of the expanded structural rows is exactly balance on the marked boundary. The leader in each part makes its key unique. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}
variable {I : Type} (d : I → L.Desc)

abbrev arity (i : I) := (d i).k
abbrev windows (i : I) : Window b (arity d i) := (d i).W
abbrev present (v : Vert (windows d)) : L.R := (d v.1).row v.2
abbrev stubs (s : Stubs (arity d)) := (d s.1).edge s.2

lemma tab_present [Finite I] :
    Multiset.tab (present d) = flat (Multiset.tab d) := by
  rw [Multiset.tab_sigma,flat,Multiset.bind,Multiset.map_tab,
    ← funext (fun i => (d i).tab_row)]
  rfl
lemma terminal_present : L.terminal ∘ present d = terminals (windows d) :=
  funext fun v => ((d v.1).layout.term v.2).symm
lemma cross (i : I) (p : Dart (windows d i).V) :
    L.outer (onPorts L.sock (present d) (inc (windows d) i p)) ↔
      p ∈ Set.range (windows d i).stub := (d i).layout.cross p

lemma glue_match {φ : Stubs (arity d) → Stubs (arity d)} (inv : Involutive φ)
    (h : Fits φ (stubs d)) : (glue (windows d) φ inv).Match (onPorts L.sock (present d)) :=
  (match_glue_iff ..).mpr ⟨fun i => (d i).layout.inside,h⟩

variable [Finite I]
lemma bal_flat : Bal L.sock (flat (Multiset.tab d)) ↔ InBal (Multiset.tab (stubs d)) := by
  rw [← tab_present]
  refine ⟨?_,?_⟩
  · rw [Bal,sockets_tab]
    exact inBal_boundary (windows d) (s:=onPorts L.sock (present d))
      L.outer (fun _ => ne_comm) (cross d)
  intro a
  obtain ⟨φ,m,h⟩ := (inBal_tab _).mp a
  exact bal_tab.mpr ⟨_,glue_match d m h⟩

lemma id_injective (hv : L.Valid x (flat (Multiset.tab d))) :
    Injective (fun i => (d i).layout.id) := by
  rw [← tab_present] at hv
  obtain ⟨G,m⟩ := hv.exists_match rfl
  have h := (L.guarantee hv m).1
  intro i j e
  obtain ⟨u,a⟩ := (d i).layout.leader
  obtain ⟨v,g⟩ := (d j).layout.leader
  have k : (⟨i,u⟩ : Vert (windows d)) = ⟨j,v⟩ := h (a.trans (e.trans g.symm))
  exact congrArg Sigma.fst k

lemma desc_injective (hv : L.Valid x (flat (Multiset.tab d))) : Injective d :=
  fun _ _ e => id_injective d hv (congrArg (fun r => r.layout.id) e)

end SumProductProof.Grammar.CutDeck

end

