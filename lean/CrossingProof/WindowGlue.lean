import CrossingProof.PanelWindow
import CrossingProof.JoinReach

/- Chapter 8. §8.3. Read the terminals and ports after wiring the windows. Window substitution cannot remove or duplicate a terminal. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
noncomputable section
open Classical
namespace SumProductProof.Window

open SumProductProof.Map Function
variable {b : ℕ} {I : Type} {k : I → ℕ} (W : ∀ i, Window b (k i))
  (φ : (Σ i, Fin (k i)) → Σ i, Fin (k i)) (inv : Involutive φ)

def glue : Map (Σ i, (W i).V) :=
  Map.join (fun i => (W i).G) (fun i => (W i).stub)
    (fun i => (W i).inj) (fun i => (W i).fixed) φ inv
def terminals (v : Σ i, (W i).V) : Option (Fin b) := (W v.1).terminal v.2
abbrev embedStub := Map.embedStub (fun i => (W i).stub)
lemma flip_stub (s) : (glue W φ inv).flip (embedStub W s) = embedStub W (φ s) :=
  Map.join_flip_stub ..
lemma flip_other (i : I) (d : Dart (W i).V) (a : d ∉ Set.range (W i).stub) :
    (glue W φ inv).flip (embedDart i d) = embedDart i ((W i).G.flip d) :=
  Map.join_flip_other _ _ _ _ _ _ _ _ a
lemma flip_term (v : Σ i, (W i).V) (h : terminals W v ≠ none) :
    (glue W φ inv).flip (v,0) = (v,0) := by
  rcases v with ⟨i,x⟩
  exact (flip_other W φ inv i _ ((W i).sep x h)).trans (by rw [(W i).term_fixed x h])
lemma glue_preconn_iff : (glue W φ inv).Preconn ↔ ∀ i j, WiringReach φ i j :=
  Map.join_preconn_iff _ _ _ _ _ _ fun i => (W i).conn

variable {W} {B : ∀ i, Window b (k i)}
lemma same_terminals (h : ∀ i, (W i).Subs (B i)) {t : Fin b}
    (a : ∃! v, terminals W v = some t) : ∃! v, terminals B v = some t := by
  obtain ⟨⟨i,v⟩,hv,u⟩ := a
  obtain ⟨w,hw⟩ := ((h i).exists_iff t).mpr ⟨v,hv⟩
  refine ⟨⟨i,w⟩,hw,?_⟩
  rintro ⟨j,y⟩ hy
  obtain ⟨x,hx⟩ := ((h j).exists_iff t).mp ⟨y,hy⟩
  have eq : j = i := congrArg Sigma.fst (u ⟨j,x⟩ hx)
  subst j
  refine congrArg (Sigma.mk i) ((h i).unique ?_ y w hy hw)
  intro a b ha hb
  simpa using (u ⟨i,a⟩ ha).trans (u ⟨i,b⟩ hb).symm

end SumProductProof.Window

end

