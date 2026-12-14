import CrossingProof.WindowLabels
import CrossingProof.OuterBalance

/- Chapter 8. §8.4. Expanding entire windows is balanced exactly when the old exterior labels balance. Only the exterior labels take part in the wiring. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Zipper

open Function Window
variable {T K I : Type} {b : ℕ} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

variable (f : I → T)
abbrev windows (i : I) := w (f i)
abbrev present (v : Vert (windows w f)) : Vert w := ⟨f v.1,v.2⟩
abbrev stubs (s : Stubs (fun i => k (f i))) := edge (f s.1) s.2
lemma tab_present [Finite I] :
    Multiset.tab (present w f) = (Multiset.tab f).bind (rows w) := by
  rw [Multiset.tab_sigma,Multiset.bind,Multiset.map_tab]
  rfl
lemma sock_stub (s) :
    onPorts (sock w edge) (present w f) (embedStub (windows w f) s) =
      external w (stubs edge f s) := socket_stub ..

lemma matches_glue {φ : Stubs (fun i => k (f i)) → Stubs (fun i => k (f i))}
    (inv : Involutive φ) (h : Fits φ (stubs edge f)) :
    (glue (windows w f) φ inv).Match (onPorts (sock w edge) (present w f)) := by
  refine (match_glue_iff ..).mpr ⟨fun i => inside w edge (f i),?_⟩
  intro s
  rw [comp_apply,comp_apply,sock_stub,sock_stub,h s]
  rfl

lemma balanced [Finite I] :
    Bal (sock w edge) ((Multiset.tab f).bind (rows w)) ↔ InBal (Multiset.tab (stubs edge f)) := by
  rw [← tab_present]
  constructor
  · rw [Bal,sockets_tab]
    intro a
    let P (s : Socket (Key w K)) : Prop := s.1.isRight ∧ s.2.isRight
    have h (i : I) (d : Dart (w (f i)).V) :
        P (socket w edge (f i) d) ↔ d ∈ Set.range (w (f i)).stub := by
      by_cases q : d ∈ Set.range (w (f i)).stub <;> simp [socket,P,external,q]
    have bd := inBal_boundary (windows w f) (s:=onPorts (sock w edge) (present w f))
      P (fun _ => and_comm) h a
    rw [← inBal_map (external w) (fun _ => rfl) (external_injective w),Multiset.map_tab,
      ← funext (sock_stub w edge f)]
    exact bd
  intro h
  obtain ⟨φ,inv,a⟩ := (inBal_tab _).mp h
  exact bal_tab.mpr ⟨_,matches_glue w edge f inv a⟩

lemma injective_present (hf : Injective f) : Injective (present w f) := by
  rintro ⟨i,v⟩ ⟨j,u⟩ h
  have : i = j := hf (congrArg Sigma.fst h)
  subst j
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj h).2)

lemma injective_sock (hf : Injective f) (hi : Injective (stubs edge f)) :
    Injective (onPorts (sock w edge) (present w f)) := by
  let z := onPorts (sock w edge) (present w f)
  have one (i : I) (d : Dart (windows w f i).V) (a : d ∉ Set.range (windows w f i).stub)
      (u) (e : z u = z (inc (windows w f) i d)) : u = inc (windows w f) i d := by
    obtain ⟨b,c⟩ := socket_unique w edge (f i) d a _ _ e
    exact Prod.ext (injective_present w f hf b) c
  unfold Injective
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_ (fun i d a e h => (one i d a e h.symm).symm)
  intro x
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_ (fun i d a e => one i d a _ e)
  intro y e
  rw [sock_stub,sock_stub] at e
  exact congrArg _ (hi (external_injective w e))

end SumProductProof.Grammar.Zipper

end

