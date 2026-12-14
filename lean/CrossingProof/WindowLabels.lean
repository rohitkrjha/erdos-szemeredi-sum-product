import CrossingProof.WindowPorts

/- Chapter 8. §8.4. Interior ports are named by their incidence and its mate in the chosen window. Exterior ports keep their old labels in a disjoint summand. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Zipper

open Function Window
variable {T K I : Type} {b : ℕ} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

def rows (t : T) : Multiset (Vert w) := Multiset.tab (Sigma.mk t)
abbrev Key (K : Type) := Dart (Vert w) ⊕ K
def external (s : Socket K) : Socket (Key w K) := (Sum.inr s.1,Sum.inr s.2)
lemma external_injective : Injective (external w (K:=K)) := fun _ _ e =>
  Prod.ext (Sum.inr.inj (congrArg Prod.fst e)) (Sum.inr.inj (congrArg Prod.snd e))

def socket (t : T) (d : Dart (w t).V) : Socket (Key w K) :=
  if h : d ∈ Set.range (w t).stub then external w (edge t h.choose)
  else (Sum.inl (inc w t d),Sum.inl (inc w t ((w t).G.flip d)))
def sock (r : Vert w) (p : Port) := socket w edge r.1 (r.2,p)

lemma socket_stub (t : T) (i : Fin (k t)) :
    socket w edge t ((w t).stub i) = external w (edge t i) := by
  have e : (w t).stub i ∈ Set.range (w t).stub := ⟨i,rfl⟩
  simp only [socket,e,↓reduceDIte,(w t).inj e.choose_spec]

lemma inside (t : T) : (w t).Inside (socket w edge t) := by
  intro d h
  rw [socket,dite_eq_right ((w t).flip_out h),socket,dite_eq_right h,(w t).G.involutive]
  rfl

lemma socket_unique (t : T) (d : Dart (w t).V) (a : d ∉ Set.range (w t).stub)
    (r : Vert w) (p : Port) (e : sock w edge r p = socket w edge t d) :
    r = ⟨t,d.1⟩ ∧ p = d.2 := by
  have c := congrArg Prod.fst e
  rw [socket,dite_eq_right a,sock,socket] at c
  split at c
  · cases c
  have eq := Sum.inl.inj c
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

lemma count_eq [DecidableEq (Vert w)] {m : Multiset (Vert w)}
    (h : Bal (sock w edge) m) (t : T) (u v : (w t).V) :
    m.count ⟨t,u⟩ = m.count ⟨t,v⟩ := by
  apply ((w t).conn u v).const (fun x => m.count ⟨t,x⟩)
  intro d
  by_cases a : d ∈ Set.range (w t).stub
  · obtain ⟨i,rfl⟩ := a
    rw [(w t).fixed]
  exact h.count_eq (socket_unique w edge t d a)
    (socket_unique w edge t _ ((w t).flip_out a)) (inside w edge t d a)

end SumProductProof.Grammar.Zipper

end

