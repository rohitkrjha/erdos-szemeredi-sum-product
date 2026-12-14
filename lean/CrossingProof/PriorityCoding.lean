import CrossingProof.Sockets

/- Chapter 8. §8.4. Number all endpoint symbols used on favored records first. One numbering is used in both directions of an edge, including when only one record has level zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable {X Y K K' V : Type} [Finite X] [Finite Y]

lemma code_one (f : X → K) :
    ∃ a : K → ℕ, Set.InjOn a (Set.range f) ∧ ∀ x, a (f x) < Nat.card X := by
  let e := Finite.equivFin (Set.range f)
  let a (k) := if h : k ∈ Set.range f then (e ⟨k,h⟩).val else 0
  have key (k) (h : k ∈ Set.range f) : a k = (e ⟨k,h⟩).val := dite_eq_left h
  refine ⟨a,?_,?_⟩
  · intro k hk l hl eq
    rw [key _ hk,key _ hl] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  intro x
  rw [key _ (Set.mem_range_self x)]
  exact (Fin.isLt _).trans_le (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)

lemma code_two (f : X → K) (g : Y → K) :
    ∃ a : K → ℕ, Set.InjOn a (Set.range f) ∧
      (∀ x, a (f x) < Nat.card X + Nat.card Y) ∧ (∀ y, a (g y) < Nat.card Y) := by
  obtain ⟨a,inj,ha⟩ := code_one f
  obtain ⟨u,i,hu⟩ := code_one g
  have bound (k) (e : k ∈ Set.range g) : u k < Nat.card Y := by
    obtain ⟨y,rfl⟩ := e
    exact hu y
  let enc k := if k ∈ Set.range g then u k else a k + Nat.card Y
  refine ⟨enc,?_,?_,fun y => by simp [enc,hu]⟩
  · intro v hv w hw
    unfold enc
    split_ifs with e d d
    · exact i e d
    · have := bound v e; omega
    · have := bound w d; omega
    · exact fun h => inj hv hw (Nat.add_right_cancel h)
  intro x
  unfold enc
  split
  next e => exact (bound _ e).trans_le (Nat.le_add_left ..)
  exact Nat.add_lt_add_right (ha x) _

def SameMatches (s : X → Port → Socket K) (t : X → Port → Socket K') :=
  ∀ {x i y j}, s x i = (s y j).swap ↔ t x i = (t y j).swap

omit [Finite X] in
lemma SameMatches.match_iff {s : X → Port → Socket K} {t : X → Port → Socket K'}
    (h : SameMatches s t) {G : Map V} {f : V → X} :
    G.Match (onPorts s f) ↔ G.Match (onPorts t f) :=
  ⟨fun g d => h.mp (g d), fun g d => h.mpr (g d)⟩

def Socket.ends (s : X → Port → Socket K) (z : X × Port × Bool) :=
  if z.2.2 then (s z.1 z.2.1).1 else (s z.1 z.2.1).2

lemma Socket.recode (s : X → Port → Socket K) (P : X → Prop) :
    ∃ t : X → Port → Socket ℕ, SameMatches s t ∧
      (∀ x i, max (t x i).1 (t x i).2 < Nat.card X * 16) ∧
      (∀ x, P x → ∀ i, max (t x i).1 (t x i).2 < Nat.card {x // P x} * 8) := by
  obtain ⟨a,h,b,c⟩ := code_two (ends s) (fun z : Subtype P × Port × Bool => ends s (z.1,z.2))
  simp only [Port,Nat.card_prod,Nat.card_fin,show Nat.card Bool = 2 by simp] at b c
  refine ⟨fun x i => (a (s x i).1,a (s x i).2),?_,?_,?_⟩
  · intro x i y j
    constructor
    · intro e; dsimp only; rw [e]; rfl
    exact fun e => Prod.ext
      (h ⟨(x,i,true),rfl⟩ ⟨(y,j,false),rfl⟩ (congrArg Prod.fst e))
      (h ⟨(x,i,false),rfl⟩ ⟨(y,j,true),rfl⟩ (congrArg Prod.snd e))
  · intro x i
    have : Nat.card (Subtype P) ≤ Nat.card X :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    exact (max_lt (b (x,i,true)) (b (x,i,false))).trans_le (by omega)
  exact fun x hx i => max_lt (c (⟨x,hx⟩,i,true)) (c (⟨x,hx⟩,i,false))

end SumProductProof

end

