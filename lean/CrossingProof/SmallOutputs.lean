import CrossingProof.CompressedIdentity

/- Chapter 8. §8.7. Index a circuit output list before padding. An absent destination contributes zero. Depth n pays one extra scale unit per disjoint union, while the signed fields keep a fixed width. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

abbrev room (s : Scale) (n : ℕ) := s.B (400000+n)
abbrev fee (s : Scale) (n : ℕ) := s.B (1200000+n)
abbrev amplitude (s : Scale) := 2^(s.B 500000)

def give (a : Option C) (z : ℤ) := a.elim (0 : C → ℤ) (fun i => postAt i z)

structure Channels (s : Scale) (x : Codec X) (c : Codec C) (n : ℕ) where
  I : Type
  [fin : Fintype I]
  count : Nat.card I ≤ room s n
  dest : I → X → Option C
  value : I → X → ℤ
  access : ∀ i, c.option.Easy (fan s) x.src (fee s n) (dest i)
  digits : ∀ i, Digits (fan s) x.src (fee s n) (value i)
  bound : ∀ i r, (value i r).natAbs ≤ amplitude s
attribute [instance] Channels.fin

def Channels.net (u : Channels s x c n) (r : X) := ∑ i, give (u.dest i r) (u.value i r)

def Emit (s : Scale) (x : Codec X) (c : Codec C) (n : ℕ) (f : X → C → ℤ) :=
  ∃ u : Channels s x c n, ∀ r, f r = u.net r

lemma fee_le {a b : ℕ} (s : Scale) (h : a ≤ b) : fee s a ≤ fee s b :=
  s.B_mono (Nat.add_le_add_left h _)
lemma room_le {a b : ℕ} (s : Scale) (h : a ≤ b) : room s a ≤ room s b :=
  s.B_mono (Nat.add_le_add_left h _)
lemma fee_succ (s : Scale) (n) : fee s n+1 ≤ fee s (n+1) := by
  have h : 1 ≤ fee s n := s.B_pos _
  simpa only [fee,max_self,add_assoc] using Scale.Bsum (s:=s)
    (i:=1200000+n) (j:=1200000+n) le_rfl h
lemma room_sum (s : Scale) (n m) :
    room s n + room s m ≤ room s (max n m+1) := by
  refine (Scale.Bsum (s:=s) (i:=400000+n) (j:=400000+m) le_rfl le_rfl).trans ?_
  exact s.B_mono (by omega)

lemma Emit.mono {f : X → C → ℤ} (h : Emit s x c n f) (e : n ≤ m) : Emit s x c m f := by
  obtain ⟨u,h⟩ := h
  exact ⟨⟨u.I,u.count.trans (room_le s e),u.dest,u.value,
    fun i => (u.access i).mono (fee_le s e),fun i => (u.digits i).mono (fee_le s e),u.bound⟩,h⟩

end SumProductProof.Second

end

