import CrossingProof.FirstCompression

/- Chapter 8. §8.7. Retain the actual binary format of the first description. The two finite alphabets of its labels and destinations have inexpensive canonical-word tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

structure Book (s : Scale) where
  A : Soup s
  small : A.SmallA
  fmt : A.Brief
  key : fmt.label.Fast (smallArity s) (s.B 400000)
  coord : fmt.coord.Fast (smallArity s) (s.B 400000)

open First Separator.Fast
variable [s.Ample]
def fromLibrary (B : Library s) (h : Narrow B) : Book s := by
  have names_ok : Nat.clog 2 (names s) ≤ s.B 10010 := by
    rw [← len_fin]
    exact fits s (by omega)
  have c := ((B.code_fast h).prod (stampFast s (w:=smallArity s))).prod fast_port
  have d : Nat.clog 2 (Nat.card B.D) ≤ s.B 2 := Scale.local_log h.dim (by decide)
  have raw := fast_bool.prod ((s.fast_pidCodec (w:=smallArity s)).prod fast_bool)
  exact {
    A := (B.tag h).soup
    small := small_rows _ h.dim
    fmt := B.brief h
    key := (fast_fin _).mono (by polycost s)
    coord := (raw.sum ((fast_tiny B.D).sum (c.prod c))).mono (by polycost s) }

end SumProductProof.Second

end

