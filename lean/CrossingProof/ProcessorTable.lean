import CrossingProof.CableFields

/- Chapter 8. §8.5. One ordinary Boolean verifier handles both the common zero branch and all packed states. The zero branch contributes only at pin zero. Every other malformed encoding has weight zero. -/
set_option autoImplicit false
set_option maxHeartbeats 2340000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

def table (x : s.Invoc) : ℤ :=
  if x.2 = quiet s then (if x.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) x

def verifier (s : Scale) [s.Ample] : Host s := fun p b i c => table ((p,b,i),c)

lemma table_quiet (h : s.Header) : table (h,quiet s) = if h.2.2.val = 0 then 1 else 0 :=
  ite_eq_left rfl
lemma table_pack (h : s.Header) (z : Star s) : table (h,pack z) = sign (h,z) := by
  rw [table,ite_eq_right (pack_ne z)]
  exact (easy_decode s 0).injective.extend_apply sign _ (h,z)

lemma support (h : s.Header) (c : s.Cables) (e : table (h,c) ≠ 0) :
    c = quiet s ∨ ∃ z, pack z = c := by
  by_cases p : c = quiet s
  · exact .inl p
  right
  by_contra r
  apply e
  rw [table,ite_eq_right p,Function.extend_apply']
  rintro ⟨a,ha⟩
  exact r ⟨a.2,congrArg Prod.snd ha⟩

lemma table_bound (h : s.Header) (c : s.Cables) : |table (h,c)| ≤ 1 := by
  by_cases e : table (h,c) = 0
  · simp [e]
  rcases support h c e with rfl|⟨z,rfl⟩
  · rw [table_quiet]
    split <;> decide
  rw [table_pack]
  exact sign_abs _

lemma verifier_fast (s : Scale) [s.Ample] : (verifier s).Fast := by
  refine ⟨fun _ _ _ _ => table_bound _ _,?_⟩
  have h := Easy.id s.invocCodec (w:=0) (k:=0)
  have pin0 := (h.fst.snd.snd.eq_const 0).congr (fun _ => Fin.ext_iff)
  have n := (fast_site s 0).extend_digits (easy_encode s 0) (easy_decode s 0) (digits_sign s 0)
  refine (Digits.ite (h.snd.eq_const (quiet s))
    (Digits.ite pin0 (.const (k:=0) 1) (.const (k:=0) 0)) n).mono ?_
  rw [Nat.mul_zero,Scale.cables_len]
  have a := (s.fast_pinCodec (w:=0)).len_le
  have d := (s.fast_invocCodec (w:=0)).len_le
  polycost s

end SumProductProof.Host

end

