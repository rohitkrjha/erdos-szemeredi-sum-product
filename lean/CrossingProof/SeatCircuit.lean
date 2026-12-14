import CrossingProof.SeatBounds
import CrossingProof.SeatRules
import CrossingProof.RangeTest

/- Chapter 8. §8.5. Reuse the common row circuit. Once its outputs are available, the additional gates negate a field and assemble the padded record. The input evaluation uses the actual local address and input bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1630000
noncomputable section
open Classical
namespace SumProductProof.Host.Sim

open Codec
variable {s : Scale} {A : Soup s} (S : Sim A)

variable [s.Ample]

lemma easy_three {σ : Type} {D : Signals σ} (a : Amt s) {b : σ → Amt s}
    (h : (amtCodec s).Easy (arityGate s) D 0 b) (j : Fin 3) :
    (amtCodec s).Easy (arityGate s) D (s.B 1100000) (fun t => three a (b t) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact h.mono (Nat.zero_le _)
  have sub := (Digits.const (w:=arityGate s) (S:=D) (k:=0) 0).sub h.signed_val
    (span s) (fun t => by rw [zero_sub,Int.natAbs_neg]; exact (b t).property)
  apply easy_signed_iff.mpr
  exact (sub.congr (fun t => zero_sub (b t).val)).mono (by polycost s)

def ofRow (r : A.Row) : Data s := (none,S.row r)
def ofHeader (h : s.Header) : Data s := (some h,S.exterior h)

omit [s.Ample] in
lemma row_source : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn S.ofRow) 0 id :=
  Easy.of_patch (easy_payload_iff.mp (Easy.from_input (dataCodec s) S.ofRow).snd).2.1

lemma header_source : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn S.ofHeader) 0 id :=
  Easy.of_some (Easy.from_input (dataCodec s) S.ofHeader).fst

lemma make_row : Makes (arityGate s) S.data.row.src (s.B 10100000)
    ((dataCodec s).ofFn S.ofRow) := by
  let T := S.data.row.src ∪ (S.data.ordinary.outputs S.data.coord ∪
    lowBits 2 A.weight ∪ lowBits (Soup.fields s + 2) A.exp)
  have lab := (Easy.id (w:=arityGate s) (k:=0) S.data.row).more (show S.data.row.src ⊆ T
    from Set.subset_union_left)
  have em : (amtCodec s).Easy (arityGate s) T 0 S.exponent := fun i =>
    .input (.inr (.inr ⟨i,rfl⟩))
  have a : (dataCodec s).Easy (arityGate s) T (s.B 1100000) S.ofRow := by
    refine easy_prod_iff.mpr ⟨.const none,easy_payload_iff.mpr
      ⟨.const false,(lab.patch _).mono (Nat.zero_le _),?_,easy_three oneAmt em,?_⟩⟩
    · exact fun i => .input (.inr (.inl (.inr ⟨i,rfl⟩)))
    · exact (S.easy_notes S.data.ordinary (by intro f h; exact .inr (.inl (.inl h)))).mono
        (Nat.zero_le _)
  have d := (fast_data s 0).len_le
  exact (S.data.run.keep.trans a.make).mono (by polycost s)

lemma make_header : Makes (arityGate s) s.headerCodec.src (s.B 10100000)
    ((dataCodec s).ofFn S.ofHeader) := by
  let pick (h : s.Header) := (h.1,h.2.1)
  let U := (S.data.outside.outputs S.data.coord).pull pick
  let T := s.headerCodec.src ∪ U
  have hd := Easy.id (w:=arityGate s) (k:=0) s.headerCodec
  have first : Makes (arityGate s) s.headerCodec.src (Soup.gates s) U := by
    have h := S.data.ext.pull pick
    rw [Codec.pull_src] at h
    simpa only [Nat.mul_zero,zero_add] using (hd.fst.prod hd.snd.fst).make.trans h
  have p := hd.more (show s.headerCodec.src ⊆ T from Set.subset_union_left)
  have u : (amtCodec s).Easy (arityGate s) T 0 (fun h : s.Header => pin h.2.2) :=
    easy_signed_iff.mpr p.snd.snd.fin_val.cast
  have a : (dataCodec s).Easy (arityGate s) T (s.B 1200000) S.ofHeader := by
    refine easy_prod_iff.mpr ⟨p.some.mono (Nat.zero_le _),easy_payload_iff.mpr
      ⟨.const false,.const _,.const _,fun j => ?_,?_⟩⟩
    · refine (Easy.ite (p.fst.eq_const (base s)) (easy_three S.cap u j)
        (.const (k:=0) zeroAmt)).mono ?_
      rw [Scale.pid_len]
      polycost s
    · exact (((S.easy_notes S.data.outside Set.Subset.rfl).pull pick).more
        Set.subset_union_right).mono (Nat.zero_le _)
  have d := (fast_data s 0).len_le
  exact (first.keep.trans a.make).mono (by polycost s)

end SumProductProof.Host.Sim

end

