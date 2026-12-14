import CrossingProof.StateSize
import CrossingProof.OutputExtension

/- Chapter 8. §8.5. Use one field from each end of a cable. Two reflected marker positions distinguish this encoding from the all-zero wiring. All other unused bits are fixed to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

def middle (s : Scale) [s.Ample] : Fin s.n :=
  ⟨(stateCodec s).len,by have := length_ok s; omega⟩

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if h : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_,h⟩)
  else if g : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_,g⟩)
  else decide (j = middle s ∨ j.rev = middle s)

lemma pair_rev (a b : State s) (j : Fin s.n) :
    pair a b j = pair b a j.rev := by
  simp only [pair,Fin.rev_rev]
  split_ifs
  · have := length_ok s
    have h := Fin.val_rev j
    omega
  · rfl
  · rfl
  · exact decide_eq_decide.mpr or_comm

def index (s : Scale) [s.Ample] (i : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos i).val,by
    have h : ((stateCodec s).pos i).val < (stateCodec s).len := Fin.isLt _
    have := length_ok s
    omega⟩

lemma pair_index (a b : State s) (i) :
    pair a b (index s i) = (stateCodec s).val a i := by
  have h : ((stateCodec s).pos i).val < (stateCodec s).len := Fin.isLt _
  simp only [pair,index,dite_eq_left h,Fin.eta,Equiv.symm_apply_apply]

lemma pair_other (a b : State s) (i) :
    pair a b (index s i).rev = (stateCodec s).val b i := by
  rw [← pair_rev,pair_index]

lemma pair_mark (a b : State s) : pair a b (middle s) = true := by
  have g : ¬ (middle s).rev.val < (stateCodec s).len := by
    have := length_ok s
    change ¬ s.n - ((stateCodec s).len+1) < _
    omega
  have e : ¬(middle s).val < (stateCodec s).len := lt_irrefl _
  rw [pair,dite_eq_right e,dite_eq_right g]
  simp

def pack (v : Star s) : s.Cables := fun d => pair (v none) (v (some d))
def encode (a : Site s) : s.Invoc := (a.1,pack a.2)
def quiet (s : Scale) : s.Cables := fun _ _ => false

lemma pack_ne (v : Star s) : pack v ≠ quiet s := by
  intro h
  have e := congrFun (congrFun h ⟨0,s.L_pos⟩) (middle s)
  rw [pack,pair_mark] at e
  exact Bool.false_ne_true e.symm

lemma easy_encode (s : Scale) [s.Ample] (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have a := Easy.id (siteCodec s) (w:=w) (k:=0)
  refine easy_prod_iff.mpr ⟨a.fst,easy_pi_iff.mpr (fun d j => ?_)⟩
  change Fin s.n at j
  change Bit _ _ _ (fun x : Site s => pair (x.2 none) (x.2 (some d)) j)
  unfold pair
  split_ifs
  · exact a.snd.apply none _
  · exact a.snd.apply (some d) _
  · exact Bit.const _

lemma easy_decode (s : Scale) [s.Ample] (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have a := Easy.from_input s.invocCodec encode (w:=w) (k:=0)
  refine easy_prod_iff.mpr ⟨a.fst,easy_pi_iff.mpr ?_⟩
  rintro (_|d) j
  · exact (a.snd.apply ⟨0,s.L_pos⟩ (index s j)).congr (fun _ => pair_index ..)
  · exact (a.snd.apply d (index s j).rev).congr (fun _ => pair_other ..)

end SumProductProof.Host

end

