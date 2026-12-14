import CrossingProof.BasicCodes

/- Chapter 8. §8.5. Order a finite alphabet by the natural number formed from its encoded bits. The order comparison uses an ordinary integer comparator. -/
set_option autoImplicit false
set_option maxHeartbeats 1130000
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable (c : Codec α)

def pos := Finite.equivFin c.idx

def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)),Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    have g : Nat.ofBits (fun i => c.val a (c.pos.symm i)) =
        Nat.ofBits (fun i => c.val b (c.pos.symm i)) := congrArg Fin.val e
    refine c.inj (funext fun i => ?_)
    simpa only [testBit_ofBits_fin,Equiv.symm_apply_apply] using
      congrArg (fun n => Nat.testBit n (c.pos i)) g

@[instance_reducible] def order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective

variable {c} {x y : σ → α}
lemma Easy.encNat (h : c.Easy w S k x) :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) :=
  easy_fin_iff.mpr ((NDigits.ofBits_iff (a:=fun (s : σ) i => c.val (x s) (c.pos.symm i))).mpr
    (fun i => h (c.pos.symm i)))

lemma Easy.order_le (a : c.Easy w S k x) (b : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)+1) (fun t => c.order.le (x t) (y t)) :=
  a.encNat.fin_val.le b.encNat.fin_val _ (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
lemma Easy.order_lt (a : c.Easy w S k x) (b : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)) (fun t => c.order.lt (x t) (y t)) :=
  a.encNat.fin_val.lt b.encNat.fin_val _ (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)

end SumProductProof.Codec

end

