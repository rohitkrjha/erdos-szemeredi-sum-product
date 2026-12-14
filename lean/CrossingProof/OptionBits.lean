import CrossingProof.CircuitDomain

/- Chapter 8. §8.5. Use a presence bit and zero inactive fields. A tagged pair of these records must have exactly one active component. -/
set_option autoImplicit false
set_option maxHeartbeats 1130000
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable (c : Codec α) (d : Codec β)

def option : Codec (Option α) where
  idx := Unit ⊕ c.idx
  val a := Sum.elim (fun _ => a.isSome) (a.elim (fun _ => false) c.val)
  inj a b h := by
    have e : a.isSome = b.isSome := congrFun h (.inl ())
    cases a <;> cases b <;> try cases e
    · rfl
    exact congrArg some (c.inj (funext fun i => congrFun h (.inr i)))

def sum : Codec (α ⊕ β) := (c.option.prod d.option).restrict
  (fun a => (a.getLeft?,a.getRight?)) (by rintro (a|a) (b|b) <;> simp)

@[simp] lemma len_option : c.option.len = 1+c.len := by simp [len,option,Nat.card_sum]
@[simp] lemma len_sum : (c.sum d).len = (1+c.len)+(1+d.len) := by
  change (c.option.prod d.option).len = _
  rw [len_prod,len_option,len_option]

variable {c d} {x : σ → α} {z : σ → Option α}

lemma Easy.some (a : c.Easy w S k x) : c.option.Easy w S k (fun t => some (x t)) := by
  rintro (_|i)
  · exact Bit.const true
  · exact a i
lemma Easy.of_some (a : c.option.Easy w S k (fun t => Option.some (x t))) :
    c.Easy w S k x := fun i => a (.inr i)
lemma Easy.isSome (a : c.option.Easy w S k z) :
    Bit w S k (fun t => (z t).isSome) := a (.inl ())
lemma Easy.get (a : c.option.Easy w S k z) (g : ∀ t, (z t).isSome) :
    c.Easy w S k (fun t => (z t).get (g t)) := of_some (a.congr (by simp))

lemma Fast.option (a : c.Fast w k) : c.option.Fast w (3*k+1) where
  len_le := by rw [len_option]; have := a.len_le; omega
  test := by
    let data (v : c.option.idx → Bool) (i : c.idx) := v (.inr i)
    have r : (word _).Easy w (coords c.option.idx) 0 data := fun _ => .coord _
    let bit := (Bit.coord (I:=c.option.idx) (w:=w) (k:=0) (.inl ())).test
    refine ((bit.ite (a.check_input data r) (r.eq_const (fun _ => false))).congr ?_).mono ?_
    · intro v
      constructor
      · intro h
        split at h
        · rename_i t
          obtain ⟨b,hb⟩ := h
          refine ⟨some b,funext ?_⟩
          rintro (_|j)
          · exact t.symm
          · exact congrFun hb j
        · rename_i t
          refine ⟨none,funext ?_⟩
          rintro (_|j)
          · exact (Bool.eq_false_iff.mpr t).symm
          · exact (congrFun h j).symm
      · rintro ⟨_|b,rfl⟩
        · exact rfl
        · exact ⟨b,rfl⟩
    · have h : (word c.idx).len ≤ k := a.len_le
      omega

lemma Fast.restrict (a : c.Fast w k) {g : β → α} {inj : Function.Injective g}
    (h : Test w c.src l (fun x => x ∈ Set.range g)) :
    (c.restrict g inj).Fast w (k+l+1) := by
  obtain ⟨p,t,e⟩ := h.extend_src
  refine ⟨a.len_le.trans (by omega),(a.test.and t).congr ?_⟩
  intro u
  constructor
  · rintro ⟨⟨v,rfl⟩,hv⟩
    obtain ⟨b,rfl⟩ := (e v).mp hv
    exact ⟨b,rfl⟩
  · rintro ⟨b,rfl⟩
    exact ⟨⟨g b,rfl⟩,(e _).mpr ⟨b,rfl⟩⟩

end SumProductProof.Codec

end

