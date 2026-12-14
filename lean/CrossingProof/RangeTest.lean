import CrossingProof.CircuitDomain

/- Chapter 8. §8.5. Test membership in a coded image by reading back the argument, checking its format and comparing all outputs of one execution. -/
set_option autoImplicit false
set_option maxHeartbeats 1130000
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable {c : Codec α} {d : Codec β} {f : α → β}

lemma Fast.image_checked (a : c.Fast w k)
    (out : Makes w c.src l (d.ofFn f)) (read : c.Easy w (d.ofFn f) 0 id) :
    Test w d.src (l+(k+d.len*2+1)) (fun b => b ∈ Set.range f) := by
  obtain ⟨u,hu,undo⟩ := read.decoder
  obtain ⟨A,gen,contains⟩ := out.extend (coords_pull_val c).symm.subset
  choose v hv ev using fun i => contains (show (fun t => d.val (f t) i) ∈ d.ofFn f from ⟨i,rfl⟩)
  have mk : Makes w d.src l (A.pull u) := by
    have g := gen.pull u
    rw [show (coords c.idx).pull u = (word _).ofFn u from Signals.pull_range ..] at g
    simpa only [Nat.mul_zero,zero_add] using hu.make.trans g
  let T := d.src ∪ A.pull u
  have chk : Test w T k (fun b => u b ∈ Set.range c.val) :=
    (a.check_input u hu).more Set.subset_union_left
  have eq : Test w T (d.len*2) (fun b => ∀ i, v i (u b) = d.val b i) := by
    apply Test.all (k:=1)
    intro i
    have lhs : Bit w T 0 (fun b => v i (u b)) := .input (.inr ⟨_,hv i,rfl⟩)
    exact lhs.eq ((Bit.src (k:=0) d i).more Set.subset_union_left)
  refine ((chk.and eq).after mk.keep).congr fun b => ?_
  constructor
  · rintro ⟨⟨x,hx⟩,e⟩
    refine ⟨x,d.inj (funext fun i => ?_)⟩
    exact (congrFun (ev i) x).symm.trans (by change v i (c.val x) = _; rw [hx,e])
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x,(undo x).symm⟩,fun i => by rw [undo]; exact congrFun (ev i) x⟩

lemma Fast.test_image (a : c.Fast w k)
    (out : d.Easy w c.src l f) (read : c.Easy w (d.ofFn f) 0 id) :
    Test w d.src (d.len*l+(k+d.len*2+1)) (fun b => b ∈ Set.range f) :=
  a.image_checked out.make read

end SumProductProof.Codec

end

