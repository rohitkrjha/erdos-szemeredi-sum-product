import CrossingProof.ProfileCheck

/- Chapter 8. §8.4. On a genuine old panel the two certificates are successively forced. Structural labels and all neighborhood entries are consequently unique. -/
set_option autoImplicit false
set_option maxHeartbeats 1360000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable {V : Type} [Finite V] {G : Map V}

lemma unique_lift (a : V → Profile b D K Z)
    (hp : G.Panel (fun v => (a v).1)) (hs : Nat.card V ≤ n) :
    ∃! f : V → p.Tile, (∀ v, a v = p.data (f v)) ∧ G.Match (onPorts p.sock f) := by
  let t v := (a v).1
  obtain ⟨c,hc,un⟩ := p.cert.valid G t hs hp
  let name v := p.cert.name (c v)
  have i : Injective name := (p.cert.sound G t (hp.each 0) c hc).2.1
  obtain ⟨s,h,u⟩ := p.sep.valid G name i
  let labels (v : V) : p.Label := (a v,c v,s v)
  let lift (v : V) : p.Tile := ⟨G.env labels v,hc v,h v⟩
  refine ⟨lift,⟨fun _ => rfl,G.match_env_of labels⟩,?_⟩
  rintro f ⟨d,m⟩
  have ec : (fun v => (f v).val.self.2.1) = c := by
    apply un
    intro v
    dsimp only [t]
    rw [funext d]
    exact (p.pass m v).1
  have es : (fun v => (f v).val.self.2.2) = s := by
    apply u
    intro v
    unfold name
    rw [← ec]
    exact (p.pass m v).2
  have e : (fun v => (f v).val.self) = labels :=
    funext fun v => Prod.ext (d v).symm (Prod.ext (congrFun ec v) (congrFun es v))
  exact funext fun v => Subtype.ext ((p.realize m v).trans (congrArg (fun l => G.env l v) e))

end SumProductProof.Grammar.Reset

end

