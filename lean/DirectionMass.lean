import PrimeMass
import CommonWires
import ParallelDoubling

/- For each displacement we double the main tensor and concatenate
parallel wires. After n steps the auxiliary real norm is paid just once. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {H : Book S} {ρ u v g : ℝ} {P : Finset ℕ} {D : Finset S} {d : S}
    {T W : Pack S}

def Pack.shift (T : Pack S) (d : S) : Pack S := ⟨T.X,T.B.shift d,T.x,T.live⟩

def Receives (H : Book S) (ρ : ℝ) (P : Finset ℕ) (D : Finset S) (T : Pack S) (g : ℝ) :=
  ∀ p ∈ P, Ride H p ρ (directed D) T.B T.x (T.bill H - g)

def Mass (H : Book S) (ρ : ℝ) (P : Finset ℕ) (D : Finset S) :=
  ∀ T : Pack S, ∀ u g : ℝ, 0 ≤ u → Arch T.x u → 0 < g →
    Receives H ρ P D T g → (P.card:ℝ)*g ≤ 8*ρ*u

omit [NormedSpace ℝ S] in
lemma Pack.bill_shift (hg : Geometric H) (T : Pack S) (d : S) : (T.shift d).bill H = T.bill H :=
  hg.real T.B T.x d

lemma Receives.double (h : Receives H ρ P D (T.pair W) g)
    (hg : Geometric H) (hw : Parallel d W) :
    ∃ V : Pack S, Parallel (d+d) V ∧ weight V.x = weight W.x ∧
      Receives H ρ P D ((T.pair (T.shift d)).pair V) (2*g) := by
  obtain ⟨V,hv,ev,bv,r⟩ := hw.double hg
  refine ⟨V,hv,ev,fun p hp => ?_⟩
  have a := h p hp
  have b := (a.product (a.shift_sites hg d)).move
    (rearrange T.B W.B (T.B.shift d) (W.B.shift d) T.x W.x T.x W.x)
  have c := b.move ((Board.res_refl _ _).tmul r)
  rw [Pack.bill_pair,Pack.bill_pair,Pack.bill_shift hg,bv]
  apply c.mono
  rw [Pack.bill_pair]
  exact le_of_eq (by ring)


lemma Receives.amplify (h : Receives H ρ P D (T.pair W) g)
    (hg : Geometric H) (hw : Parallel d W) (hm : Mass H ρ P D)
    (hu : 0 ≤ u) (ha : Arch T.x u) (hv : 0 ≤ v) (hb : Arch W.x v) (he : 0 < g)
    (n : ℕ) :
    2^n * ((P.card:ℝ)*g) ≤ 8*ρ*(2^n*u+v) := by
  induction n generalizing T W d u g with
  | zero =>
    rw [pow_zero,one_mul,one_mul]
    exact hm _ _ _ (add_nonneg hu hv) (ha.tmul hb) he h
  | succ n ih =>
    obtain ⟨V,hV,eV,q⟩ := h.double hg hw
    have hh : Arch V.x v := by rw [Arch,eV]; exact hb
    have k := ih q hV (add_nonneg hu hu) (ha.tmul ha) hh (by positivity)
    rw [pow_succ]
    linarith only [k]

lemma Mass.insert (hm : Mass H ρ P D) (hg : Geometric H) (d : S) :
    Mass H ρ P (insert d D) := by
  intro T u g hu ha he h
  obtain ⟨W,hw,z⟩ := Ride.common_direction h
  obtain ⟨v,hv,hb⟩ := Arch.exists_rate W.x
  have q : Receives H ρ P D (T.pair W) g := by
    intro p hp
    rw [Pack.bill_pair,add_sub_right_comm]
    exact z p hp
  by_contra! err
  have pos := sub_pos.mpr err
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (8*ρ*v/(P.card*g-8*ρ*u))
    (by norm_num : (1:ℝ) < 2)
  linarith only [(div_lt_iff₀ pos).mp hn,q.amplify hg hw hm hu ha hv hb he n]


end
end Ledger
