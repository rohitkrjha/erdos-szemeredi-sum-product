import CrossingProof.ProfileSpace
import CrossingProof.Repartition

/- Chapter 8. §8.4. A record of level h can only have states from the old list through level h. At level zero both outgoing and incoming messages use the shorter codes. -/
set_option autoImplicit false
set_option maxHeartbeats 1360000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable [Finite D]

lemma level (r : p.deck.R) : p.deck.heat r ≤ K :=
  Nat.le_of_lt_succ (p.data r).2.2.1.isLt

lemma states (r : p.deck.R) : Nat.card (p.deck.rule r).state ≤ 2^((p.deck.heat r+1)*w) := by
  let f : (p.deck.rule r).state → {s // U.heat s ≤ p.deck.heat r} :=
    fun s => ⟨s.1,(p.proj.heat ⟨r,s⟩).le⟩
  exact (Nat.card_le_card_of_injective f (fun _ _ h => by
    have a := congrArg Subtype.val h
    exact Subtype.ext a)).trans
    (p.well.records _)

lemma rule_size (r : p.deck.R) (m : ℕ) (b : (p.deck.heat r+1)*w ≤ m)
    (h : ∀ s, U.heat s = p.deck.heat r → ∀ i,
      max (p.send s i).1 (p.send s i).2 < 2^m) : (p.deck.rule r).Small m where
  card := (p.states r).trans (Nat.pow_le_pow_right (by decide) b)
  fst s i := (le_max_left ..).trans_lt (h s.1 (p.proj.heat ⟨r,s⟩) i)
  snd s i := (le_max_right ..).trans_lt (h s.1 (p.proj.heat ⟨r,s⟩) i)
  wt := p.deck.cheap _

lemma ready {e : ℕ} (hb : b ≤ n) (h : Nat.card p.sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) : Ready p.deck w Z n where
  size := by
    rintro x ⟨m,v⟩
    obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨G,g⟩ := v.exists_match rfl
    change (Multiset.tab f).card ≤ _
    rw [Multiset.card_tab]
    exact (p.sound g (v.nonempty rfl) v.roots.le).2.2.2
  heat := p.level
  charge r d := abs_le.mpr (Finset.mem_Icc.mp ((p.data r).2.2.2 d).property)
  vocabulary := (p.footprint hb h).trans hc
  states := p.states
  small r := p.rule_size r _ (Nat.mul_le_mul (Nat.add_le_add_right (p.level r) 1) (by omega))
    (fun s _ => p.max_send s)
  clean r h0 := p.rule_size r _ (by rw [h0]; omega) (fun s a => p.max_clean s (a.trans h0))

end SumProductProof.Grammar.Reset

end

