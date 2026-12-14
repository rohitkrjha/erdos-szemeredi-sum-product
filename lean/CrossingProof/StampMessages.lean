import CrossingProof.AllMessages

/- Chapter 8. §8.7. There is exactly one header per active stamp and one demanded bit value at every terminal of that stamp. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

abbrev stamp (i : p.Used) : B.Stamp := (p.key i,p.len i)
lemma stamp_inj : Function.Injective p.stamp :=
  fun _ _ e => p.distinct (congrArg (fun x : B.Stamp => x.1) e)

lemma stamps : p.headers.map Prod.fst = Multiset.tab p.stamp := by
  rw [headers,Multiset.map_tab]
  rfl

lemma single (i : p.Used) : (Multiset.tab p.stamp).count (p.stamp i) = 1 := by
  have p1 := Multiset.nodup_iff_count_le_one.mp (Multiset.nodup_tab.mpr p.stamp_inj) (p.stamp i)
  exact le_antisymm p1 (Multiset.count_pos.mpr (Multiset.mem_tab.mpr ⟨i,rfl⟩))

lemma requested (i : p.Used) (a : Fin (B.terminals (p.len i))) (b : Bool)
    (h : B.say (p.stamp i) a b ∈ B.wants p.headers p.lines) : b = p.bits i a := by
  rw [p.wants_eq,Multiset.mem_sum] at h
  obtain ⟨j,_,m⟩ := h
  obtain ⟨u,e⟩ := Multiset.mem_tab.mp m
  have f : p.key j = p.key i := congrArg (fun z : B.Message => z.1.1) e
  have eq := p.distinct f
  subst j
  have pu : (⟨p.len i,u⟩ : B.Pin) = ⟨p.len i,a⟩ := congrArg (fun z : B.Message => z.1.2) e
  have g : u = a := eq_of_heq (Sigma.mk.inj pu).2
  subst u
  exact (congrArg Prod.snd e).symm

end SumProductProof.Second.Book.Profile

end

