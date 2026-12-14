import CrossingProof.CubeCode

/- Chapter 8. §8.6. Order the host boundary by the encoded header followed by consecutive cable blocks. This is a permutation of the input coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Scale

variable (s : Scale)

abbrev headLen := s.headerCodec.len
abbrev ports := s.headLen + s.L*s.n
abbrev socket (a : Fin s.L) (j : Fin s.n) : Fin s.ports :=
  Fin.natAdd s.headLen (finProdFinEquiv (a,j))
def slotH (i : Fin s.headLen) : Fin s.ports := i.castAdd _
def stamp (u : s.Header) (i : Fin s.headLen) :=
  s.headerCodec.val u ((Finite.equivFin _).symm i)

def around (u : s.Invoc) : Fin s.ports → Bool :=
  Fin.addCases (s.stamp u.1) (fun t => Function.uncurry u.2 (finProdFinEquiv.symm t))

@[simp] lemma at_head (u : s.Invoc) (i) : s.around u (s.slotH i) = s.stamp u.1 i := by
  simp [around,slotH]

@[simp] lemma at_socket (u : s.Invoc) (a j) : s.around u (s.socket a j) = u.2 a j := by
  rw [socket,around,Fin.addCases_right,Equiv.symm_apply_apply]
  rfl

lemma split_ports (i : Fin s.ports) :
    (∃ k, i = s.slotH k) ∨ (∃ a j, i = s.socket a j) := by
  refine Fin.addCases (fun k => .inl ⟨k,rfl⟩) (fun t => .inr ?_) i
  obtain ⟨⟨a,j⟩,rfl⟩ := finProdFinEquiv.surjective t
  exact ⟨a,j,rfl⟩

lemma around_inj : Function.Injective s.around := by
  intro u v e
  refine Prod.ext (s.headerCodec.inj (funext fun i => ?_)) (funext fun a => funext fun j => ?_)
  · obtain ⟨j,rfl⟩ := (Finite.equivFin s.headerCodec.idx).symm.surjective i
    exact (s.at_head u j).symm.trans ((congrFun e (s.slotH j)).trans (s.at_head v j))
  simpa only [at_socket] using congrFun e (s.socket a j)

lemma around_easy {w k : ℕ} :
    (Codec.word _).Easy w s.invocCodec.src k s.around := by
  have whole : s.invocCodec.Easy w s.invocCodec.src k id := .id _
  intro i
  change Bit _ _ _ (fun u => s.around u i)
  rcases s.split_ports i with ⟨k,rfl⟩|⟨a,j,rfl⟩
  · simp_rw [at_head]
    exact whole.fst _
  simp_rw [at_socket]
  exact whole.snd.apply a j

end SumProductProof.Scale

end

