import BoardSelectedPosition

/- After the position is also recorded at L the entries may be
put into the same order everywhere. The pull uses a different
permutation at each site and becomes uniform on the diagonal. -/
set_option autoImplicit false
set_option maxHeartbeats 1170000
namespace RevealPosition
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ListArrays SelectedPosition WordDeletion
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}

def dir (g t : ℝ) : Fin 4 → Plane := ![A,L t,M t,T g]

lemma covered (g t : ℝ) : Finset.univ.image (dir g t) = sites g t := by
  ext x
  simp [sites,dir,Fin.exists_fin_succ,eq_comm]
  tauto

abbrev Ordered (X D Y Q W U : Type) (m : ℕ) :=
  (Fin 4 → Fin (m+1)) × Index X D Y Q W W × (Fin m → Index X D Y Q W U)

def mix (r : U) (x : Ordered X D Y Q W U m) (j : Fin (m+1)) : Index X D Y Q W U :=
  ((restore (x.1 0) x.2.1.1.1 (fun i => (x.2.2 i).1.1) j,
    restore (x.1 1) x.2.1.1.2.1 (fun i => (x.2.2 i).1.2.1) j,
    restore (x.1 2) x.2.1.1.2.2.1 (fun i => (x.2.2 i).1.2.2.1) j,
    restore (x.1 3) x.2.1.1.2.2.2 (fun i => (x.2.2 i).1.2.2.2) j),
    restore (x.1 2) x.2.1.2.1 (fun i => (x.2.2 i).2.1) j,
    restore (x.1 2) x.2.1.2.2.1 (fun i => (x.2.2 i).2.2.1) j,
    restore (x.1 3) r (fun i => (x.2.2 i).2.2.2) j)

def order (r : U) (x : Ordered X D Y Q W U m) : Trial X D Y Q W U m :=
  ((x.1 0,x.1 2,x.1 3,x.2.1.2.2.2),mix r x)

def stage (g t : ℝ) (X D Y Q W U : Type) (m : ℕ) :
    Board Plane (Ordered X D Y Q W U m) :=
  (Board.shared (dir g t) (Fin (m+1))).prod
    ((layout g t X D Y Q W W).prod ((layout g t X D Y Q W U).pow m))

lemma positions (s : Plane) {x y : Ordered X D Y Q W U m}
    (h : (stage g t X D Y Q W U m).rel s x y) (r : U) :
    (record g t X D Y Q W U m).rel s (order r x) (order r y) := by
  have e (i : Fin 4) (hi : s = dir g t i) := h.1 i hi
  refine ⟨⟨e 0,e 2,e 3,h.2.1.2.2.2⟩,fun j => ?_⟩
  refine ⟨⟨fun a => ?_,fun a => ?_,fun a => ?_,fun a => ?_⟩,
    fun a => ?_,fun a => ?_,fun a => ?_⟩
  · simp only [order,mix,e 0 a,h.2.1.1.1 a,show (fun i => (x.2.2 i).1.1) =
      (fun i => (y.2.2 i).1.1) from funext fun i => (h.2.2 i).1.1 a]
  · simp only [order,mix,e 1 a,h.2.1.1.2.1 a,show (fun i => (x.2.2 i).1.2.1) =
      (fun i => (y.2.2 i).1.2.1) from funext fun i => (h.2.2 i).1.2.1 a]
  · simp only [order,mix,e 2 a,h.2.1.1.2.2.1 a,show (fun i => (x.2.2 i).1.2.2.1) =
      (fun i => (y.2.2 i).1.2.2.1) from funext fun i => (h.2.2 i).1.2.2.1 a]
  · simp only [order,mix,e 3 a,h.2.1.1.2.2.2 a,show (fun i => (x.2.2 i).1.2.2.2) =
      (fun i => (y.2.2 i).1.2.2.2) from funext fun i => (h.2.2 i).1.2.2.2 a]
  · simp only [order,mix,e 2 a,h.2.1.2.1 a,show (fun i => (x.2.2 i).2.1) =
      (fun i => (y.2.2 i).2.1) from funext fun i => (h.2.2 i).2.1 a]
  · simp only [order,mix,e 2 a,h.2.1.2.2.1 a,show (fun i => (x.2.2 i).2.2.1) =
      (fun i => (y.2.2 i).2.2.1) from funext fun i => (h.2.2 i).2.2.1 a]
  · simp only [order,mix,e 3 a,show (fun i => (x.2.2 i).2.2.2) =
      (fun i => (y.2.2 i).2.2.2) from funext fun i => (h.2.2 i).2.2.2 a]
omit F in
lemma equal (r : U) (x : Ordered X D Y Q W U m)
    (h : ∀ i j, x.1 i = x.1 j) :
    tested (x.1 0) (order r x) = x.2.1 ∧ drop (x.1 0) (mix r x) = x.2.2 := by
  constructor
  · simp [tested,keep,order,mix,h 1 0,h 2 0,h 3 0]
  funext j
  simp [drop,mix,h 1 0,h 2 0,h 3 0]

variable [CommSemiring K]
omit F in
lemma result (R : Index X D Y Q W U → K) (I : Index X D Y Q W W → K)
    (r : U) (x : Ordered X D Y Q W U m) (h : ∀ i j, x.1 i = x.1 j) :
    ideal R I m (order r x) = I x.2.1 * tpow R m x.2.2 := by
  unfold ideal
  rw [ite_eq_left (show (order r x).1.1 = (order r x).1.2.2.1 ∧
    (order r x).1.2.1 = (order r x).1.1 from ⟨h 0 3,h 2 0⟩)]
  change I (tested (x.1 0) (order r x)) * tpow R m (drop (x.1 0) (mix r x)) = _
  rw [(equal r x h).1,(equal r x h).2]

end
end RevealPosition
