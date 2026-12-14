import CrossingProof.Panel

/- Chapter 8. §8.6. The rectangular array has a free half-edge at each missing neighbor. The four directions are in cyclic order. A path to the upper left proves connectedness. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

variable {n m b : ℕ}
abbrev Point (n m : ℕ) := Fin (n+1) × Fin (m+1)

def across : Dart (Point n m) → Dart (Point n m)
  | ((i,j),p) => match p with
    | 0 => Fin.cases ((0,j),0) (fun a => ((a.castSucc,j),2)) i
    | 2 => Fin.lastCases ((Fin.last n,j),2) (fun a => ((a.succ,j),0)) i
    | 1 => Fin.lastCases ((i,Fin.last m),1) (fun a => ((i,a.succ),3)) j
    | 3 => Fin.cases ((i,0),3) (fun a => ((i,a.castSucc),1)) j

@[simp] lemma north0 (j : Fin (m+1)) :
    across (n:=n) ((0,j),0) = ((0,j),0) := by simp [across]
@[simp] lemma north (i : Fin n) (j : Fin (m+1)) :
    across ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [across]
@[simp] lemma south0 (j : Fin (m+1)) :
    across ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [across]
@[simp] lemma south (i : Fin n) (j : Fin (m+1)) :
    across ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [across]
@[simp] lemma west0 (i : Fin (n+1)) :
    across (m:=m) ((i,0),3) = ((i,0),3) := by simp [across]
@[simp] lemma west (i : Fin (n+1)) (j : Fin m) :
    across ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [across]
@[simp] lemma east0 (i : Fin (n+1)) :
    across ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [across]
@[simp] lemma east (i : Fin (n+1)) (j : Fin m) :
    across ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [across]

def network (n m : ℕ) : Map (Point n m) where
  flip := across
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp

@[simp] lemma network_flip : (network n m).flip = across := rfl

lemma from_corner (i : Fin (n+1)) (j : Fin (m+1)) :
    (network n m).Reach (0,0) (i,j) := by
  induction j using Fin.induction with
  | zero =>
    induction i using Fin.induction with
    | zero => rfl
    | succ a prev => exact prev.trans (Map.Adj.reach ⟨2,by simp⟩)
  | succ a prev => exact prev.trans (Map.Adj.reach ⟨1,by simp⟩)

lemma network_conn : (network n m).Preconn := fun v w =>
  (from_corner v.1 v.2).symm.trans (from_corner w.1 w.2)

end SumProductProof.First

end

