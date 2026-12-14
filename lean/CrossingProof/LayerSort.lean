import CrossingProof.Subcube
import CrossingProof.SwitchList

/- Chapter 8. §8.5. Restrict a global layer to any participating subblock. At the highest active axis, opposite records are compared. Below that axis the two halves run exactly the same remaining layers in parallel. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

variable [LinearOrder α] {d : Mode b} {u : Bool}

lemma first_step (e : Frame (n+1) b) (x : Block b α) (h : ∀ i, rising d (e.map i) = u) :
    advance x ⟨e.axis,d⟩ ∘ e.first.map = pair u (x ∘ e.map) := by
  funext i
  have r : rising d (e.first.map i) = u := h (left i)
  change choose (rising d (e.first.map i) ^^ (e.first.map i).val.testBit n)
    (x (e.first.map i)) (x (flip e.axis (e.first.map i))) = _
  rw [r,e.first_top,Bool.xor_false,e.across]
  rfl

lemma second_step (e : Frame (n+1) b) (x : Block b α) (h : ∀ i, rising d (e.map i) = u) :
    advance x ⟨e.axis,d⟩ ∘ e.second.map = pair (!u) (x ∘ e.map) := by
  funext i
  have r : rising d (e.second.map i) = u := h (right i)
  change choose (rising d (e.second.map i) ^^ (e.second.map i).val.testBit n)
    (x (e.second.map i)) (x (flip e.axis (e.second.map i))) = _
  rw [r,e.second_top,Bool.xor_true,e.back,choose_comm]
  rfl

lemma do_sweep (e : Frame n b) (x : Block b α) (h : ∀ i, rising d (e.map i) = u) :
    (sweep b d n e.size).foldl advance x ∘ e.map = merge n u (x ∘ e.map) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [sweep,List.foldl_cons,merge]
    apply halves
    · rw [join_first]
      exact (ih e.first _ (fun i => h (left i))).trans
        (congrArg (merge n u) (first_step e x h))
    · rw [join_second]
      exact (ih e.second _ (fun i => h (right i))).trans
        (congrArg (merge n u) (second_step e x h))

lemma do_sort (e : Frame n b) (x : Block b α) (h : ∀ i, rising d (e.map i) = u) :
    (phases b n e.size d).foldl advance x ∘ e.map = sort n u (x ∘ e.map) := by
  induction n generalizing d u with
  | zero => rfl
  | succ n ih =>
    rw [phases,List.foldl_append,do_sweep e _ h,sort]
    apply congrArg (merge (n+1) u)
    apply halves
    · rw [join_first]
      exact ih (d:=.inr e.axis) (u:=true) e.first (fun i => by
        change (!(e.first.map i).val.testBit n) = true
        rw [e.first_top]; rfl)
    · rw [join_second]
      exact ih (d:=.inr e.axis) (u:=false) e.second (fun i => by
        change (!(e.second.map i).val.testBit n) = false
        rw [e.second_top]; rfl)

lemma layers_sort (x : Block b α) : (layers b).foldl advance x = sort b true x :=
  do_sort (d:=.inl true) (u:=true) (Frame.whole b) x (fun _ => rfl)

end SumProductProof.Bitonic

end

