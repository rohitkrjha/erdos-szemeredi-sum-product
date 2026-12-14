import CrossingProof.Alphabet

/- Chapter 8. §8.2. The table of one vertex. Undesignated ports give zero flow and carry the neutral message. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Node

variable {I : Type} [Finite I] (f : I → List Signal) (g : I → ℤ) {k : ℕ}

lemma unused {u : Dart Unit → Map.Plane}
    (h : (box f g).graph.Flow (legs k) u) {p : Port} (hp : k ≤ p.val) : u (port p) = 0 := by
  have a : u (port p) = -u (port p) := h.neg (port p) (by simpa using hp)
  have b := add_eq_zero_iff_eq_neg.mpr a
  exact Prod.ext (add_self_eq_zero.mp (congrArg Prod.fst b)) (add_self_eq_zero.mp (congrArg Prod.snd b))

lemma good (hk : k ≤ 4) : (box f g).Good (legs k) := by
  have inj : Function.Injective port := fun _ _ h => congrArg Prod.snd h
  refine ⟨(List.nodup_ofFn.mpr inj).sublist (List.take_sublist ..),fun _ _ => rfl,?_,
    .node k,fun x y => by rw [Subsingleton.elim x y]⟩
  intro u h
  rw [Map.totalArea,finsum_unique]
  suffices a : ∀ n : ℕ, k ≤ n → n ≤ 4 → Map.area ((legs n).map u) = Map.area ((legs k).map u)
      from a _ hk le_rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ n hn ih =>
    intro b
    let p : Port := ⟨n,b⟩
    have e : legs (n+1) = legs n ++ [port p] := by
      unfold legs
      rw [List.take_add_one,List.getElem?_eq_getElem (by simpa using b),List.getElem_ofFn]
      rfl
    rw [e,List.map_append,List.map_singleton,unused f g h (p:=p) hn,Map.area_append,
      ih (by omega)]
    simp [Map.area,Map.wedge]

lemma eval (hk : k ≤ 4) (hl : ∀ i, (f i).length = k) (hf : Function.Injective f) (i : I) :
    (box f g).eval (legs k) (f i) = g i := by
  let A := box f g
  have view (s : A.States) : (legs k).map (A.msg s) = f (s ()) := by
    apply List.ext_getElem
    · rw [List.length_map,hl (s ()),legs,List.length_take,List.length_ofFn,min_eq_left hk]
    intro n hn h
    simp only [List.getElem_map,legs,List.getElem_take,List.getElem_ofFn]
    change (f (s ()))[n]?.getD _ = _
    rw [List.getElem?_eq_getElem h]
    rfl
  let s : A.States := fun _ => i
  have ok : A.Legal (legs k) s (f i) := by
    refine ⟨?_,view s⟩
    rintro ⟨⟨⟩,p⟩ hp
    have a : (f i).length ≤ p.val := (hl i).trans_le (le_of_not_gt (fun e => hp ((mem_legs p).mpr e)))
    change (f i)[p.val]?.getD (0,0) = ((f i)[p.val]?.getD (0,0)).swap
    rw [List.getElem?_eq_none a]
    rfl
  change A.eval (legs k) (f i) = _
  have unique (t : A.States) (ht : A.Legal (legs k) t (f i)) : t = s := by
    funext v
    cases v
    exact hf ((view t).symm.trans ht.boundary)
  rw [Network.eval,finsum_eq_single _ s]
  · rw [ite_eq_left ok,Network.weight,finprod_unique]
    rfl
  intro t ht
  exact ite_eq_right (fun v => ht (unique t v))

end SumProductProof.Patch.Node

end

