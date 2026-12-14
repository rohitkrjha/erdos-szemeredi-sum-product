import CrossingProof.Graft

/- Chapter 8. §8.2. Passing from a list of boundary ports to numbered ports does not change the table. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Network

variable {V W : Type} (A : Network V)

def rename (e : V ≃ W) : Network W := ⟨A.graph.rename e,A.rule ∘ e.symm⟩

lemma good_rename [Finite V] [Finite W] (e : V ≃ W) {l} (h : A.Good l) :
    (A.rename e).Good (l.map (onDart e)) := by
  refine ⟨h.nodup.map (e.prodCongr (Equiv.refl _)).injective,?_,h.disk.rename e,
    h.tree.rename e,h.preconn.rename e⟩
  intro d hd
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
  exact (A.graph.rename_flip_apply e a).trans (congrArg (onDart e) (h.stub a ha))

def stateEquiv (e : V ≃ W) : A.States ≃ (A.rename e).States :=
  Equiv.piCongrLeft' _ e

lemma legal_rename (e : V ≃ W) (l x s) :
    (A.rename e).Legal (l.map (onDart e)) (A.stateEquiv e s) x ↔ A.Legal l s x := by
  let f : Dart V ≃ Dart W := e.prodCongr (Equiv.refl _)
  let m := (A.rename e).msg (A.stateEquiv e s)
  have g (d) : m (f d) = A.msg s d := by
    change A.msg s (f.symm (f d)) = _
    rw [f.symm_apply_apply]
  have h (d) : (A.rename e).graph.flip (f d) = f (A.graph.flip d) := A.graph.rename_flip_apply e d
  have k : (l.map f).map m = l.map (A.msg s) := by rw [List.map_map,show m ∘ f = _ from funext g]
  constructor
  · intro u
    refine ⟨fun d hd => ?_,k.symm.trans u.boundary⟩
    rw [← g,← g d,← h]
    exact u.flip _ (show f d ∉ l.map f by simpa using hd)
  intro u
  refine ⟨fun d hd => ?_,k.trans u.boundary⟩
  obtain ⟨a,rfl⟩ := f.surjective d
  change m ((A.rename e).graph.flip (f a)) = (m (f a)).swap
  rw [h,g,g]
  exact u.flip _ (fun a => hd (List.mem_map_of_mem a))

lemma eval_rename [Finite V] [Finite W] (e : V ≃ W) (l x) :
    (A.rename e).eval (l.map (onDart e)) x = A.eval l x := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite A.States
  let _ := Fintype.ofFinite (A.rename e).States
  simp only [eval,finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_equiv (A.stateEquiv e)
  intro s
  apply if_congr (A.legal_rename e l x s).symm _ rfl
  rw [weight,weight,finprod_eq_prod_of_fintype,finprod_eq_prod_of_fintype]
  exact (e.symm.prod_comp (fun v => (A.rule v).wt (s v))).symm

lemma numbered {s : ℕ} (f : Fin s → Dart V) (x) :
    A.eval (List.ofFn f) (List.ofFn x) = A.graph.partition A.rule f x := by
  apply finsum_congr
  intro u
  apply if_congr _ rfl rfl
  have b : (List.ofFn f).map (A.msg u) = List.ofFn x ↔ ∀ i, A.msg u (f i) = x i := by
    rw [List.map_ofFn,List.ofFn_inj,funext_iff]
    rfl
  constructor
  · intro h
    exact ⟨fun d k => h.flip d (by simpa using k),b.mp h.boundary⟩
  intro h
  exact ⟨fun d k => h.flip d (by simpa using k),b.mpr h.leg⟩

lemma to_piece [Finite V] {s w : ℕ} {l} (a : A.Good l) (h : l.length = s)
    (hw : ∀ v, (A.rule v).Small w) (hn : Nat.card V ≤ 3*s) (e : ℤ) :
    ∃ t : Piece s, t.e = e ∧ (∀ v, (t.rule v).Small w) ∧
      ∀ x, t.eval x = A.eval l (List.ofFn x) := by
  let g := Finite.equivFin V
  have k := A.good_rename g a
  let r := l.map (onDart g)
  have d : r.length = s := (List.length_map ..).trans h
  cases d
  change (A.rename g).Good r at k
  rw [← List.ofFn_get r] at k
  refine ⟨⟨_,hn,_,(A.rename g).rule,_,List.nodup_ofFn.mp k.nodup,
    fun i => k.stub _ (List.mem_ofFn.mpr ⟨i,rfl⟩),k.preconn,k.disk,k.tree,e⟩,rfl,
    fun v => hw _,fun x => ?_⟩
  exact ((A.rename g).numbered _ _).symm.trans (by rw [List.ofFn_get];exact A.eval_rename _ _ _)

end SumProductProof.Patch.Network

end

