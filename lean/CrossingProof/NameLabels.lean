import CrossingProof.Numbering
import CrossingProof.TreeLabels
import CrossingProof.ListDistances

/- Chapter 8. §8.3. Name the vertices and certify connectedness with at most ten logarithmic fields. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := row_card _ _ _ _ (by omega) (by omega) (by nlinarith) (by nlinarith)
  test := NameCheck
  name x := x.2.2
  valid {V} _ G root hm hr hg := by
    let _ := Fintype.ofFinite V
    obtain ⟨p,hp⟩ := exists_valid hm hg hr
    obtain ⟨s,t,force⟩ := totals hp (fun _ => 1)
    obtain ⟨n,a⟩ := prefix_exists hp s
    have bound v : s v < M+1 := by
      have q : s v ≤ Nat.card V := by simpa [Nat.card_eq_fintype_card] using t.bound hp hr v
      exact Nat.lt_succ_of_le (q.trans hm)
    let label (v : V) : Row M M M :=
      (p v,⟨s v,bound v⟩,⟨n v,((a.numbering hp t hr).2 v).trans_le hm⟩)
    refine ⟨label,fun v => ⟨⟨hp v,t v⟩,a v⟩,?_⟩
    intro c hc
    obtain ⟨u,k⟩ := checked (w:=fun _ => 1) c (fun v => (hc v).1)
    have e := u.unique hp
    rw [e] at k
    have eq := force _ k
    have z := checkedPrefix c hc
    rw [e,eq] at z
    exact funext fun v => Prod.ext (congrFun e v)
      (Prod.ext (Fin.ext (congrFun eq v)) (Fin.ext (congrFun (z.unique hp a) v)))
  sound {V} _ G root hr c hc := by
    let _ := Fintype.ofFinite V
    obtain ⟨u,k⟩ := checked (w:=fun _ => 1) c (fun v => (hc v).1)
    have a := checkedPrefix c hc
    have i : Function.Injective (fun v => (c v).2.2) :=
      fun _ _ e => (a.numbering u k hr).1 (congrArg Fin.val e)
    exact ⟨u.preconn hr,i,by simpa using Nat.card_le_card_of_injective _ i⟩
  rooted _ _ c hc v := by
    have val := (checked (w:=fun _ => 1) c (fun v => (hc v).1)).1
    obtain ⟨x,e,_⟩ := (val.path v).reached
    exact ⟨x,e⟩

end SumProductProof.Separator.Parent

end

