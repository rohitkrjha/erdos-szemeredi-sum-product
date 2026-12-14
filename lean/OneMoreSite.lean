import LimitFormulas

/- One exact midpoint can be adjoined even when the original set of sites is infinite. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

lemma mid_approx (p : Tariff S) (a b : S) (D : Finset S) :
    ∃ (q : Tariff (Option S)) (f : S → S), q.pull some = p.pull f ∧
      (∀ s ∈ D, f s = s) ∧ q.Mid (some a) (some b) none := by
  let G := insert a D
  let u : ↥G → S := Subtype.val
  let : Nonempty ↥G := ⟨⟨a,by simp [G]⟩⟩
  let v := Function.invFun u
  obtain ⟨q,hq,h⟩ := (p.pull u).midpoint (v a) (v b)
  refine ⟨q.pull (Option.map v),u ∘ v,?_,fun s hs => ?_,Mid.pull h⟩
  · rw [pull_twice,show Option.map v ∘ some = some ∘ v from rfl,← pull_twice,hq,pull_twice]
  exact Function.invFun_eq (show ∃ i, u i = s from ⟨⟨s,Finset.mem_insert_of_mem hs⟩,rfl⟩)

theorem extend_mid (p : Tariff S) (a b : S) :
    ∃ q : Tariff (Option S), q.pull some = p ∧ q.Mid (some a) (some b) none := by
  choose q f e w t using p.mid_approx a b
  have gh (x y : S) :
      ∀ᶠ D : Finset S in atTop, (q D).gap (some x) (some y) = p.gap x y := by
    filter_upwards [eventually_ge_atTop ({x,y} : Finset S)] with D hd
    rw [← pull_gap,e,pull_gap,w _ x (hd (by simp)),w _ y (hd (by simp))]
  have h : Limited q atTop := by
    apply Limited.basepoint (some a)
    rintro (_|y)
    · refine ⟨p.gap a b/2,?_⟩
      filter_upwards [gh a b] with D hd
      rw [(t D).1,hd]
    exact ⟨p.gap a y,(gh a y).mono fun _ h => h.le⟩
  obtain ⟨F,hn,hf,r,hr⟩ := h.select
  refine ⟨r,hr.packs (fun W => ?_),hr.mid (Eventually.of_forall t)⟩
  filter_upwards [(eventually_ge_atTop W.B.finite_supp.toFinset).filter_mono hf] with D hd
  rw [e]
  exact (pull_same (p:=p) (g:=id) (W:=W)
    (fun i hi => w D _ (hd (W.B.finite_supp.mem_toFinset.mpr hi)))).trans (by rw [pull_id])

end
end Ledger.Tariff
