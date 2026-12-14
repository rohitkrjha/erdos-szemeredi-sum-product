import CrossingProof.DartChecks

/- Chapter 8. §8.3. Restriction to a single edge identifies the vertex correction. Subtracting half that correction gives a potential constant on each face. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

variable {D J : Type} [Fintype D] {src : D → J} {rev rot : D → D}

lemma offset (r : Function.Involutive rev) (z : D → ℚ)
    (ann : ∀ y, flux src y = 0 → (∀ d, y (rev d) = -y d) → dot z y = 0) :
    ∃ w : J → ℚ, ∀ d, z d - z (rev d) = w (src d) - w (src (rev d)) := by
  let A := (flux src).prod (symPart rev)
  have vanishes (y) (h : A y = 0) : dot z y = 0 :=
    ann _ (congrArg Prod.fst h) ((sym_zero r y).mp (congrArg Prod.snd h))
  obtain ⟨g,hg⟩ := through A (dot z) vanishes
  refine ⟨fun i => g (delta i,0),?_⟩
  intro d
  let y := delta d - delta (rev d)
  have no : symPart rev y = 0 := by
    apply (sym_zero r _).mpr
    intro e
    have h : d = rev e ↔ rev d = e := by
      constructor <;> intro k
      · rw [k,r e]
      rw [← k,r d]
    simp only [y,Pi.sub_apply,delta,h,r.injective.eq_iff]
    abel
  have aa : A y = (delta (src d),0) - (delta (src (rev d)),0) := by
    refine Prod.ext ?_ ?_
    · change flux src (delta d - delta (rev d)) = delta (src d) - delta (src (rev d))
      rw [map_sub,flux_delta,flux_delta]
    change symPart rev y = 0 - 0
    rw [no,sub_zero]
  have t := hg y
  rw [aa,map_sub] at t
  simpa only [y,map_sub,dot_delta] using t

def changeAlong (rev rot : D → D) :
    (Cycles (rot ∘ rev) → ℚ) →ₗ[ℚ] (D → ℚ) where
  toFun a d := a (tag (rot ∘ rev) (rot d)) - a (tag (rot ∘ rev) d)
  map_add' x y := by funext; simp only [Pi.add_apply]; abel
  map_smul' c x := by funext; simp [mul_sub]

lemma face_values (r : Function.Involutive rev) (atV : ∀ d, src (rot d) = src d)
    (x c : D → ℚ) (op : ∀ d, x (rev d) = -x d) (grad : ∀ d, c (rot d)-c d = x d)
    (ann : ∀ y, flux src y = 0 → (∀ d, y (rev d) = -y d) →
      dot (fun d => 2*c d+x d) y = 0) : x ∈ LinearMap.range (changeAlong rev rot) := by
  obtain ⟨w,hw⟩ := offset r _ ann
  let t d := c d - w (src d)/2
  have stay (d) : t ((rot ∘ rev) d) = t d := by
    dsimp only [t,Function.comp_apply]
    rw [atV]
    have u := hw d
    linear_combination grad (rev d) - u / 2 + op d / 2
  obtain ⟨a,ha⟩ := realize t stay
  refine ⟨a,?_⟩
  funext d
  change a (tag _ (rot d)) - a (tag _ d) = x d
  rw [ha,ha]
  dsimp only [t]
  rw [atV,sub_sub_sub_cancel_right,grad]

end SumProductProof.Map.Euler

end

