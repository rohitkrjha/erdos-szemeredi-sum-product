import PatternModuli
import PivotChart

/- Turn residue patterns into charts. One representative for each used
class is fixed before the remaining pivots are placed. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
namespace ResidueCharts
noncomputable section
open Classical Finset PatternModuli PivotChart

variable {I H Q : Type} [Fintype I] [Fintype H] [Fintype Q] {M m b : ℕ}

abbrev Address (I : Type) (m : ℕ) := I × Option (Option (Fin m))
abbrev Used (ν : Pattern I M) := {i : I // ν.val i ≠ none}

def owner (ν : Pattern I M) (i : Used ν) : Fin M :=
  (ν.val i.val).get (Option.ne_none_iff_isSome.mp i.property)

lemma owner_eq (ν : Pattern I M) (i : Used ν) : ν.val i.val = some (owner ν i) :=
  (Option.some_get _).symm

abbrev Occupied (ν : Pattern I M) := Set.range (owner ν)

def tag (ν : Pattern I M) : Used ν → Occupied ν := Set.rangeFactorization (owner ν)

abbrev Columns (m : ℕ) (ν : Pattern I M) := Occupied ν ⊕ Fin m

lemma pivots (f : H → Q) (hf : Function.Surjective f)
    (hm : Fintype.card Q + m + 1 ≤ Fintype.card H) :
    ∃ e : Option (Q ⊕ Fin m) ↪ H, ∀ q, f (e (some (.inl q))) = q := by
  let g := Function.surjInv hf
  have hg : Function.Injective g := Function.LeftInverse.injective (Function.surjInv_eq hf)
  let Y := {u : H // u ∉ Set.range g}
  have hy : Fintype.card (Option (Fin m)) ≤ Fintype.card Y := by
    have hk : Fintype.card (Set.range g) ≤ Fintype.card Q :=
      Fintype.card_le_of_surjective _ Set.rangeFactorization_surjective
    rw [Fintype.card_option,Fintype.card_fin,show Fintype.card Y = _ from
      Fintype.card_subtype_compl (fun u => u ∈ Set.range g)]
    apply Nat.le_sub_of_add_le
    refine (Nat.add_le_add_left hk (m+1)).trans ?_
    omega
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le hy
  let e : Option (Q ⊕ Fin m) → H
    | none => (t none).val
    | some (.inl j) => g j
    | some (.inr j) => (t (some j)).val
  have hd (i : Option (Fin m)) (q) : (t i).val ≠ g q :=
    fun h => (t i).property ⟨_,h.symm⟩
  have ht : Function.Injective (fun i => (t i).val) := Subtype.val_injective.comp t.injective
  have he : Function.Injective e := by
    rintro (_|(_|_)) (_|(_|_)) h <;> simp only [e] at h
    all_goals first
      | rfl
      | exact False.elim (hd _ _ h)
      | exact False.elim (hd _ _ h.symm)
      | exact congrArg (fun q => some (Sum.inl q)) (hg h)
      | have he := ht h; simp at he <;> simp [he]
  exact ⟨⟨e,he⟩,fun j => Function.surjInv_eq hf j⟩

lemma enough (ν : Pattern I M)
    (hk : 2*(8*b+16+(M+m+1)) ≤ Fintype.card I) :
    8*b+16+(Fintype.card (Columns m ν)+1) ≤ Fintype.card (Used ν) := by
  have h : Fintype.card (Occupied ν) ≤ M :=
    (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq (Fintype.card_fin _)
  have he : Fintype.card I ≤ 2*Fintype.card (Used ν) := by
    rw [Fintype.card_subtype]
    exact ν.property
  rw [Fintype.card_sum,Fintype.card_fin]
  omega

variable (m) (ν : Pattern I M)

def row : Used ν ↪ Address I m where
  toFun i := (i.val,some none)
  inj' := fun _ _ e => Subtype.ext (congrArg Prod.fst e)

def channel (i : Used ν) : Columns m ν → Option (Address I m)
  | .inl q => if tag ν i = q then some (i.val,none) else none
  | .inr j => some (i.val,some (some j))

lemma outside (i : Used ν) (j : Columns m ν) {x} (hx : channel m ν i j = some x) :
    x ∉ Set.range (row m ν) := by
  rintro ⟨a,rfl⟩
  change channel m ν i j = some (a.val,some none) at hx
  cases j with
  | inl q =>
    by_cases he : tag ν i = q <;> simp [channel,he] at hx
  | inr j => simp [channel] at hx

def diag (e : Option (Columns m ν) ↪ Used ν) (x : Address I m) : ℕ :=
  match x.2 with
  | none => if ∃ q : Occupied ν, x.1 = (e (some (.inl q))).val then 1 else 0
  | some none => 0
  | some (some j) => if x.1 = (e (some (.inr j))).val then 1 else 0

lemma unit (e : Option (Columns m ν) ↪ Used ν) (he : ∀ q, tag ν (e (some (.inl q))) = q)
    (i : Option (Columns m ν)) (j : Columns m ν) :
    (channel m ν (e i) j).elim 0 (diag m ν e) = if i = some j then 1 else 0 := by
  have hv (u v) : (e u).val = (e v).val ↔ u = v :=
    ⟨fun h => e.injective (Subtype.ext h),congrArg (fun i => (e i).val)⟩
  cases j with
  | inl q =>
    rw [channel]
    by_cases h : i = some (Sum.inl q)
    · subst i
      simp [he,diag,hv]
    rw [ite_eq_right h]
    split
    · rename_i hh
      have hn : ¬∃ a : Occupied ν, (e i).val = (e (some (.inl a))).val := by
        rintro ⟨a,ha⟩
        obtain rfl := (hv _ _).mp ha
        rw [he] at hh
        exact h (by rw [hh])
      simp [diag,hn]
    rfl
  | inr j => simp [channel,diag,hv]

variable (hk : 2*(8*b+16+(M+m+1)) ≤ Fintype.card I)
include hk in
lemma pick :
    ∃ e : Option (Columns m ν) ↪ Used ν, ∀ q, tag ν (e (some (.inl q))) = q := by
  apply pivots (tag ν) Set.rangeFactorization_surjective
  have h := enough ν hk
  rw [Fintype.card_sum,Fintype.card_fin] at h
  omega

def chart : Chart (Address I m) (Used ν) (Columns m ν) where
  row := row m ν
  pivot := (pick m ν hk).choose
  col := channel m ν
  outside := fun i j k hx => outside m ν i j hx
  diag := diag m ν (pick m ν hk).choose
  unit := by
    intro j k
    rw [unit m ν _ (pick m ν hk).choose_spec]
    split_ifs <;> rfl

def slope (w : Fin m → ℤ) (t : Fin M → ℤ) : Columns m ν → ℤ :=
  Sum.elim (fun q => t q.val) (fun k => -w k)

lemma identity (v : Address I m → ℤ) (w : Fin m → ℤ) (t : Fin M → ℤ) (i : Used ν) :
    linear (chart m ν hk) v (slope m ν w t) i =
      v (i.val,none) * t (owner ν i) -
        ∑ k, v (i.val,some (some k)) * w k := by
  rw [linear,Fintype.sum_sum_type,sub_eq_add_neg]
  congr 1
  · rw [Finset.sum_eq_single_of_mem (tag ν i) (Finset.mem_univ _)]
    · simp [entry,chart,channel,slope,tag,Set.rangeFactorization]
    intro j _ hj
    simp [entry,chart,channel,hj.symm]
  · simp [entry,chart,channel,slope,sum_neg_distrib]

variable {m ν}

def Matches (v : Address I m → ℤ) (g : Pattern I M → ℕ)
    (w : Pattern I M → Fin m → ℤ) (t : Pattern I M → Fin M → ℤ) :=
  Scheme I (Fin m) M (fun i => v (i,some none)) (fun i => v (i,none))
    (fun i k => v (i,some (some k))) g w t

variable {v : Address I m → ℤ} {g : Pattern I M → ℕ}
variable {w : Pattern I M → Fin m → ℤ} {t : Pattern I M → Fin M → ℤ}

lemma Matches.slope_small (h : Matches v g w t) (ν : Pattern I M) (j : Columns m ν) :
    |slope m ν (w ν) (t ν) j| ≤ g ν := by
  cases j with
  | inl j =>
    have hv := h.right ν j.val
    change |t ν j.val| ≤ _
    rw [abs_of_nonneg hv.1]
    exact hv.2.le
  | inr j =>
    have hv := h.left ν j
    change |(-w ν j)| ≤ _
    rw [abs_neg,abs_of_nonneg hv.1]
    exact hv.2.le

lemma Matches.solve (h : Matches v g w t) (ν : Pattern I M) :
    ∃ y, fill (chart m ν hk) v (slope m ν (w ν) (t ν)) (g ν) y = v ∧
      ∀ i : Used ν, (g ν:ℤ) * y i =
        v (i.val,some none) + ∑ k, v (i.val,some (some k)) * w ν k -
          v (i.val,none) * t ν (owner ν i) := by
  choose y hy using fun i : Used ν => h.congruence ν i.val _ (owner_eq ν i)
  refine ⟨y,?_,fun i => (hy i).symm⟩
  funext k
  by_cases he : k ∈ Set.range (chart m ν hk).row
  · obtain ⟨i,rfl⟩ := he
    rw [fill,inside,identity,← hy]
    change _ = v (i.val,some none)
    ring
  exact untouched _ _ _ he

lemma residual_bound {P : ℝ} (hP : 0 ≤ P) (hv : ∀ i, |(v i:ℝ)| ≤ P)
    (h : Matches v g w t) {ν : Pattern I M} (i : Used ν) {y : ℤ}
    (hy : (g ν:ℤ)*y = v (i.val,some none) + ∑ k, v (i.val,some (some k))*w ν k -
      v (i.val,none) * t ν (owner ν i)) :
    |(y:ℝ)| ≤ (m+2)*P := by
  have hp : 0 < (g ν:ℝ) := Nat.cast_pos.mpr (h.pos ν)
  have ht (z : ℤ) (hz : 0 ≤ z ∧ z < g ν) (a : Address I m) :
      |(v a:ℝ) * z| ≤ P * g ν := by
    have h0 : (0:ℝ) ≤ z := by exact_mod_cast hz.1
    rw [abs_mul,abs_of_nonneg h0]
    exact mul_le_mul (hv a) (by exact_mod_cast hz.2.le) h0 hP
  have hs : |∑ k, (v (i.val,some (some k)):ℝ) * w ν k| ≤ m*(P*g ν) := by
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    simpa using (Finset.sum_le_sum (s := univ)
      fun k _ => ht _ (h.left ν k) (i.val,some (some k)))
  have he : (g ν:ℝ)*y = (v (i.val,some none):ℝ) +
      ∑ k, (v (i.val,some (some k)):ℝ) * w ν k -
      (v (i.val,none):ℝ) * t ν (owner ν i) := by exact_mod_cast hy
  have hb : |(v (i.val,some none):ℝ)| ≤ P*g ν :=
    (hv _).trans (le_mul_of_one_le_right hP (by exact_mod_cast h.pos ν))
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,he,abs_of_pos hp]
  refine (abs_sub ..).trans ?_
  exact (add_le_add ((abs_add_le ..).trans (add_le_add hb hs))
    (ht _ (h.right ν (owner ν i)) _)).trans (le_of_eq (by ring))

end
end ResidueCharts
