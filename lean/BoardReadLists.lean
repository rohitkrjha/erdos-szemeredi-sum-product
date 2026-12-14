import BoardReadColumns
import RouteUniformLists

/- Fill in the remaining entries of each symbol fibre with one
auxiliary wire on the corresponding outer segment. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace ReadLists
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays Placement FourSites UniformLists Finset

variable {X Y D V B : Type} [Finite X] [Finite Y] [Fintype D] [Finite V] [Finite B]
    {x : D → X} {y : D → Y} {g : ℝ}

lemma recover (g : ℝ) (e : D ≃ X × B) (f : D ≃ Y × V)
    (hx : ∀ i, (e i).1 = x i) (hy : ∀ i, (f i).1 = y i) (R : Matrix D D ℚ) :
    ((board g 0 X D Y).prod ((Board.wire A (L 0) B).prod (Board.wire (M 0) (T g) V))).Res
      (tmul (tile x y R) (tmul (wire B ℚ) (wire V ℚ)))
      (Board.wire A (T g) D) (fun z => R z.2 z.1) := by
  let r (z : (D × D) × D × D) :=
    ((x z.1.1,z.2.1,z.2.2,y z.1.2),
      ((e z.1.1).2,(e z.2.1).2),((f z.2.2).2,(f z.1.2).2))
  refine contract (N:=Board.wire (L 0) (M 0) D) (f:=r)
    ?_ (Board.pure_const _ 1) ?_
  · intro s p q h
    refine ⟨⟨fun a => congrArg x (h.1.1 a),h.2.1,h.2.2,fun a => congrArg y (h.1.2 a)⟩,?_,?_⟩
    · exact ⟨fun a => congrArg (fun i => (e i).2) (h.1.1 a),
        fun a => congrArg (fun i => (e i).2) (h.2.1 a)⟩
    · exact ⟨fun a => congrArg (fun i => (f i).2) (h.2.2 a),
        fun a => congrArg (fun i => (f i).2) (h.1.2 a)⟩
  · rintro ⟨i,j⟩
    rw [sum_eq_single_of_mem (i,j) (mem_univ _)]
    · simp [tile,wire,r]
    rintro ⟨u,v⟩ _ hne
    simp only [tmul_apply,tile,wire,r,mul_one]
    split
    · rename_i h
      split
      · rename_i hb
        split
        · rename_i hv
          exact (hne (Prod.ext
            (e.injective (Prod.ext (by simp only [hx,h.1]) hb.symm))
            (f.injective (Prod.ext (by simp only [hy,h.2]) hv)))).elim
        all_goals simp
      all_goals simp
    simp

variable [Nonempty X] [Nonempty Y] [Nonempty D]

omit [Fintype D] [Nonempty D] F in
lemma known (e : D ≃ X × B) [Nonempty B] :
    log (Nat.card D) = log (Nat.card X) + log (Nat.card B) := by
  rw [Nat.card_congr e,Nat.card_prod,Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

lemma flat (hg : 1 ≤ g) (hx : Uniform x) (hy : Uniform y)
    [DecidableEq D] {R C : Matrix D D ℚ} (hr : C*R = 1) :
    ↑(baseCost g 0 X D Y) ≤ charges.qval (board g 0 X D Y) (tile x y R) := by
  obtain ⟨B,hB,nb,e,he⟩ := hx
  obtain ⟨V,hV,nv,f,hf⟩ := hy
  have h := charges.qcontract ((recover g e f he hf R).trans
    (ReadColumns.read A (T g) hr))
  have ha : dist A (L 0) = 1 := AL₀
  have hb : dist (M 0) (T g) = g := MT₀ hg
  rw [charges.qpair,charges.qpair,charges.qwire,charges.qwire,charges.qwire,
      ready.geom.segment,ready.geom.segment,ready.geom.segment,
      ha,hb,AT hg,← WithBot.coe_add] at h
  apply WithBot.le_of_add_le_add_right (z:=↑(1*log (Nat.card B)+g*log (Nat.card V))) (WithBot.coe_ne_bot)
  rw [← WithBot.coe_add]
  refine le_trans (WithBot.coe_le_coe.mpr ?_) h
  rw [baseCost,ha,hb]
  linarith only [known e,congrArg (fun x : ℝ => g*x) (known f)]

end
end ReadLists
