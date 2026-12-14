import HubRoutes

/- Separate the part common to all probes from their individual
translations. The masks and matrices make no reference to a
particular field. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
namespace CommonRoutes
noncomputable section
open Classical Finset SubsetShift SubsetBox SectionRoutes UniformLists RouteMoves
  DyadicPlan HubRoutes IntegralArrays

variable {ι I J D : Type} [DecidableEq ι] [Fintype ι] [Fintype I] {P : Budget}
  {q r h c C : ℕ} {m : I → ℕ} {y : I → J → ℤ}

def multiple (r h : ℕ) (m : I → ℕ) :=
  2^(r+h) * ∏ i, 2^(unitSize r h + m i)

def rows (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) (m : I → ℕ) (q : ℕ) :=
  count ι c r h q * ∏ i, count ι c (unitSize r h) (m i) q

def leading (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) (m : I → ℕ) :=
  multiplier ι c r h * ∏ i, multiplier ι c (unitSize r h) (m i)

def power (ι : Type) [Fintype ι] (h : ℕ) (m : I → ℕ) :=
  h*turns ι + ∑ i, m i*turns ι

lemma row_count (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) (m : I → ℕ) (q : ℕ) :
    rows ι c r h m q = leading ι c r h m * q^power ι h m := by
  unfold rows count leading power
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,pow_add]
  ring

lemma multiple_pos (r h : ℕ) (m : I → ℕ) : 0 < multiple r h m :=
  Nat.mul_pos (pow_pos (by decide) _) (prod_pos fun _ _ => pow_pos (by decide) _)

lemma initial_multiple (hq : multiple r h m ∣ q) : 2^(r+h) ∣ q :=
  (Nat.dvd_mul_right ..).trans hq

lemma later_multiple (hq : multiple r h m ∣ q) (i : I) : 2^(unitSize r h+m i) ∣ q :=
  (dvd_prod_of_mem (fun j => 2^(unitSize r h+m j)) (mem_univ i)).trans
    ((Nat.dvd_mul_left ..).trans hq)

lemma rows_pos (hs : Start ι P r) (hq : multiple r h m ∣ P.q) :
    0 < rows ι P.c r h m P.q :=
  Nat.mul_pos (outward hs (initial_multiple hq)).pos
    (prod_pos fun i _ => (outward (at_hub hs h) (later_multiple hq i)).pos)

lemma first_rows (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) (m : I → ℕ) (q : ℕ) :
    count ι c r h q ∣ rows ι c r h m q := Nat.dvd_mul_right ..

lemma later_rows (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) (m : I → ℕ) (q : ℕ)
    (i : I) : count ι c (unitSize r h) (m i) q ∣ rows ι c r h m q :=
  (dvd_prod_of_mem (fun j => count ι c (unitSize r h) (m j) q) (mem_univ i)).trans
    (Nat.dvd_mul_left ..)

def commonLoss (ι : Type) [DecidableEq ι] [Fintype ι] (P : Budget) (r : ℕ) :=
  lowFee ι P.C * (P.q/2^r)
def laterLoss (ι : Type) [DecidableEq ι] [Fintype ι] (P : Budget) (k : ℕ) :=
  roundFee ι P.C * (P.q/2^k)

def Available (r h : ℕ) (m : I → ℕ) (y : I → J → ℤ) :=
  ∀ i j, (y i j).natAbs ≤ 2^unitSize (unitSize r h) (m i)

structure System (ι D : Type) [DecidableEq ι] [Fintype ι] [Fintype D] [DecidableEq D]
    (P : Budget) (r h : ℕ) (m : I → ℕ) (y : I → J → ℤ) where
  start : D → Alphabet ι r
  hub : D → Alphabet ι (unitSize r h)
  input : Uniform start
  output : Uniform hub
  left : Matrix D D ℤ
  right : I → J → Matrix D D ℤ
  first : Good (height ι P.c r h * P.q) left
  rest : ∀ i j, Good (2 * height ι P.c (unitSize r h) (m i) * P.q) (right i j)
  common : Serves P (indexed ι r ∘ start) (indexed ι (unitSize r h) ∘ hub)
    (commonLoss ι P r) left
  later : ∀ i j, Serves P (indexed ι (unitSize r h) ∘ hub)
    (shifted ι (unitSize r h) (y i j) ∘ hub) (laterLoss ι P (unitSize r h)) (right i j)

theorem construct (hs : Start ι P r) (hq : multiple r h m ∣ P.q)
    (hy : Available r h m y) [Fintype D] [DecidableEq D] [Nonempty D]
    (hd : rows ι P.c r h m P.q ∣ Fintype.card D) :
    Nonempty (System ι D P r h m y) := by
  have ho := outward hs (initial_multiple hq)
  have hd₀ := (first_rows _ _ _ _ _ _).trans hd
  obtain ⟨f,hf⟩ := form (ho.src.trans hd₀)
  obtain ⟨g,hg⟩ := form (ho.dst.trans hd₀)
  obtain ⟨A,hA,he⟩ := (ho.use hd₀ f g hf hg).1
  have hh (i : I) (j : J) :=
    round_trip (at_hub hs h) (later_multiple hq i) (admitted (at_hub hs h) (hy i j))
      ((later_rows _ _ _ _ _ _ i).trans hd) hg
  unfold Route at hh
  choose R hR hr using hh
  exact ⟨⟨f,g,hf,hg,A,R,hA,hR,he,hr⟩⟩

theorem finite_system (hs : Start ι P r) (hq : multiple r h m ∣ P.q)
    (hy : Available r h m y) :
    ∃ d > 0, d = leading ι P.c r h m * P.q^power ι h m ∧
      Nonempty (System ι (Fin d) P r h m y) := by
  have hh := rows_pos hs hq
  have hn : Nonempty (Fin (rows ι P.c r h m P.q)) := ⟨⟨0,hh⟩⟩
  exact ⟨_,hh,row_count ..,construct hs hq hy (by rw [Fintype.card_fin])⟩

end
end CommonRoutes
