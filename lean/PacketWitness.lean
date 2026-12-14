import PacketParameters

/- The residue comparison uses two ranks of each discrepancy.
The first is a rank after concatenation over all labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PacketWitness
noncomputable section
open Classical Finset ChartIndex WittChart ChartSections SectionRoutes
  DecodingMatrices ProbeConversion SignSwitch PacketParameters
  CommonRoutes MatrixRoutes DyadicPlan
open HubRoutes (lowFee roundFee Alphabet)

variable {ι I J α b D U W L X Y : Type} [Fintype ι] [DecidableEq ι]
  [Fintype J] [Fintype α] [Fintype U] [DecidableEq W] [Fintype D] [DecidableEq D]
  {C n t p r h a : ℕ} {β ζ : ℝ}
  {m : I → ℕ} {A : J → α → ℤ} {x : I → α → ℤ} {M : I → L → Matrix U W ℤ}

structure Witness (I J L X Y : Type) [Fintype J] (p : ℕ) [Fact p.Prime]
    (S : I → L → Matrix U W ℤ) (first : L) (R : I → J → Matrix D D ℤ)
    (left : D → X) (right : D → Y) (a k l r v : ℕ) (β : ℝ) where
  B : Type
  V : Type
  [finB : Fintype B]
  [finV : Fintype V]
  [decB : DecidableEq B]
  [decV : DecidableEq V]
  [posB : Nonempty B]
  [posV : Nonempty V]
  aspect : Fintype.card V ≤ a * Fintype.card B
  π : Matrix B V (ZMod p)
  F : X → Matrix V B (ZMod p)
  G : I → J → Y → Matrix V B (ZMod p)
  pre : ∀ i, π * F i = 1
  post : ∀ i j y, π * G i j y = 1
  costs : ∀ j, ∃ E E' : I → Matrix (D × V) (D × B) (ZMod p),
    (∀ i, MatrixCoding.delta (R i j) (F ∘ left) (G i j ∘ right) = E i + E' i) ∧
    (MatrixCoding.stack E).rank * 2^r ≤ k * Fintype.card (D × B) ∧
    ∀ i, (E' i).rank * 2^v ≤ l * Fintype.card (D × B)
  reads : Robust β (fun i k => castMat (ZMod p) (S i k)) first π G

attribute [instance] Witness.finB Witness.finV Witness.decB Witness.decV
  Witness.posB Witness.posV

lemma section_matrix [Fact p.Prime] (h : small ι p r ⊆ large ι p a)
    (g : SubsetShift.G ι ℤ) :
    LinearMap.toMatrix' (projectTo (ZMod p) h) *
      LinearMap.toMatrix' (family p (ZMod p) h g) = 1 := by
  rw [← LinearMap.toMatrix'_comp]
  have he : (projectTo (ZMod p) h).comp (family p (ZMod p) h g) = LinearMap.id :=
    LinearMap.ext (sections _ h)
  rw [he,LinearMap.toMatrix'_id]

lemma both (ι : Type) [Fintype ι] [DecidableEq ι] (p r d : ℕ)
    [Fact p.Prime] (h : stepCount ι * r ≤ d) :
    Nonempty ↥(small ι p r) ∧ Nonempty ↥(large ι p d) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (small_pos ι p r)
  exact ⟨⟨⟨x,hx⟩⟩,⟨⟨x,included h hx⟩⟩⟩

def property (ι : Type) [Fintype ι] [DecidableEq ι] (C r h p : ℕ) [Fact p.Prime]
    (β : ℝ) (S : I → L → Matrix U W ℤ) (first : L) (R : I → J → Matrix D D ℤ)
    (left : D → X) (right : D → Y) :=
  ∃ w : Witness I J L X Y p S first R left right (ratio ι C)
    (lowFee ι (loss ι C)) (roundFee ι (loss ι C)) r (unitSize r h) β,
    Fintype.card w.V ≤ p^((1+Dim ι)*slots ι)

lemma make [Fact p.Prime] (ht : 0 < t)
    (s : System ι D (plan ι C ht) r h m (code A ∘ x))
    (hp : size ι * (count ι C t)^2 < p) (hβ : β * limit ι C ≤ 1) (first : L)
    (hw : CertifiedAt ι p ((Dim ι + 1)*count ι C t) (order ι (Fintype.card J) t * p^Dim ι)
      (ZMod p) (code A ∘ x) M) :
    property ι C r h p β M first (matrix s) s.start s.hub := by
  let hd := contain ι C t
  let sub := included (p:=p) hd
  let F := family p (ZMod p) sub
  have hf : SmoothSections.Smooth (plan ι C ht).q (plan ι C ht).c (plan ι C ht).C F :=
    ChartIndex.smooth (a:=rate ι C) _ ht rfl hp hd
  obtain ⟨hB,hV⟩ := both ι p _ _ hd
  have hw' := decoder sub hw first β (fun z : Alphabet ι (unitSize r h) => SubsetBox.point z)
    (degree ι C t) (fun b hb => Nat.mul_le_mul_right _ (room hβ hb t))
  refine ⟨{
    B := ↥(small ι p (slots ι*t))
    V := ↥(large ι p (size ι*count ι C t))
    posB := hB
    posV := hV
    aspect := ?_
    π := LinearMap.toMatrix' (projectTo (ZMod p) sub)
    F := minus F r
    G := fun i j => plus F (unitSize r h) (code A (x i) j)
    pre := fun _ => section_matrix sub _
    post := fun _ _ _ => section_matrix sub _
    costs := split_bounds s _ hf
    reads := hw'
  },?_⟩
  · simp only [Fintype.card_coe]
    exact ChartIndex.compare (ι:=ι) (a:=rate ι C) ht rfl
  · simp only [Fintype.card_coe]
    exact polynomial ι C t hp

open ProbeSamples

theorem often [Nonempty J] [Fintype b] [Fintype W] {H : I → ℝ}
    {S : I → Option b → Matrix U W ℤ} (ht : 0 < t)
    (s : System ι D (plan ι C ht) r h m (code A ∘ x))
    (ha : Design A) (hβ : β * limit ι C ≤ 1)
    (hw : Test x H S (Dim ι) C (order ι (Fintype.card J) t) a ζ) (l : ℕ) :
    ∃ p > l, ∃ _ : Fact p.Prime,
      property ι C r h p β S none (matrix s) s.start s.hub := by
  let u := C * order ι (Fintype.card J) t
  let q := count ι C t
  obtain ⟨p,hp,hp',K,hK,hch,hi,hf⟩ :=
    hw.certificates (l + Fintype.card J + u + size ι*q^2 + RepeatedRows.hurdle A q u)
  have hP : size ι*q^2 < p := by omega
  refine ⟨p,by omega,hp',make ht s hP hβ none ?_⟩
  exact SignPolarization.polarize ι ha (count_ge ι C ht) (allowance ι C _ t)
    (by omega) (show RepeatedRows.hurdle A q u < p by omega) (show u < p by omega) hf

end
end PacketWitness
