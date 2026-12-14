import ParallelWires

/- Reindexing both ways within each site retains the precise integral entries. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Pack
noncomputable section
open Classical
open Real (log exp)

variable {S R T : Type} {U V W Y : Pack S}

def idle (S : Type) : Pack S :=
  ⟨Unit,⟨fun _ _ _ => True,fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,
    fun _ => Subsingleton.elim _ _,fun x _ => ⟨x,fun _ => trivial⟩,⟨∅,fun _ _ _ _ => trivial⟩⟩,
     1,one_ne_zero⟩

def Rename (U V : Pack S) : Prop :=
  ∃ e : U.X ≃ V.X, (∀ s x y, U.B.rel s x y ↔ V.B.rel s (e x) (e y)) ∧
    ∀ x, U.x x = V.x (e x)

@[refl] lemma Rename.refl (U : Pack S) : U.Rename U :=
  ⟨Equiv.refl _,fun _ _ _ => Iff.rfl,fun _ => rfl⟩

@[symm] lemma Rename.symm (h : U.Rename V) : V.Rename U := by
  obtain ⟨e,f,g⟩ := h
  refine ⟨e.symm,fun s x y => ?_,fun x => ?_⟩
  · simpa using (f s (e.symm x) (e.symm y)).symm
  simpa using (g (e.symm x)).symm

lemma Rename.trans (h : U.Rename V) (k : V.Rename W) : U.Rename W := by
  obtain ⟨e,f,g⟩ := h
  obtain ⟨e',f',g'⟩ := k
  exact ⟨e.trans e',fun s x y => (f s x y).trans (f' s _ _),
    fun x => (g x).trans (g' _)⟩

lemma Rename.prod (h : U.Rename V) (k : W.Rename Y) :
    (U.pair W).Rename (V.pair Y) := by
  obtain ⟨e,f,g⟩ := h
  obtain ⟨e',f',g'⟩ := k
  refine ⟨e.prodCongr e',?_,?_⟩
  · exact fun s x y => and_congr (f s _ _) (f' s _ _)
  exact fun x => congrArg₂ (· * ·) (g _) (g' _)

lemma pair_swap (U V : Pack S) : (U.pair V).Rename (V.pair U) :=
  ⟨Equiv.prodComm U.X V.X,fun _ _ _ => and_comm,fun _ => mul_comm _ _⟩

lemma pair_assoc (U V W : Pack S) : ((U.pair V).pair W).Rename (U.pair (V.pair W)) :=
  ⟨Equiv.prodAssoc U.X V.X W.X,fun _ _ _ => and_assoc,fun _ => mul_assoc _ _ _⟩

lemma pair_idle (U : Pack S) : (U.pair (idle S)).Rename U :=
  ⟨Equiv.prodPUnit U.X,fun _ _ _ => ⟨And.left,fun h => ⟨h,trivial⟩⟩,fun _ => mul_one _⟩

def sameSetoid (S : Type) : Setoid (Pack S) :=
  ⟨Rename,Rename.refl,Rename.symm,Rename.trans⟩

def send (f : S → R) (U : Pack S) : Pack R := ⟨U.X,U.B.map f,U.x,U.live⟩

lemma Rename.send (h : U.Rename V) (f : S → R) :
    (U.send f).Rename (V.send f) := by
  obtain ⟨e,k,l⟩ := h
  refine ⟨e,fun t x y => ?_,l⟩
  exact forall_congr' fun s => forall_congr' fun _ => k s x y

lemma send_prod (f : S → R) (U V : Pack S) :
    (U.pair V).send f = (U.send f).pair (V.send f) := by
  have h : (U.B.prod V.B).map f = (U.B.map f).prod (V.B.map f) := by
    ext
    simp only [Board.rel_map,Board.rel_prod,forall_and]
  simp only [pair,send,h]

lemma send_id (U : Pack S) : U.send id = U := by
  have h : U.B.map id = U.B := by ext; simp
  simp [send,h]

lemma send_send (f : S → R) (g : R → T) (U : Pack S) :
    (U.send f).send g = U.send (g ∘ f) := by
  have h : (U.B.map f).map g = U.B.map (g ∘ f) := by
    ext s x y
    simp only [Board.rel_map,Function.comp_apply]
    exact ⟨fun h a ha => h _ ha _ rfl,fun h _ hc _ ha => h _ (ha ▸ hc)⟩
  simp only [send,h]


end
end Ledger.Pack
