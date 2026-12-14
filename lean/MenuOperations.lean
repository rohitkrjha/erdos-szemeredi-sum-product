import IntegralTiles

/- Finite nonempty menus of nonzero integral arrays. Their arithmetic is union and pointwise multiplication. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)


open scoped Pointwise

def menus (S : Type) : Submonoid (Finset (Tile S)) where
  carrier := {v | v.Nonempty}
  one_mem' := ⟨1,Finset.mem_one.mpr rfl⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_,Finset.mem_mul.mpr ⟨_,ha,_,hb,rfl⟩⟩

abbrev Menu (S : Type) := ↥(menus S)

namespace Menu
variable {S R T : Type} {A B : Menu S} {x : Tile S}

lemma nonempty (A : Menu S) : A.val.Nonempty := A.property

def alt (A B : Menu S) : Menu S := ⟨A.val ∪ B.val, (nonempty A).mono Finset.subset_union_left⟩

@[simp] lemma alt_val (A B : Menu S) : (alt A B).val = A.val ∪ B.val := rfl
lemma alt_alt (A : Menu S) : alt A A = A := Subtype.ext (Finset.union_idempotent _)
lemma alt_mul (A B C : Menu S) : alt A B * C = alt (A*C) (B*C) :=
  Subtype.ext Finset.union_mul
lemma alt_assoc (A B C : Menu S) : alt (alt A B) C = alt A (alt B C) :=
  Subtype.ext (Finset.union_assoc _ _ _)
lemma alt_comm (A B : Menu S) : alt A B = alt B A := Subtype.ext (Finset.union_comm _ _)

def just : Tile S →* Menu S where
  toFun x := ⟨{x},Finset.singleton_nonempty _⟩
  map_one' := Subtype.ext Finset.singleton_one
  map_mul' _ _ := Subtype.ext (Finset.singleton_mul_singleton _ _).symm

@[simp] lemma just_val (x : Tile S) : (just x).val = {x} := rfl

lemma of_finset (v : Finset (Tile S)) (h : v.Nonempty) : ∃ A : Menu S, A.val = v :=
  ⟨⟨v,h⟩,rfl⟩

def send (f : S → R) : Menu S →* Menu R where
  toFun A := ⟨A.val.image (Tile.send f),(nonempty A).image _⟩
  map_one' := Subtype.ext (by
    change Finset.image _ (1 : Finset (Tile S)) = (1 : Finset (Tile R))
    rw [← Finset.singleton_one,← Finset.singleton_one,Finset.image_singleton,map_one])
  map_mul' _ _ := Subtype.ext (Finset.image_mul _)

@[simp] lemma send_val (f : S → R) (A : Menu S) :
    (send f A).val = A.val.image (Tile.send f) := rfl

@[simp] lemma send_alt (f : S → R) (A B : Menu S) :
    send f (alt A B) = alt (send f A) (send f B) := Subtype.ext (Finset.image_union ..)

@[simp] lemma send_just (f : S → R) (x : Tile S) :
    send f (just x) = just (Tile.send f x) := Subtype.ext (Finset.image_singleton ..)

@[simp] lemma send_id (A : Menu S) : send id A = A := by
  apply Subtype.ext
  ext
  simp

lemma send_send (f : S → R) (g : R → T) (A : Menu S) :
    send g (send f A) = send (g ∘ f) A := by
  apply Subtype.ext
  rw [send_val,send_val,send_val,Finset.image_image]
  exact Finset.image_congr (fun ⦃x⦄ _ => Tile.send_send f g x)

end Menu


end
end Ledger
