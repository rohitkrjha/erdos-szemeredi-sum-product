import CrossingProof.ClosedWords

/- Chapter 8. §8.3. Turn the linear routing of balanced lists into a lifting property, and erase unused positions from a cyclic word. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V : Type} {G : Map V}

variable {T : Type}

lemma assign {l : List T} (nod : l.Nodup) (u : List Plane)
    (hu : u.length = l.length) : ∃ f, l.map f = u := by
  induction l generalizing u with
  | nil => cases u <;> simp_all
  | cons a l ih =>
    obtain ⟨e,t⟩ := List.nodup_cons.mp nod
    cases u with
    | nil => simp at hu
    | cons x u =>
      obtain ⟨f,rfl⟩ := ih t u (by simpa using hu)
      refine ⟨fun b => if b = a then x else f b,?_⟩
      rw [List.map_cons,ite_eq_left rfl]
      exact congrArg _ (List.map_congr_left fun b hb => ite_eq_right (by rintro rfl;contradiction))

lemma Routing.lift {l : List (Dart V)} (a : G.Routing l) (hl : l.Nodup) : G.OpenLift l := by
  intro u len bal
  obtain ⟨z,rfl⟩ := assign hl u len
  let x d := (z d).1
  let y d := (z d).2
  change (l.map (pair x y)).sum = 0 at bal
  rw [list_sum_pair] at bal
  have X : (l.map x).sum = 0 := congrArg Prod.fst bal
  have Y : (l.map y).sum = 0 := congrArg Prod.snd bal
  refine ⟨_,(a.flow x X).pair (a.flow y Y),?_,a.areas _ _ X Y⟩
  exact List.map_congr_left fun d hd => Prod.ext (a.agree _ _ hd) (a.agree _ _ hd)

lemma sum_map_ite_filter {M : Type} [AddMonoid M]
    (p : T → Prop) [DecidablePred p] (l : List T) (f : T → M) :
    (l.map (fun a => if p a then f a else 0)).sum =
      ((l.filter (p ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h,ih]

lemma area_map_ite_filter (p : T → Prop) [DecidablePred p] (l : List T) (f : T → Plane) :
    area (l.map (fun a => if p a then f a else 0)) =
      area ((l.filter (p ·)).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,area_cons,ih,sum_map_ite_filter]
    by_cases h : p a <;> simp [h,area_cons,wedge]

end SumProductProof.Map

end

