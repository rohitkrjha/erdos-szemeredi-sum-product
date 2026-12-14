import CrossingProof.Graft

/- Chapter 8. §8.2. Check which ports are still exposed and which constraints the new edge imposes. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Network.Joint

variable {V W : Type} {A : Network V} {B : Network W} {l r : List (Dart V)}
    {p : Dart V} {q : Dart W} {t : List (Dart W)} (j : Joint A B l p r q t)

lemma left_mem (d : Dart V) :
    left d ∈ j.legs ↔ d ∈ l++p::r ∧ d ≠ p := by
  obtain ⟨_,v,f⟩ := List.nodup_append.mp j.a.nodup
  have ha : p ∉ l := fun g => f p g p List.mem_cons_self rfl
  have hb := (List.nodup_cons.mp v).1
  have h (q : Dart W) : right q ≠ left d := by simp [right,left,onDart]
  by_cases e : d = p
  · subst d
    simp [legs,h,left_inj.eq_iff,ha,hb]
  simp [legs,h,left_inj.eq_iff,e]

lemma right_mem (d : Dart W) :
    right d ∈ j.legs ↔ d ∈ q::t ∧ d ≠ q := by
  have h (p : Dart V) : left p ≠ right d := by simp [right,left,onDart]
  by_cases e : d = q
  · subst d
    simp [legs,h,right_inj.eq_iff,(List.nodup_cons.mp j.b.nodup).1]
  simp [legs,h,right_inj.eq_iff,e]

lemma nodup : j.legs.Nodup := by
  obtain ⟨hl,hr,h⟩ := List.nodup_append.mp j.a.nodup
  have a : (l.map (@left V W)).Nodup := hl.map left_inj
  have b : (t.map (@right V W)).Nodup := (List.nodup_cons.mp j.b.nodup).2.map right_inj
  have c : (r.map (@left V W)).Nodup := (List.nodup_cons.mp hr).2.map left_inj
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨a,b,?_⟩,c,?_⟩
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
    simp [left,right,onDart]
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  rcases List.mem_append.mp hx with h₁|h₂
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h₁
    exact fun e => h k hk i (List.mem_cons_of_mem _ hi) (left_inj e)
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h₂
  simp [left,right,onDart]

lemma stub : ∀ d ∈ j.legs, j.graft.graph.flip d = d := by
  apply cases_dart
  · intro d hd
    obtain ⟨a,b⟩ := (j.left_mem d).mp hd
    rw [j.flip_left,ite_eq_right b,j.a.stub d a]
  intro d hd
  obtain ⟨a,b⟩ := (j.right_mem d).mp hd
  rw [j.flip_right,ite_eq_right b,j.b.stub d a]

lemma compatible {α : Type} {op : α → α} (m : Dart (V ⊕ W) → α)
    (hop : Function.Involutive op) :
    (∀ d, d ∉ j.legs → m (j.graft.graph.flip d) = op (m d)) ↔
    (∀ d, d ∉ l++p::r → m (left (A.graph.flip d)) = op (m (left d))) ∧
    (∀ d, d ∉ q::t → m (right (B.graph.flip d)) = op (m (right d))) ∧
    m (left p) = op (m (right q)) := by
  constructor
  · intro a
    refine ⟨fun d hd => ?_,fun d hd => ?_,?_⟩
    · have ne : d ≠ p := by rintro rfl; simp at hd
      have b := a (left d) (mt (fun z => ((j.left_mem _).mp z).1) hd)
      rwa [j.flip_left,ite_eq_right ne] at b
    · have ne : d ≠ q := by rintro rfl; simp at hd
      have b := a (right d) (mt (fun z => ((j.right_mem _).mp z).1) hd)
      rwa [j.flip_right,ite_eq_right ne] at b
    simpa [j.flip_right] using a (right q) (by simp [j.right_mem])
  rintro ⟨a,b,c⟩
  apply cases_dart
  · intro d hd
    rw [j.flip_left]
    by_cases h : d = p
    · rw [ite_eq_left h,h,c,hop]
    rw [ite_eq_right h]
    exact a _ (fun g => hd ((j.left_mem d).mpr ⟨g,h⟩))
  intro d hd
  rw [j.flip_right]
  by_cases h : d = q
  · rw [ite_eq_left h,h,c]
  rw [ite_eq_right h]
  exact b _ (fun g => hd ((j.right_mem d).mpr ⟨g,h⟩))

end SumProductProof.Patch.Network.Joint

end

