import CrossingProof.PanelAlphabet
import CrossingProof.PanelTotals

/- Chapter 8. §8.3. For fixed terminal marks, the name assignment is forced before the face tags, and those in turn force each of the sums. Acceptance tests only these unique data. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}
variable (N : NameScheme M) (S : SumScheme M 5)
variable [NeZero b]
local notation "Local" => Env (Option (Fin b) × alphabet N S b)
variable (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)
local notation "L" => loc N S G t

variable [Fintype V]
include hr
lemma fill_unique (hm : Nat.card V ≤ M) (hg : G.Preconn) :
    ∃! c, ∀ v, Fill N S (L c v) := by
  have hu := root_unique hr
  obtain ⟨a,ha,uniqueA⟩ := N.valid G _ hm hu hg
  have inj : Injective (N.name ∘ a) := (N.sound G _ hu a ha).2.1
  obtain ⟨p,hp,uniqueP⟩ := gen_unique G t _ inj
  let e := view G t (N.name ∘ a) p
  obtain ⟨x,hx,uniqueX⟩ := S.valid G _ hm hu hg (left ∘ e)
    (fun _ => Nat.succ_le_succ (count_le _))
  obtain ⟨y,hy,uniqueY⟩ := S.valid G _ hm hu hg (right ∘ e)
    (fun _ => (count_le _).trans (by decide))
  refine ⟨fun v => (a v,p v,x v,y v),fun v => ⟨ha v,hp v,hx v,hy v⟩,?_⟩
  intro c hc
  have ea : (fun v => (c v).1) = a := uniqueA _ fun v => (hc v).names
  subst a
  have ep : (fun v => (c v).2.1) = p := uniqueP _ fun v => (hc v).tags
  subst p
  have ex : (fun v => (c v).2.2.1) = x := uniqueX _ fun v => (hc v).lhs
  have ey : (fun v => (c v).2.2.2) = y := uniqueY _ fun v => (hc v).rhs
  subst x y
  rfl

lemma fill_sound (c : V → alphabet N S b) (hc : ∀ v, Fill N S (L c v)) :
    Injective (fun v => N.name (c v).1) ∧ Nat.card V ≤ M ∧
      (G.Panel t ↔ ∀ v, Accept N S (L c v)) := by
  have hu := root_unique hr
  let a v := (c v).1
  let p v := (c v).2.1
  obtain ⟨hg,inj,small⟩ := N.sound G _ hu a (fun v => (hc v).names)
  let e := view G t (N.name ∘ a) p
  have x := S.sound G _ hu (left ∘ e) (fun v => (c v).2.2.1) (fun v => (hc v).lhs)
  have y := S.sound G _ hu (right ∘ e) (fun v => (c v).2.2.2) (fun v => (hc v).rhs)
  refine ⟨inj,small,?_⟩
  rw [verify G t _ inj hr hg p (fun v => (hc v).tags)]
  constructor
  · rintro ⟨hv,eq⟩ v
    exact ⟨hv v, (x v).trans (eq.trans (congrArg Nat.succ (y v).symm))⟩
  intro h
  obtain ⟨v,_⟩ := hr.exists
  exact ⟨fun w => (h w).1, (x v).symm.trans ((h v).2.trans (congrArg Nat.succ (y v)))⟩

end SumProductProof.PanelChecker

end

