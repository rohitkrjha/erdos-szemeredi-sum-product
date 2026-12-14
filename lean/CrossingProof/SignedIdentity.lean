import CrossingProof.LocalSoundness
import CrossingProof.FinsumOfAccepted

/- Chapter 8. §8.6. The projection from records to the assembled panels has a one-element fiber. Change variables by this bijection before taking the signed sum. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
open Classical
namespace SumProductProof.First.Annotation

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : Annotation B M R K) 

def send (h : B.Feasible) (j : {t : B.Job x // B.accepted t}) : P.soup.Config x :=
  let Q := Classical.choice (B.pages j.val)
  ⟨P.bag Q,(P.correct x _).mpr (P.bag_sound Q h j.property)⟩

lemma erase_send (h : B.Feasible) (j : {t : B.Job x // B.accepted t}) :
    P.erase (P.send h j).val = B.rows j.val := P.erases _

lemma send_bijective (h : B.Feasible) (x : s.Input) : Function.Bijective (P.send (x:=x) h) := by
  constructor
  · intro j k e
    apply Subtype.ext
    apply B.rows_injective x
    rw [← P.erase_send h j,← P.erase_send h k,e]
  intro m
  have q := (P.correct x m.val).mp m.property
  obtain ⟨j,e,a⟩ := extract q
  exact ⟨⟨j,a⟩,Subtype.ext (P.forces (Classical.choice (B.pages j)) _ q.1 e.symm).symm⟩

lemma to_jobs (h : B.Feasible) (x : s.Input) :
    P.soup.val x = ∑ t : B.Job x, if B.accepted t then B.term (B.rows t) else 0 :=
  accepted_sum (P.soup.configs x).1 (B.accepted (x:=x)) (P.send h)
    (fun t => B.term (B.rows t)) (fun m => P.soup.term m.val) (P.send_bijective h x)
    (fun j => (P.term_eq _).trans (congrArg B.term (P.erase_send h j)))

lemma vary_sum {Y : Type} {u v : Fintype Y} {f g : Y → ℝ} (e : ∀ i, f i = g i) :
    ∑ i ∈ @Finset.univ Y u, f i = ∑ i ∈ @Finset.univ Y v, g i := by
  have eq := Subsingleton.elim u v
  subst v
  exact Finset.sum_congr rfl fun i _ => e i

lemma exact_sum (h : B.Feasible) (x : s.Input) :
    P.soup.val x = ∑ a : s.Setting,
      bundleValue (fun _ : s.pid => B.L) B.C (s.words x a) (s.power a) := by
  let F (j : B.Job x) := if B.accepted j then B.term (B.rows j) else (0:ℝ)
  have inner (a : s.Setting) :
      ∑ c : (∀ p, B.L.Cfg (s.words x a p)), F ⟨a,c⟩ =
        bundleValue (fun _ : s.pid => B.L) B.C (s.words x a) (s.power a) :=
    vary_sum (fun c => if_congr Iff.rfl (B.job_product ⟨a,c⟩) rfl)
  exact (P.to_jobs h x).trans ((Fintype.sum_sigma F).trans (Finset.sum_congr rfl fun a _ => inner a))

end SumProductProof.First.Annotation

end

