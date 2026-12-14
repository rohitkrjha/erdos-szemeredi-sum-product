import TwoSigns

/- A maximal comparison omitting one selected inequality must compare every pair. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Arbiter
noncomputable section
open Classical
open Real (log exp)

variable {A : Type*} [CommMonoid A] {J : A → A → A} {r : A → A → Prop}
    {a b x y u v : A}

def permits (J : A → A → A) (a b : A) : Set (A → A → Prop) :=
  {p | Rules J p ∧ Stable p ∧ ¬p a b}

lemma join_chain {c : Set (A → A → Prop)} (hs : c ⊆ permits J a b)
    (hd : DirectedOn (· ≤ ·) c) (hn : c.Nonempty) :
    (fun x y => ∃ p ∈ c, p x y) ∈ permits J a b := by
  obtain ⟨p,hp⟩ := hn
  refine ⟨⟨fun x => ⟨p,hp,(hs hp).1.same x⟩,?_,?_,?_⟩,?_,?_⟩
  · rintro x y z ⟨s,h,q⟩ ⟨t,g,k⟩
    obtain ⟨d,e,u,v⟩ := hd s h t g
    exact ⟨d,e,(hs e).1.pass (u x y q) (v y z k)⟩
  · rintro x y z ⟨s,h,q⟩
    exact ⟨s,h,(hs h).1.put z q⟩
  · intro x y z w
    constructor
    · rintro ⟨s,h,q⟩
      obtain ⟨r,t⟩ := ((hs h).1.cases _ _ _ _).mp q
      exact ⟨⟨s,h,r⟩,⟨s,h,t⟩⟩
    rintro ⟨⟨s,h,q⟩,⟨t,g,k⟩⟩
    obtain ⟨d,e,u,v⟩ := hd s h t g
    exact ⟨d,e,((hs e).1.cases _ _ _ _).mpr ⟨u _ _ q,v _ _ k⟩⟩
  · rintro x y z ⟨s,h,q⟩
    exact ⟨s,h,(hs h).2.1 q⟩
  · rintro ⟨s,h,q⟩
    exact (hs h).2.2 q

theorem linearly_extend (s : Rules J r) (hc : Stable r) (h : ¬ r a b) :
    ∃ p, r ≤ p ∧ Rules J p ∧ Stable p ∧ (∀ x y : A, p x y ∨ p y x) ∧ ¬p a b := by
  have hr : r ∈ permits J a b := ⟨s,hc,h⟩
  obtain ⟨p,hrp,hp⟩ := zorn_le_nonempty₀ (permits J a b)
    (fun c hs k y hy => ⟨_,join_chain hs k.directedOn ⟨y,hy⟩,
      fun t ht x z q => ⟨t,ht,q⟩⟩) r hr
  obtain ⟨l,g,k⟩ := hp.prop
  refine ⟨p,hrp,l,g,?_,k⟩
  intro x y
  have aux (u v : A) (hu : p u v) (q : ¬ Signed p u v a b) : p v u := by
    have hq : Signed p u v ∈ permits J a b := ⟨l.sign hu,sign_stable g u v,q⟩
    have lim : Signed p u v ≤ p := hp.le_of_ge hq (fun _ _ e => sign_in _ _ e)
    exact lim _ _ (sign_reverse _ l _ _)
  rcases l.choice g k x y with h|h
  · exact Or.inr (l.pass (l.second x y) (aux _ _ (l.first x y) h))
  · exact Or.inl (l.pass (l.first x y) (aux _ _ (l.second x y) h))


end
end Arbiter
