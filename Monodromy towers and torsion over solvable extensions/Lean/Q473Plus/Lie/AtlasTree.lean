import Q473Plus.Lie.Noetherian
import Q473Plus.Lie.Stratify

namespace Q473Plus.Lie.Greenberg
variable {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing B]
    {I : Type*} {X R S W : I → Type*} [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    [∀ i, CommRing (S i)]

theorem stratify_exists (f : A →+* B)
    (clearDen : ∀ b : B, ∃ a : A, ∃ u : Bˣ, f a = (u : B)*b)
    (ev : ∀ i, A →+* (X i → R i)) (p : ∀ i, R i) (π : ∀ i, S i)
    (near : ∀ i, ℕ → X i → X i → Prop) (a : A)
    (det res split : ∀ i, X i → ℕ → W i → S i)
    (zero : ∀ F : Set A, F.Finite → ∀ g, f g ∈ rational f F →
      ∀ i x, (∀ h ∈ ev i '' F, h x = 0) → ev i g x = 0)
    (approx : ∀ F : Set A, F.Finite → ∃ T, ∀ i, Valid (p i) (near i) T (ev i '' F))
    (generic : ∀ F : Set A, F.Finite → (rational f F).IsPrime → f a ∉ rational f F →
      ∃ q : A, f q ∉ rational f F ∧ ∃ D n : ℕ, ∀ A' c : ℕ, 0 < c →
      ∀ i t x, (∀ h ∈ ev i '' F, h x = 0) → (¬ p i ^ (t+1) ∣ ev i a x) →
        (¬ p i ^ (A'*(20*(c*(t+1)))) ∣ ev i q x) →
        ∃ s w, 1 ≤ s ∧ s ≤ 20*A'*c*D*(n+1)*(t+1) ∧
          det i x s w ∣ π i ^ (2*s) ∧ res i x s w = 0 ∧ split i x s w = 0)
    (F : Set A) (hF : F.Finite) :
    ∃ T, ∀ i, Covers (p i) (π i) (near i) (ev i a) (det i) (res i) (split i) T (ev i '' F) := by
  let P := fun H : Set A => ∃ T, ∀ i, Covers (p i) (π i) (near i) (ev i a)
    (det i) (res i) (split i) T (ev i '' H)
  have trivialCase (H : Set A) (hh : H.Finite) (ha : f a ∈ rational f H) : P H :=
    ⟨.zero, fun i => by rw [Covers]; exact zero H hh a ha i⟩
  refine by_adjoining f clearDen P ?_ ?_ ?_ F hF
  · intro H hh hu
    exact trivialCase H hh (by rw [hu]; trivial)
  · intro H hh hp ih
    by_cases ha : f a ∈ rational f H
    · exact trivialCase H hh ha
    obtain ⟨q,hq,D,n,gen⟩ := generic H hh hp ha
    obtain ⟨C,hC⟩ := ih q hq
    obtain ⟨T,hT⟩ := approx _ (hh.insert q)
    refine ⟨.openPart D n T C, fun i => ?_⟩
    rw [Covers]
    exact ⟨ev i q,by simpa only [imageAdjoin] using hT i,
      by simpa only [imageAdjoin] using hC i,gen _ _ (constant_pos C) i⟩
  · rintro H hh u v huv ⟨U,hU⟩ ⟨V,hV⟩
    refine ⟨.cover 2 ![U,V], fun i => ?_⟩
    rw [Covers]
    refine ⟨![ev i '' insert u H,ev i '' insert v H],?_,?_⟩
    · intro x hx
      have h := zero H hh _ huv i x hx
      rw [map_mul,Pi.mul_apply] at h
      rcases mul_eq_zero.mp h with hu | hv
      · refine ⟨0,?_⟩
        change ∀ g ∈ ev i '' insert u H, g x = 0
        rw [imageAdjoin]
        exact Set.forall_mem_insert.mpr ⟨hu,hx⟩
      · refine ⟨1,?_⟩
        change ∀ g ∈ ev i '' insert v H, g x = 0
        rw [imageAdjoin]
        exact Set.forall_mem_insert.mpr ⟨hv,hx⟩
    · intro j
      fin_cases j
      · exact hU i
      · exact hV i

end Q473Plus.Lie.Greenberg

