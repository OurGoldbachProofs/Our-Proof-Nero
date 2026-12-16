import Q473Plus.Lie.Noetherian
import Q473Plus.Lie.Binary
namespace Q473Plus.Lie.Greenberg

variable {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing B]
    {I : Type*} {X R : I → Type*} [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]

theorem uniform_tree (f : A →+* B)
    (clearDen : ∀ b : B, ∃ a : A, ∃ u : Bˣ, f a = (u : B)*b)
    (ev : ∀ i, A →+* (X i → R i)) (p : ∀ i, R i)
    (near : ∀ i, ℕ → X i → X i → Prop)
    (rep : ∀ F : Set A, F.Finite → ∀ a, f a ∈ rational f F →
      ∃ c : ℕ, ∀ i, ∃ u : R i, ¬ (p i)^(c+1) ∣ u ∧
        (fun x => u * ev i a x) ∈ Ideal.span (ev i '' F))
    (chart : ∀ F : Set A, F.Finite → (rational f F).IsPrime →
      (∀ i g, g ∈ F → ∀ x, ev i g x = 0) ∨
      ∃ q J : A, f (q*J) ∉ rational f F ∧ ∀ i, ∃ G ⊆ ev i '' F,
        (∀ n x y, near i n x y → p i ^ n ∣ ev i q x - ev i q y) ∧
        (∀ y, (∀ g ∈ G, g y = 0) → ∀ g ∈ ev i '' F, ev i q y * g y = 0) ∧
        (∀ k n : ℕ, ∀ x, 2*n ≤ k → (¬ p i ^ n ∣ ev i J x) →
          (∀ g ∈ G, p i ^ k ∣ g x) →
          ∃ y, near i (k-n) x y ∧ ∀ g ∈ G, g y = 0))
    (F : Set A) (hF : F.Finite) :
    ∃ T : Tree, ∀ i, Valid (p i) (near i) T (ev i '' F) := by
  apply by_adjoining f clearDen (fun H => ∃ T : Tree, ∀ i, Valid (p i) (near i) T (ev i '' H))
    _ _ _ F hF
  · intro H hh ht
    obtain ⟨c,hc⟩ := rep H hh 1 (by rw [ht]; trivial)
    refine ⟨.unit c, fun i => ?_⟩
    obtain ⟨u,hu,he⟩ := hc i
    rw [Valid]
    exact ⟨u,hu,by simpa using he⟩
  · intro H hh hp ih
    rcases chart H hh hp with hz | ⟨q,J,hq,h⟩
    · refine ⟨.trivial, fun i => ?_⟩
      rw [Valid]
      rintro _ ⟨g,hg,rfl⟩ x
      exact hz i g hg x
    obtain ⟨T,ht⟩ := ih _ hq
    refine ⟨.minor T, fun i => ?_⟩
    obtain ⟨G,hg,hq',hk,hl⟩ := h i
    rw [Valid]
    refine ⟨G,hg,ev i q,ev i J,hq',hk,hl,?_⟩
    have hv := ht i
    rw [imageAdjoin,map_mul] at hv
    exact hv
  · rintro H hh a b hab ⟨T,ht⟩ ⟨U,hu⟩
    obtain ⟨c,hc⟩ := rep H hh _ hab
    refine ⟨binary c T U, fun i => ?_⟩
    obtain ⟨u,hnu,h⟩ := hc i
    rw [map_mul] at h
    exact valid_binary (p i) (near i) _ (ev i a) (ev i b) T U c u hnu h
      (by simpa only [imageAdjoin] using ht i)
      (by simpa only [imageAdjoin] using hu i)

end Q473Plus.Lie.Greenberg

