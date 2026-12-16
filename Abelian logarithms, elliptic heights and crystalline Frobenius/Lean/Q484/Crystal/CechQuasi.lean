import Q484.Crystal.Cech

namespace Q484.Crystal
noncomputable section

variable {K A B C D E F : Type*} [CommRing K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  (d : A →ₗ[K] B) (δ : B →ₗ[K] C) (e : D →ₗ[K] E) (ε : E →ₗ[K] F)
  (hd : ∀ x, δ (d x) = 0) (he : ∀ x, ε (e x) = 0)
  (u : A →ₗ[K] D) (v : B →ₗ[K] E) (w : C →ₗ[K] F)

/-- Comparison by lifting cocycles modulo boundaries and detecting boundaries. -/
def cechH1LocalEquiv
    (h₀ : ∀ x, v (d x) = e (u x)) (h₁ : ∀ y, w (δ y) = ε (v y))
    (lift : ∀ y, ε y = 0 → ∃ b a, δ b = 0 ∧ v b - y = e a)
    (detect : ∀ b a, δ b = 0 → v b = e a → ∃ x, d x = b) :
    (LinearMap.ker δ ⧸ cechBoundaries d δ hd) ≃ₗ[K]
      (LinearMap.ker ε ⧸ cechBoundaries e ε he) := by
  let f := (v.comp (LinearMap.ker δ).subtype).codRestrict (LinearMap.ker ε)
    (fun b => by
      change ε (v b) = 0
      rw [← h₁, LinearMap.mem_ker.mp b.property, map_zero])
  have hf : cechBoundaries d δ hd ≤ (cechBoundaries e ε he).comap f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨u x, Subtype.ext (h₀ x).symm⟩
  refine LinearEquiv.ofBijective ((cechBoundaries d δ hd).mapQ _ f hf) ⟨?_, ?_⟩
  · intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ b =>
      induction y using Submodule.Quotient.induction_on with
      | _ c =>
        change Submodule.Quotient.mk (p := cechBoundaries e ε he) (f b) =
          Submodule.Quotient.mk (f c) → _
        rw [Submodule.Quotient.eq, Submodule.Quotient.eq]
        rintro ⟨a, ha⟩
        obtain ⟨x,hx⟩ := detect (b-c : LinearMap.ker δ) a
          (LinearMap.mem_ker.mp (b-c : LinearMap.ker δ).property)
          (by
            change v ((b : B) - (c : B)) = e a
            rw [map_sub]
            exact congrArg Subtype.val ha.symm)
        exact ⟨x, Subtype.ext hx⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | _ c =>
      obtain ⟨b,a,hb,ha⟩ := lift c (LinearMap.mem_ker.mp c.property)
      refine ⟨Submodule.Quotient.mk (⟨b,hb⟩ : LinearMap.ker δ), ?_⟩
      change Submodule.Quotient.mk (p := cechBoundaries e ε he) (f ⟨b,hb⟩) =
        Submodule.Quotient.mk c
      rw [Submodule.Quotient.eq]
      exact ⟨a, Subtype.ext ha.symm⟩

/-- For the cone differential (a,b) ↦ (e a + v b, -δ b), exactness at
degrees zero and one suffices. The next source differential is γ. -/
def cechH1ConeEquiv
    (h₀ : ∀ x, v (d x) = e (u x)) (h₁ : ∀ y, w (δ y) = ε (v y))
    {G : Type*} [AddCommGroup G] [Module K G] (γ : C →ₗ[K] G)
    (exact₀ : ∀ a b, e a + v b = 0 → δ b = 0 → ∃ x, u x = a ∧ -(d x) = b)
    (exact₁ : ∀ y c, ε y + w c = 0 → γ c = 0 → ∃ a b, e a + v b = y ∧ -(δ b) = c) :
    (LinearMap.ker δ ⧸ cechBoundaries d δ hd) ≃ₗ[K]
      (LinearMap.ker ε ⧸ cechBoundaries e ε he) := by
  refine cechH1LocalEquiv d δ e ε hd he u v w h₀ h₁ ?_ ?_
  · intro y hy
    obtain ⟨a,b,hab,hb⟩ := exact₁ y 0 (by simp [hy]) (map_zero γ)
    exact ⟨b,-a,neg_eq_zero.mp hb, by rw [← hab, map_neg]; abel⟩
  · intro b a hb ha
    obtain ⟨x,_,hx⟩ := exact₀ (-a) b (by simp [ha]) hb
    exact ⟨-x, by rw [map_neg, hx]⟩

end
end Q484.Crystal
