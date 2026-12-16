import Q484.Crystal.CechDescent
import Q484.Crystal.CechQuasi

namespace Q484.Crystal.CechDouble
noncomputable section

variable {R : Type*} [CommRing R] {V : ℕ → ℕ → Type*}
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)]
  (T : CechDouble R V)

def diagonalOne (x : V 0 0) : V 1 0 × V 0 1 :=
  (T.h 0 0 x, T.v 0 0 x)

def diagonalTwo (x : V 1 0 × V 0 1) : V 2 0 × V 1 1 × V 0 2 :=
  (T.h 1 0 x.1, T.v 1 0 x.1 + T.h 0 1 x.2, T.v 0 1 x.2)

def diagonalThree (x : V 2 0 × V 1 1 × V 0 2) :
    V 3 0 × V 2 1 × V 1 2 × V 0 3 :=
  (T.h 2 0 x.1, T.v 2 0 x.1 + T.h 1 1 x.2.1,
   T.v 1 1 x.2.1 + T.h 0 2 x.2.2, T.v 0 2 x.2.2)

variable {A B C D E F G : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G]

/-- Put cone degree −1 in total degree zero. No exactness assumptions are
needed outside the two diagonals in total degrees one and two. -/
def coneComparison
    (d : A →ₗ[R] B) (δ : B →ₗ[R] C) (e : D →ₗ[R] E) (ε : E →ₗ[R] F)
    (hd : ∀ x, δ (d x) = 0) (he : ∀ x, ε (e x) = 0)
    (u : A →ₗ[R] D) (v : B →ₗ[R] E) (w : C →ₗ[R] F)
    (h₀ : ∀ x, v (d x) = e (u x)) (h₁ : ∀ y, w (δ y) = ε (v y))
    (γ : C →ₗ[R] G)
    (φ₀ : A ≃ₗ[R] V 0 0) (φ₁ : (D × B) ≃ₗ[R] (V 1 0 × V 0 1))
    (φ₂ : (E × C) ≃ₗ[R] (V 2 0 × V 1 1 × V 0 2))
    (φ₃ : (F × G) →ₗ[R] (V 3 0 × V 2 1 × V 1 2 × V 0 3))
    (p₀ : ∀ x, φ₁ (u x, -(d x)) = T.diagonalOne (φ₀ x))
    (p₁ : ∀ a b, φ₂ (e a + v b, -(δ b)) = T.diagonalTwo (φ₁ (a,b)))
    (p₂ : ∀ y c, φ₃ (ε y + w c, -(γ c)) = T.diagonalThree (φ₂ (y,c)))
    (lift₀₁ : ∀ z, T.v 0 1 z = 0 → ∃ x, T.v 0 0 x = z)
    (inj₁₀ : ∀ y, T.v 1 0 y = 0 → y = 0)
    (lift₀₂ : ∀ z, T.v 0 2 z = 0 → ∃ b, T.v 0 1 b = z)
    (lift₁₁ : ∀ y, T.v 1 1 y = 0 → ∃ a, T.v 1 0 a = y)
    (inj₂₀ : ∀ x, T.v 2 0 x = 0 → x = 0) :
    (LinearMap.ker δ ⧸ cechBoundaries d δ hd) ≃ₗ[R]
      (LinearMap.ker ε ⧸ cechBoundaries e ε he) := by
  refine cechH1ConeEquiv d δ e ε hd he u v w h₀ h₁ γ ?_ ?_
  · intro a b hab hb
    have h : T.diagonalTwo (φ₁ (a,b)) = 0 := by
      rw [← p₁, hab, hb, neg_zero]
      exact map_zero φ₂
    obtain ⟨x,hx,hz⟩ := T.totalExactOne lift₀₁ inj₁₀ (φ₁ (a,b)).1 (φ₁ (a,b)).2
      (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2) h)
    refine ⟨φ₀.symm x, ?_⟩
    apply Prod.mk.inj
    apply φ₁.injective
    rw [p₀, φ₀.apply_symm_apply]
    exact Prod.ext hx hz
  · intro y c hy hc
    have h : T.diagonalThree (φ₂ (y,c)) = 0 := by
      rw [← p₂, hy, hc, neg_zero]
      exact map_zero φ₃
    obtain ⟨a,b,ha,hb,hz⟩ := T.totalExactTwo lift₀₂ lift₁₁ inj₂₀
      (φ₂ (y,c)).1 (φ₂ (y,c)).2.1 (φ₂ (y,c)).2.2
      (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2.1) h)
      (congrArg (fun t => t.2.2.2) h)
    obtain ⟨⟨r,s⟩,hrs⟩ := φ₁.surjective (a,b)
    refine ⟨r,s,?_⟩
    apply Prod.mk.inj
    apply φ₂.injective
    rw [p₁, hrs]
    exact Prod.ext ha (Prod.ext hb hz)

end
end Q484.Crystal.CechDouble
