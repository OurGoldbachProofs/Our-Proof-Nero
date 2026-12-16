import Q473Plus.Surface.Profile

namespace Q473Plus.Surface
open QuadraticAlgebra Filter Topology
variable {p q : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem principal_profiles (analytic : Q473.ModelBridge.GeometricUniformisation)
    (bch : SurfaceBCH p) {D : ℤ_[p]} (hp : 2 < p) (hD : IsUnit D) :
    ∃ x : QuadraticAlgebra ℤ_[p] D 0, (p : ℤ_[p]) ∣ x.im ∧
    ∀ L : ℕ, 2 ≤ L →
    ∀ E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) 1 (-p),
    ∀ᶠ r : ℕ in atTop, surfaceProfile D p x.re x.im 1 (-p) L r E
      (fun h => 4*r*2^h-7*L+1+correction p L h) := by
  obtain ⟨x,dvd,H⟩ := principal_lattices hp hD
  refine ⟨x,dvd,?_⟩
  intro L hL E
  have eq : x^(2^(0 : ℕ)) = x := by simp
  have h := surface_profiles analytic bch D p 1 (-p) L (dvd_pow_self _ (by omega))
    (fun i => (x^(2^i)).re) (fun i => (x^(2^i)).im) (by simpa only [eq] using dvd)
    E (fun r h => 4*r*2^h-7*L+1+correction p L h)
    (fun r hr => by simpa only [eq] using (H L r hL hr).1)
    (fun r hr => (H L r hL hr).2)
  simpa only [eq] using h

set_option maxHeartbeats 1000000 in
theorem selected_profiles (analytic : Q473.ModelBridge.GeometricUniformisation)
    (bch : SurfaceBCH p) (hp : selectedPrime q p) (hq : 2 ≤ q) :
    ∃ (D : ℤ_[p]) (x : quadOrder D), IsUnit D ∧
    ∀ a L : ℕ, let v := 1 + star (x^(2^a))
    IsUnit v.norm ∧
    ∀ E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v.re v.im,
    ∀ᶠ r : ℕ in atTop, surfaceProfile D 1 x.re x.im v.re v.im L r E
      (fun h => 4*r*2^h-6*L+(if h ≡ a [MOD q] then L else 0)) := by
  obtain ⟨D,x,hD,H⟩ := selected_lattices hp hq
  refine ⟨D,x,hD,?_⟩
  intro a L v
  refine ⟨(H a L (4*L) le_rfl).1,?_⟩
  intro E
  have eq : x^(2^(0 : ℕ)) = x := by simp
  have h := surface_profiles analytic bch D 1 v.re v.im L (one_dvd _)
    (fun i => (x^(2^i)).re) (fun i => (x^(2^i)).im) (one_dvd _)
    E (fun r h => 4*r*2^h-6*L+(if h ≡ a [MOD q] then L else 0))
    (fun r hr => by simpa only [eq] using (H a L r hr).2.1)
    (fun r hr h _ => (H a L r hr).2.2 h)
  simpa only [eq] using h

end Q473Plus.Surface
