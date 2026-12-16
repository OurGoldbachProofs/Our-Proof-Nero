import Q473Plus.Surface.OpenChart
import Q473Plus.Surface.StandardCount
import Q473Plus.Surface.PullbackCount
import Q473Plus.Surface.Profiles

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Q473Plus.Exact QuadraticAlgebra Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {A : AbelianVariety K} (C : LayerCoordinates p (Fin 4) A.Points)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (ρ : Gal K →* G) (action : G.subtype.comp ρ = LayerCoordinates.representation (Gal K) C)

include action in
set_option maxHeartbeats 1800000 in
theorem relative_count [CompactSpace G] (M : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) [CompactSpace M]
    (symp : standardDualGroup M) (sub : G ≤ M) (op : IsOpen {g : M | g.val ∈ G}) (bch : SurfaceBCH p)
    (hp : 2 < p) (D c a b v w : ℤ_[p]) (L : ℕ)
    (hv : IsUnit (v^2-D*w^2)) (hD : IsUnit D) (hc : c ∣ (p : ℤ_[p])^L)
    (count : ℕ → ℕ → ℕ)
    (profile : ∀ E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w,
      ∀ᶠ j : ℕ in atTop, surfaceProfile D c a b v w L j E (count j)) :
    realizesProfile A ρ count := by
  have h₂ : IsUnit (2 : ℤ_[p]) := by
    simpa using (unit_number (p := p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  obtain ⟨q,hq⟩ := isUnit_iff_exists_inv.mp h₂
  obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp hv
  obtain ⟨f,hf⟩ := isUnit_iff_exists_inv.mp hD
  have ht : (p : ℤ_[p])^L ≠ 0 := pow_ne_zero L (NeZero.ne _)
  let E := symplecticBasis D ((p : ℤ_[p])^L) v w e f q ht he hf hq
  obtain ⟨F,hF⟩ := rational_frame ht E
  obtain ⟨k,_,_,inside,near⟩ := open_chart bch M G symp sub op F
  exact pullback_count C G ρ action bch D c a b v w e f q L he hf hq hc F hF k inside near
    count (profile E)

include action in
theorem open_principal_count [CompactSpace G] (M : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p])) [CompactSpace M]
    (symp : standardDualGroup M) (sub : G ≤ M) (op : IsOpen {g : M | g.val ∈ G})
    (analytic : Q473.ModelBridge.GeometricUniformisation) (bch : SurfaceBCH p)
    (hp : 2 < p) (L : ℕ) (hL : 2 ≤ L) :
    realizesProfile A ρ (fun r h => 4*r*2^h-7*L+1+correction p L h) := by
  obtain ⟨x,_,H⟩ := principal_profiles analytic bch hp (isUnit_one : IsUnit (1 : ℤ_[p]))
  have hv : IsUnit ((1 : ℤ_[p])^2-1*(-p)^2) := by rw [unit_residue]; simp
  exact relative_count C G ρ action M symp sub op bch hp 1 p x.re x.im 1 (-p) L hv isUnit_one
    (dvd_pow_self _ (by omega)) _ (H L hL)

end Q473Plus.Surface


