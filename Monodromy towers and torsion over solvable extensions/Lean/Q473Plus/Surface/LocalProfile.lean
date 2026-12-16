import Q473Plus.Surface.ProfileOpen
import Q473Plus.Surface.ChartDepth

namespace Q473Plus.Surface
open NormedSpace Filter Topology
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

def localSimilitudeChart (F : (SurfaceEnd p)ˣ) (ι : G →* (SurfaceEnd p)ˣ) (k : ℕ) : Prop :=
  Function.Injective ι ∧ Continuous ι ∧
  (∀ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]), standardSimLie N →
    ∃ g : G, exp (chartOperator F ((p : ℤ_[p])^k • N)) = (ι g).val) ∧
  (∀ d : ℕ, k ≤ d → ∀ᶠ g in 𝓝 (1 : G), ∃ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]),
    standardSimLie N ∧ exp (chartOperator F ((p : ℤ_[p])^d • N)) = (ι g).val)

set_option maxHeartbeats 1800000 in
theorem local_profile (bch : SurfaceBCH p) (D c a b v w e f q : ℤ_[p]) (L : ℕ)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1) (hc : c ∣ (p : ℤ_[p])^L)
    (F : (SurfaceEnd p)ˣ)
    (hF : ∀ X, F.val (rationalVector p X) = rationalVector p
      (symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq X).val)
    (ι : G →* (SurfaceEnd p)ˣ) (k : ℕ) (chart : localSimilitudeChart F ι k)
    (count : ℕ → ℕ → ℕ)
    (profile : ∀ᶠ j : ℕ in atTop, surfaceProfile D c a b v w L j
      (symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq)
      (count j)) :
    ∀ᶠ j : ℕ in atTop, ∃ V : Subgroup G, IsOpen (V : Set G) ∧ (∀ x : V, ∃ y : V, y^2 = x) ∧
    ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
      (B : LayerCoordinates p (Fin 4) A.Points),
      (dualFrame (LayerCoordinates.representation (Gal K) B).range F).range = V.map ι →
      ∀ h : ℕ, 0 < h → Nat.card (PrimaryTower A p h) = p^(count j h) := by
  let E := symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq
  obtain ⟨inj,ct,inside,near⟩ := chart
  filter_upwards [profile,eventually_ge_atTop (k+4*L),
    profile_open_subgroup (G := G) bch D c a b v w e f q L he hf hq hc] with j pr depth op
  obtain ⟨F',U,hF',_,mem,readout⟩ := pr
  have unique : F' = F := Units.ext (surface_operator_ext (fun X => (hF' X).trans (hF X).symm))
  subst F'
  have smallU : U ≤ ι.range := by
    intro g hg
    obtain ⟨_,⟨M,hM,rfl⟩,eq⟩ := (mem g).mp hg
    obtain ⟨N,hN,eN⟩ := scaled_chart_depth D c a b v w e f q L j k depth he hf hq F hF M hM
    obtain ⟨u,hu⟩ := inside N hN
    exact ⟨u,Units.ext (hu.symm.trans ((congrArg exp eN).trans eq))⟩
  have smallZ : ∀ g : (SurfaceEnd p)ˣ, (∃ x ∈ scalarLattice p j, exp x = g.val) → g ∈ ι.range := by
    rintro g ⟨x,hx,eq⟩
    obtain ⟨s,rfl⟩ := (scalar_mem j x).mp hx
    obtain ⟨N,hN,eN⟩ := scalar_chart_depth E F hF j k (by omega) s
    obtain ⟨u,hu⟩ := inside N hN
    exact ⟨u,Units.ext (hu.symm.trans ((congrArg exp eN).trans eq))⟩
  obtain ⟨V,vo,sq,lo,hi⟩ := op F hF ι inj ct (near _ (by omega)) U mem smallU smallZ
  refine ⟨V,vo,sq,?_⟩
  intro K _ _ A B eq
  apply readout K A B
  · rw [eq]
    exact lo
  · rw [eq]
    exact hi

end Q473Plus.Surface
