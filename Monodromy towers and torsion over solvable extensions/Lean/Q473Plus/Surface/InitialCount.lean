import Q473Plus.Surface.InitialProfile
import Q473Plus.Surface.StandardCount
import Q473Plus.Surface.LocalProfile
import Q473Plus.Surface.PullbackImage
import Q473Plus.Surface.DualContinuous

namespace Q473Plus.Surface
open Filter Topology
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {A : AbelianVariety K} (C : LayerCoordinates p (Fin 4) A.Points)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (ρ : Gal K →* G) (action : G.subtype.comp ρ = LayerCoordinates.representation (Gal K) C)

include action in
theorem pullback_range (E : IntermediateField K (AlgebraicClosure K))
    (B : PullbackModel A (baseSpecMap E))
    (V : Subgroup G) (image : E.fixingSubgroup.map ρ = V) :
    (LayerCoordinates.representation (Gal ↥E)
      (transferred (B.geometricPoints (closureIso E)) C)).range = V.map G.subtype := by
  rw [pullback_image, ← image, ← action]
  ext g
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    exact ⟨ρ σ,⟨σ,hσ,rfl⟩,rfl⟩
  · rintro ⟨x,⟨σ,hσ,rfl⟩,rfl⟩
    exact ⟨σ,hσ,rfl⟩

open QuadraticAlgebra Q473Plus.Exact
include action in
set_option maxHeartbeats 2200000 in
theorem all_selected_count [CompactSpace G] (symp : standardDualGroup G)
    (analytic : Q473.ModelBridge.GeometricUniformisation) (bch : SurfaceBCH p)
    {q : ℕ} (hp : selectedPrime q p) (hq : 2 ≤ q) (a L : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ V : Subgroup G, IsOpen (V : Set G) ∧ (∀ x : V, ∃ y : V, y^2 = x) ∧
      ∀ (E : IntermediateField K (AlgebraicClosure K)) [NumberField ↥E]
        (B : PullbackModel A (baseSpecMap E)), E.fixingSubgroup.map ρ = V →
        ∀ h : ℕ, Nat.card (PrimaryTower B.variety p h) =
          p^(4*r*2^h-6*L+(if h ≡ a [MOD q] then L else 0)) := by
  obtain ⟨D,x,hD,H⟩ := selected_lattices hp hq
  let v := 1 + star (x^(2^a))
  have hv : IsUnit (v.re^2-D*v.im^2) := by
    simpa [v,norm_def,pow_two,mul_assoc] using (H a L (4*L) le_rfl).1
  have odd : 2 < p := lt_of_lt_of_le (by decide) hp.1
  have h₂ : IsUnit (2 : ℤ_[p]) := by
    simpa using (unit_number (p := p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) odd))
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp h₂
  obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp hv
  obtain ⟨f,hf⟩ := isUnit_iff_exists_inv.mp hD
  have ht : (p : ℤ_[p])^L ≠ 0 := pow_ne_zero L (NeZero.ne _)
  let E := symplecticBasis D ((p : ℤ_[p])^L) v.re v.im e f z ht he hf hz
  obtain ⟨F,hF⟩ := rational_frame ht E
  let count := fun r h : ℕ => 4*r*2^h-6*L+(if h ≡ a [MOD q] then L else 0)
  have first : x^(2^(0 : ℕ)) = x := by simp
  have profile := surface_profiles analytic bch D 1 v.re v.im L (one_dvd _)
    (fun i => (x^(2^i)).re) (fun i => (x^(2^i)).im) (one_dvd _)
    E count (fun r hr => by simpa only [first] using (H a L r hr).2.1)
    (fun r hr h _ => (H a L r hr).2.2 h)
  have idx : ∀ᶠ j : ℕ in atTop, ((surfaceProduct D ((p : ℤ_[p])^L) 1 x.re x.im v.re v.im).toAddSubgroup.map
        (fourScale p j)).relIndex (surfaceP D ((p : ℤ_[p])^L) v.re v.im).toAddSubgroup = p^(count j 0) := by
    filter_upwards [eventually_ge_atTop (4*L)] with j hj
    simpa only [pow_one,pow_zero,mul_one,count,v] using (H a L j hj).2.2 0
  filter_upwards [initial_profile G symp bch D 1 x.re x.im v.re v.im e f z L he hf hz
    (one_dvd _) F hF count idx (by simpa only [first] using profile)] with r hr
  obtain ⟨V,op,sq,index,readout⟩ := hr
  refine ⟨V,op,sq,?_⟩
  intro K' _ B image h
  let C' := transferred (B.geometricPoints (closureIso K')) C
  by_cases hh : h = 0
  · subst h
    apply surface_primary_of_index analytic B.variety C' 0
    rw [show (LayerCoordinates.representation (Gal ↥K') C').range = V.map G.subtype from
      pullback_range C G ρ action K' B V image]
    exact index
  exact readout ↥K' B.variety C' (pullback_dual_range C G ρ action K' B F V image) h (by omega)

end Q473Plus.Surface

