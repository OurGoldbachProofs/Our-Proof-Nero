import Q484.Projection.ProjectiveChartRatio
import Q484.Projection.RatioOpen
import Q484.Projection.ProjectiveChartTransition

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.AddFibre
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {ι K : Type} [Field K] {T W : Scheme.{0}} (f : T ⟶ space ι K)

def ratioAt (i : ι) (hi : ⊤ ≤ f ⁻¹ᵁ U K i) (k : ι) : Γ(T, ⊤) :=
  f.appLE (U K i) ⊤ hi (sectionEquiv K i (ratio K i k))

theorem ratioAt_diag (i : ι) (hi : ⊤ ≤ f ⁻¹ᵁ U K i) :
    ratioAt f i hi i = 1 := by
  unfold ratioAt
  rw [ratio_diag, map_one, map_one]

theorem ratioAt_comp (i : ι) (hi : ⊤ ≤ f ⁻¹ᵁ U K i) (k : ι) (g : W ⟶ T)
    (hgi : ⊤ ≤ (g ≫ f) ⁻¹ᵁ U K i) :
    g.appTop (ratioAt f i hi k) = ratioAt (g ≫ f) i hgi k := by
  have he := Scheme.Hom.appLE_comp_appLE g f (U K i) ⊤ ⊤ hi le_rfl
  have happ : g.appLE ⊤ ⊤ le_rfl = g.appTop := Scheme.Hom.appLE_eq_app g (U := ⊤)
  rw [happ] at he
  exact ConcreteCategory.congr_hom he (sectionEquiv K i (ratio K i k))

private theorem restrict_app {X : Scheme.{0}} (y : T ⟶ X)
    {V D : X.Opens} (h : V ≤ D) (s : Γ(X, D)) (hv : ⊤ ≤ y ⁻¹ᵁ V) :
    y.appLE V ⊤ hv (X.presheaf.map (homOfLE h).op s) =
      y.appLE D ⊤ (by intro z ht; exact h (hv ht)) s :=
  ConcreteCategory.congr_hom (y.map_appLE hv (homOfLE h).op) s

theorem ratioAt_transition (i j : ι) (hi : ⊤ ≤ f ⁻¹ᵁ U K i)
    (hj : ⊤ ≤ f ⁻¹ᵁ U K j) (k : ι) :
    ratioAt f i hi k = ratioAt f i hi j * ratioAt f j hj k := by
  have ho : ⊤ ≤ f ⁻¹ᵁ overlap K i j := by
    rw [overlap_eq]
    intro z ht
    exact ⟨hi ht, hj ht⟩
  have h := congrArg (fun s : Γ(space ι K, overlap K i j) =>
    f.appLE (overlap K i j) ⊤ ho s) (ratio_transition K i j k)
  dsimp only at h
  rw [map_mul] at h
  unfold ratioRes at h
  rw [restrict_app, restrict_app, restrict_app] at h
  exact h

theorem ratioAt_cross (i j : ι) (hi : ⊤ ≤ f ⁻¹ᵁ U K i)
    (hj : ⊤ ≤ f ⁻¹ᵁ U K j) (k l : ι) :
    ratioAt f i hi k * ratioAt f j hj l - ratioAt f i hi l * ratioAt f j hj k = 0 := by
  rw [ratioAt_transition f i j hi hj k, ratioAt_transition f i j hi hj l]
  exact sub_eq_zero.mpr (mul_right_comm _ _ _)

theorem ratioAt_cross_eq (f' : T ⟶ space ι K) (he : f = f') (i j : ι)
    (hi : ⊤ ≤ f ⁻¹ᵁ U K i) (hj : ⊤ ≤ f' ⁻¹ᵁ U K j) (k l : ι) :
    ratioAt f i hi k * ratioAt f' j hj l - ratioAt f i hi l * ratioAt f' j hj k = 0 := by
  subst f'
  exact ratioAt_cross f i j hi hj k l

end
end Q484.AddFibre
