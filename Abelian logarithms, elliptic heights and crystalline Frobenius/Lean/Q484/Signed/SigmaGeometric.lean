import Q484.Signed.SigmaKahlerKernel
import Q484.Signed.SigmaGlobalExpression
import Q484.Signed.SigmaDenFiniteField
import Q484.Signed.SigmaKahlerIndependent
import Q484.Signed.SigmaCoordinateDedekind

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3000000 in
theorem sigma_isogeny_geometric
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    {U A : Type u} [Field U] [Algebra K U] [Field A] [Algebra K A]
    [Algebra A U] [IsScalarTower K A U]
    (F : E.toAffine.Point → U →ₐ[K] LaurentSeries K)
    (F' : E'.toAffine.Point → A →ₐ[K] LaurentSeries K)
    (x y : U) (x' : A) (l : Kˣ)
    (source target : PowerSeries K)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (hsource : SigmaFormalChart E source) (htarget : SigmaFormalChart E' target)
    (ox : (F 0 x).order = -2) (oy : (F 0 y).order = -3)
    (src : y^2 + algebraMap K U E.a₁*x*y + algebraMap K U E.a₃*y =
      x^3 + algebraMap K U E.a₂*x^2 + algebraMap K U E.a₄*x + algebraMap K U E.a₆)
    (gen : IntermediateField.adjoin K ({x,y} : Set U) = ⊤)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F 0 x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * source))
    (hx' : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F' 0 x' =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * target))
    (charts : ∀ a b : K, ∀ h : E.toAffine.Nonsingular a b,
      traceExpansion (F (Point.some a b h) x) a ∧ traceExpansion (F (Point.some a b h) y) b)
    (charts' : ∀ a b : K, ∀ h : E'.toAffine.Nonsingular a b,
      traceExpansion (F' (Point.some a b h) x') a)
    (pull : ∀ P, F P (algebraMap A U x') = sigmaLaurentScale l (F' (f P) x'))
    (ω : KaehlerDifferential K U) (ω' : KaehlerDifferential K A) (δ : Derivation K U U)
    (hδ : ∀ a : U, D K U a = δ a • ω)
    (dx : δ x = 2*y) (dy : δ y = 3*x^2 + 2*algebraMap K U E.a₂*x + algebraMap K U E.a₄)
    (hω : KaehlerDifferential.map K K A U ω' = (l : K) • ω)
    (hder : ∀ q (z : U) (j : ℤ), (F q (δ z)).coeff (j-1) = (j : K) * (F q z).coeff j)
    (hmap : ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, hsource.atPoint z P →
      htarget.atPoint ((l : K) * z) (f P)) :
    let μ := -(sigmaKernelConstant f.ker (l : K) source target / (2*(l : K)))
    formsRestrict K A U (sigmaDifferentialClass ω' x') =
      ((Fintype.card f.ker : K) / (l : K)) • sigmaDifferentialClass ω x + μ • sigmaDifferentialClass ω 1 ∧
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, hsource.atPoint z P →
      ∃ Q : E'.toAffine.Point, Q = f P ∧ htarget.atPoint ((l : K) * z) Q ∧ ∃ S s : K,
      SeriesValue ((l : K) * z) (bernardiSeries target) S ∧ SeriesValue z (bernardiSeries source) s ∧
      ‖S - (l : K) * z‖ < ‖(l : K) * z‖ ∧ ‖s - z‖ < ‖z‖ ∧
      S ^ 2 = ((l : K) ^ 2 * ∏ T ∈ (Finset.univ : Finset f.ker).erase 0,
        (sigmaPointX P - sigmaPointX (T : E.toAffine.Point))) * s ^ (2 * Fintype.card f.ker) *
        NormedSpace.exp (-(l : K) * μ * z ^ 2) ∧
      ‖NormedSpace.exp (-(l : K) * μ * z ^ 2) - 1‖ < 1 := by
  classical
  obtain ⟨hD,hR⟩ := sigma_coordinate_dedekind E.toAffine (F 0) x y ox src
  letI := sigma_adjoin_fraction gen
  obtain ⟨e,ex,_⟩ := sigma_coordinate_equiv E.toAffine (F 0) x y ox src
  let j := (Algebra.adjoin K ({x,y} : Set U)).val.comp e.toAlgHom
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  let k : E.toAffine.FunctionField →ₐ[K] U := IsFractionRing.liftAlgHom (g := j) hj
  have hk (a : E.toAffine.CoordinateRing) :
      k (algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField a) = j a :=
    IsFractionRing.lift_algebraMap (K := E.toAffine.FunctionField) (g := j.toRingHom) hj a
  have hox : (((F 0).comp k) (algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (AdjoinRoot.of E.toAffine.polynomial Polynomial.X))).order = -2 := by
    rw [AlgHom.comp_apply, hk, show j (AdjoinRoot.of E.toAffine.polynomial Polynomial.X) = x from ex, ox]
  obtain ⟨s,t,hu,hs,hs₀,ht,ht₀,ho⟩ := sigma_kernel_order f ((F 0).comp k) hox l l.ne_zero
  let a := fun T : f.ker => sigmaPointX (T : E.toAffine.Point)
  let den := algebraMap K U (l : K) ^ 2 *
    ∏ T ∈ (Finset.univ : Finset f.ker).erase 0, (x - algebraMap K U (a T))
  let N := sigmaNumerator (Finset.univ.erase 0) (l : K) a source
  let L := -C ((2 * Fintype.card f.ker - 2 : ℕ) : K) + X * (derivative N * N⁻¹)
  have hn : den ≠ 0 := by
    have h := sigma_den_origin (F 0) x den l a source N hx rfl rfl
    intro hz
    rw [hz,map_zero,mul_zero] at h
    have hn : N = 0 := IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
      (h.symm.trans (map_zero _).symm)
    have he : constantCoeff N ≠ 0 := by simp [N,sigmaNumerator,l.ne_zero]
    exact he (by rw [hn,map_zero])
  obtain ⟨r,hr,hz,hfin⟩ := sigma_global_expression f F F' x (algebraMap A U x') den x' δ l
    source target N L hx hx' charts' (fun i j h => (charts i j h).1) pull hder rfl rfl rfl
    (fun P hP' => sigma_den_finite_field f.ker h1 h3 F x y den δ l l.ne_zero charts dx dy rfl P hP' (hder P))
  refine sigma_function_disc_of_kernel f.ker (sigmaOriginOrder ((F 0).comp k))
    s t _ hu hs hs₀ ht ht₀ (sigmaLocalExpansion F r) ?_ p
    (sigmaLocalExpansion F) (sigmaDoubleConstant F) F x y ox oy src charts
    (fun z => z.val) (sigmaDoublePoles_injective F) (fun _ => rfl)
    (sigmaLocalExpansion_spec F) r rfl ω ω' x' δ hδ (Units.mk0 den hn) hω hder hr
    h1 h3 h1' h3' hsource htarget (N := N) (L := L) rfl l.ne_zero rfl hz f hmap
  intro P hP'
  obtain ⟨u,M,vf,vi,hc,hm,he⟩ := hfin P hP'
  refine ⟨2*(if P ∈ f.ker then 1 else 0),0,u,M,_,X^2*vi,vf,vi,hc,?_,?_,rfl,?_,he⟩
  · rw [ho P hP']
    split <;> norm_num
  · have hone : derivative (1 : PowerSeries K) = 0 := by simp
    simpa [hone] using hm
  · simp [hP']
end Q484.Signed
