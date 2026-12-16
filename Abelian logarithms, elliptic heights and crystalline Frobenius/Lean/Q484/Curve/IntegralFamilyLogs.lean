import Q484.Curve.MultiFactorFamily
import Q484.Curve.RationalBasisLogs
import Q484.Curve.MixedContinuity
import Q484.Curve.MultiFactorOrbit

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open Module
open scoped TensorProduct Classical CategoryTheory.MonObj
noncomputable section
variable {K J : Type} [Field K] [Fintype J] (A : J → AbelianVariety K)
    (r : J → ℕ)

variable (G : Type*) [Group G] [∀ j, DistribMulAction G (A j).points]

set_option maxHeartbeats 1800000 in
theorem integralFamilyLogs [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (ho : fixedOrthogonalFactors A G)

    (cont : ∀ σ : G, ∃ (baseMap τ : Spec (.of K) ⟶ Spec (.of K)), baseMap ≫ τ = 𝟙 _ ∧
      ∃ f : ∀ j, (A j).variety.left ⟶ (A j).variety.left,
      (∀ j, f j ≫ (A j).variety.hom = (A j).variety.hom ≫ τ) ∧
      ∀ j (x : (A j).points), (σ • x).toMul.left = baseMap ≫ x.toMul.left ≫ f j)
    (orbit : ∀ i j (f : (A i).variety ⟶ (A j).variety) [IsMonHom f],
      (Set.range (fun σ : G => conjugateAdd σ (mapPoints (A i) (A j) f))).Finite ∧
      ∀ σ : G, ∃ (g : (A i).variety ⟶ (A j).variety) (_ : IsMonHom g),
        mapPoints (A i) (A j) g = conjugateAdd σ (mapPoints (A i) (A j) f))
    (ff : ∀ P : AbelianVariety K, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety K) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety K) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (p : ℕ) [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra K L] [NormedAlgebra ℚ_[p] L] (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {d : J → ℕ} (C : ∀ j, (A j).parameters (Fin (d j))) (hg : ∀ j, (A j).goodParameters (C j))
    (log : ∀ j, (A j).points →+ (Fin (d j) → L)) (hl : ∀ j, (A j).normalizedLog p (C j) (log j))
    {D V : J → Type*} [∀ j, DivisionRing (D j)] [∀ j, CharZero (D j)]
    [∀ j, AddCommGroup (V j)] [∀ j, Module (D j) (V j)]
    [∀ j, Module ℚ (V j)] {B : J → Type*} [∀ j, AddCommGroup (B j)]
    (P : ∀ j, Basis (Fin (r j)) (D j) (V j))
    (localLog : ∀ j, V j →+ (Fin (d j) → L))
    (incl : ∀ j, B j →+ (A j).points) (fixed : ∀ j b (σ : G), σ • incl j b = incl j b)
    (e : ∀ j, (ℚ ⊗[ℤ] B j) ≃ₗ[ℚ] V j)
    (inj : ∀ j, Function.Injective (incl j))
    (c : ∀ j (f : (A j).variety ⟶ (A j).variety) [IsMonHom f],
      (∀ (σ : G) t, geomPointHom (A j) (A j) f (σ • t) = σ • geomPointHom (A j) (A j) f t) → D j)
    (act : ∀ j (f : (A j).variety ⟶ (A j).variety) [IsMonHom f]
      (he : ∀ (σ : G) t, geomPointHom (A j) (A j) f (σ • t) = σ • geomPointHom (A j) (A j) f t)
      (z : B j), ∃ w : B j,
      incl j w = geomPointHom (A j) (A j) f (incl j z) ∧
      e j (rationalTensor (B j) w) = c j f he • e j (rationalTensor (B j) z))
    (faithful : ∀ j (f g : (A j).variety ⟶ (A j).variety) [IsMonHom f] [IsMonHom g],
      ∀ (ef : ∀ (σ : G) t, geomPointHom (A j) (A j) f (σ • t) = σ • geomPointHom (A j) (A j) f t)
        (eg : ∀ (σ : G) t, geomPointHom (A j) (A j) g (σ • t) = σ • geomPointHom (A j) (A j) g t),
      c j f ef = c j g eg → geomPointHom (A j) (A j) f = geomPointHom (A j) (A j) g)
    (compat : ∀ j b, log j (incl j b) = localLog j (e j (rationalTensor (B j) b))) :
    AlgebraicIndependent K (fun s : Σ j, Fin (r j) × Fin (d j) =>
      localLog s.1 (P s.1 s.2.1) s.2.2) := by
  choose n hn y hy using fun j i => rationalBasisRepresentatives (e j) (P j i)
  let v := fun j => (e j).toLinearMap.toAddMonoidHom.comp (rationalTensor (B j))
  have hv : ∀ j i, v j (y j i) = n j i • P j i := hy
  have hi (j) : LinearIndependent (D j) (fun i => v j (y j i)) := by
    let u : Fin (r j) → (D j)ˣ := fun i => Units.mk0 (n j i : D j) (Int.cast_ne_zero.mpr (hn j i))
    have eq : (fun i => v j (y j i)) = u • (P j : Fin (r j) → V j) := by
      funext i
      change v j (y j i) = (n j i : D j) • P j i
      rw [hv, Int.cast_smul_eq_zsmul]
    rw [eq]
    exact (P j).linearIndependent.units_smul u
  let x := fun j i => incl j (y j i)
  have indep : fixedIndependentEndRows A r x G := by
    intro j f g hf hg ef eg a ha he i
    choose u hu eu using fun k => act j (f k) (ef k) (y j k)
    choose w hw ew using fun k => act j (g k) (eg k) (y j k)
    have heq : a • (∑ k, u k) = a • (∑ k, w k) := by
      apply inj j
      simp only [map_nsmul,map_sum,hu,hw,Finset.smul_sum]
      simpa only [x,map_nsmul] using he
    have h := congrArg (v j) heq
    have eu' : ∀ k, v j (u k) = c j (f k) (ef k) • v j (y j k) := eu
    have ew' : ∀ k, v j (w k) = c j (g k) (eg k) • v j (y j k) := ew
    simp only [map_nsmul,map_sum,eu',ew'] at h
    have hz : a • (∑ k, (c j (f k) (ef k) - c j (g k) (eg k)) • v j (y j k)) = 0 := by
      rw [show (∑ k, (c j (f k) (ef k) - c j (g k) (eg k)) • v j (y j k)) =
        (∑ k, c j (f k) (ef k) • v j (y j k)) - ∑ k, c j (g k) (eg k) • v j (y j k)
        by simp only [sub_smul, Finset.sum_sub_distrib], smul_sub, h, sub_self]
    have eq := independent_row_of_multiple (hi j)
      (c := fun k => c j (f k) (ef k) - c j (g k) (eg k)) ha hz
    exact faithful j (f i) (g i) (ef i) (eg i) (sub_eq_zero.mp (congrFun eq i))
  have joint := multiFactorFamilyLogs A r x G ho indep (fun j i => fixed j (y j i))
    cont orbit ff polar main p hd C hg log hl
  refine independentClearIntegers _ _ (fun s => n s.1 s.2.1) (fun s => hn _ _) ?_ joint
  intro s
  unfold x
  rw [compat,hy,map_zsmul]
  rfl

end
end Q484.Curve

