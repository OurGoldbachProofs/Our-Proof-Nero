import Q473Plus.Surface.SurfaceTotal

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem standard_compact (M : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (symp : standardDualGroup M) : CompactSpace M := by
  letI : CompactSpace (Matrix (Fin 4) (Fin 4) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin 4 → Fin 4 → ℤ_[p]))
  let S : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p] × ℤ_[p]) :=
    {z | ∀ X Y, standardPair ((z.1⁻¹).valᵀ *ᵥ X) ((z.1⁻¹).valᵀ *ᵥ Y) = z.2 * standardPair X Y}
  have eq : (M : Set _) = Prod.fst '' S := by
    ext g
    rw [SetLike.mem_coe,symp]
    constructor
    · rintro ⟨μ,h⟩
      exact ⟨(g,μ),h,rfl⟩
    · rintro ⟨⟨g,μ⟩,h,rfl⟩
      exact ⟨μ,h⟩
  apply isCompact_iff_compactSpace.mp
  rw [eq]
  apply IsClosed.isCompact
  apply isClosedMap_fst_of_compactSpace
  unfold S
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun X => isClosed_iInter fun Y => isClosed_eq ?_
    (continuous_snd.mul continuous_const)
  have c (v : Fin 4 → ℤ_[p]) : Continuous (fun z : Matrix.GeneralLinearGroup (Fin 4) ℤ_[p] × ℤ_[p] =>
      (z.1⁻¹).valᵀ *ᵥ v) :=
    (Units.continuous_coe_inv.comp continuous_fst).matrix_transpose.matrix_mulVec continuous_const
  have a (v : Fin 4 → ℤ_[p]) (i : Fin 4) := (continuous_apply i).comp (c v)
  exact (((a X 0).mul (a Y 2)).add ((a X 1).mul (a Y 3))).sub
    (((a Y 0).mul (a X 2)).add ((a Y 1).mul (a X 3)))

theorem surface_actual {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (C : LayerCoordinates p (Fin 4) A.Points)
    (M : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (symp : standardDualGroup M) (sub : (LayerCoordinates.representation (Gal K) C).range ≤ M)
    (op : IsOpen {g : M | g.val ∈ (LayerCoordinates.representation (Gal K) C).range})
    (analytic : Q473.ModelBridge.GeometricUniformisation) (bch : SurfaceBCH p)
    (hp : 5 ≤ p) (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ r : ℕ in atTop, ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)), ∀ h : ℕ, 0 < h →
        Nat.card (PrimaryTower B.variety p h) = p^(4*r*2^h-7*L+1+correction p L h) := by
  let ρ := LayerCoordinates.representation (Gal K) C
  have ct : Continuous ρ := LayerCoordinates.continuous_representation (Gal K) C
    (hgroup := inferInstanceAs (IsTopologicalGroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)))
    (fun x => A.point_stabilizer_isOpen x)
  have cr : Continuous ρ.rangeRestrict := ct.subtype_mk _
  letI := standard_compact M symp
  filter_upwards [surface_total C ρ.range M ρ.rangeRestrict cr ρ.rangeRestrict_surjective
    rfl symp sub op analytic bch hp L hL] with r hr
  obtain ⟨E,fin,h⟩ := hr
  letI : NumberField ↥E := NumberField.of_module_finite K E
  obtain ⟨B⟩ := exists_pullback_model A (baseSpecMap E)
  exact ⟨E,fin,inferInstance,B,h B⟩

end Q473Plus.Surface
