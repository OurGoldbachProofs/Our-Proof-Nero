import Q484.Curve.ModelStackedRows
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] fieldPointModule endTensorModule
variable {F L : Type} [Field F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F L] {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

private noncomputable def simpleFactorLimit (B : AbelianVariety F) :
    IsLimit (Fan.mk (f := fun _ : Σ _ : Unit, Fin 1 => B.variety)
      B.variety (fun _ => 𝟙 B.variety)) := by
  refine Fan.IsLimit.mk _ (fun s => s.proj ⟨(),0⟩) ?_ ?_
  · intro s j
    obtain ⟨⟨⟩,j⟩ := j
    have h : j = 0 := Subsingleton.elim _ _
    subst j
    exact Category.comp_id _
  · intro s f hf
    exact (Category.comp_id f).symm.trans (hf ⟨(),0⟩)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem model_simple_rows_joint [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    (m₀ n₀ : ℕ) (σ₀ : Type*) [Fintype σ₀]
    {D₀ M₀ : Type*} [DivisionRing D₀] [CharZero D₀] [Algebra ℚ D₀] [AddCommGroup M₀]
    [Module ℚ M₀] [Module D₀ M₀] [IsScalarTower ℚ D₀ M₀]
    (P : Basis (Fin m₀) D₀ M₀)
    (split₀ : (F ⊗[ℚ] D₀) ≃ₐ[F] (σ₀ → Matrix (Fin n₀) (Fin n₀) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L]
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom] [IsMonHom iso₀.inv]
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (rat : (ℚ ⊗[ℤ] B₀.points) ≃ₗ[ℚ] M₀)
    (R₀ : (ℚ ⊗[ℤ] fieldEndRing B₀ F) ≃ₐ[ℚ] D₀)
    (transport : ∀ (s : ℚ ⊗[ℤ] fieldEndRing B₀ F) (v : ℚ ⊗[ℤ] B₀.points),
      rat (s • v) = R₀ s • rat v)
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E) :
    let m := fun _ : Unit => m₀
    let n := fun _ : Unit => n₀
    let d := fun _ : Unit => g
    let e := fun _ : Unit => (1 : ℕ)
    let σ := fun _ : Unit => σ₀
    let A := fun _ : Unit => A₀
    let Bfac := fun _ : Unit => B₀
    let iso := fun _ : Unit => iso₀
    let D := fun _ : Unit => D₀
    let R := fun _ : Unit => R₀
    let split := fun _ : Unit => split₀
    let Cfac := fun _ : Unit => C₀
    let hgfac := fun _ : Unit => good₀
    let π := fun (_ : Unit) (_ : Fin 1) => 𝟙 A₀.variety
    ∃ (a : (Σ i, σ i) → ℕ)
      (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F)),
    (∀ (j : Σ i, σ i) (b : Fin (a j))
        (g : (Bfac j.1).variety ⟶ (Bfac j.1).variety) [IsMonHom g],
      (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩) *
        (A j.1).trivialExtension.coordinateMatrix (Cfac j.1)
          ((A j.1).trivial_goodParameters (Cfac j.1) (hgfac j.1))
          ((Cfac j.1).pull (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g))) =
      split j.1 ((1 : F) ⊗ₜ[ℚ] R j.1 (rationalTensor (fieldEndRing (Bfac j.1) F)
        (fieldEnd (Bfac j.1) F g))) j.2 * (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩)) ∧
    (∀ i, d i = ∑ s, n i * a ⟨i,s⟩) ∧
    (∀ i, finrank ℚ (D i) = Fintype.card (σ i) * n i ^ 2) ∧
    (g = ∑ i, e i * d i) ∧
    ∃ Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F),
      (∀ k i b l, Jbase (Pi.single k 1) i b l =
        (A₀.trivialExtension.coordinateMatrix C₀
          (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
            (MonObj.one_comp (X := fieldSource F) (π i b)))) l k) ∧
    AlgebraicIndependent F (fun z : Fin m₀ × Fin g =>
      modelRationalLog A₀ B₀ iso₀ rat log₀ (P z.1) z.2) ∧
    ∃ stack : ∀ j : Σ i, σ i, Matrix (Fin (m j.1 * n j.1)) (Fin (a j)) L,
      (∀ (j : Σ i, σ i) (u : Fin (m j.1)) (w : Fin (n j.1)),
        stack j (finProdFinEquiv (u,w)) =
          stackedFactorLog (M := fun _ : Unit => M₀) n d σ a T (fun i => modelRationalLog (A i) (Bfac i) (iso i) rat log₀)
            j (P u) w) ∧
      AlgebraicIndependent F (fun z : Σ j : Σ i, σ i, Fin (m j.1 * n j.1) × Fin (a j) =>
        stack z.1 z.2.1 z.2.2) ∧
      ∀ y : E, y ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))) ↔
        ∀ j b, stackedProjection n d e σ a T (extendJacobian d e Jbase trans) j b y ∈
          Submodule.span L (Set.range fun k : Fin (min (m j.1*n j.1) (a j)) =>
            stack j (Fin.castLE (min_le_left _ _) k)) := by
  classical
  letI : IsFinite (Over.Hom.left (𝟙 A₀.variety)) := by
      change IsFinite (𝟙 A₀.variety.left)
      infer_instance
  letI : Surjective (Over.Hom.left (𝟙 A₀.variety)) := by
      change Surjective (𝟙 A₀.variety.left)
      infer_instance
  letI : Etale (Over.Hom.left (𝟙 A₀.variety)) := by
      change Etale (𝟙 A₀.variety.left)
      infer_instance
  obtain ⟨a,T,hT,hd,hD,hg,J,hJ,logs,hl,joint,stack,hs,generic,rows⟩ := model_stacked_rows_joint (D := fun _ : Unit => D₀) (M := fun _ : Unit => M₀)
      (fun _ : Unit => m₀) (fun _ => n₀) (fun _ => g) (fun _ => 1) (fun _ => σ₀)
      (fun _ => P) (fun _ => split₀) A₀ C₀ p good₀ (fun _ => A₀) (fun _ => B₀) (fun _ => iso₀)
      (fun i j h => (h (Subsingleton.elim i j)).elim) ff polar main hdense (fun _ => C₀) (fun _ => good₀)
      B₀ iso₀ (fun _ => rat) (fun _ => R₀) (fun _ => transport)
      (fun _ _ => 𝟙 B₀.variety) log₀ norm₀ trans (fun _ _ => 𝟙 A₀.variety)
      A₀ (fun _ => 𝟙 A₀.variety) (simpleFactorLimit A₀) (𝟙 A₀.variety)
      (fun _ _ => Category.id_comp _) (fun _ _ => by rw [Category.id_comp, CategoryTheory.Functor.map_id]; exact (Category.comp_id iso₀.hom).symm)

  have heq : logs = fun _ : Unit => log₀ := by
    funext i
    exact (A₀.exists_unique_normalizedLog (L := L) p C₀ good₀).unique (hl i) norm₀
  subst logs
  refine ⟨a,T,hT,hd,hD,hg,J,hJ,?_,stack,hs,generic,rows⟩
  exact joint.comp (fun z : Fin m₀ × Fin g => (⟨(),z⟩ : Σ _ : Unit, Fin m₀ × Fin g))
    (fun x y h => congrArg (fun z : Σ _ : Unit, Fin m₀ × Fin g => z.2) h)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem model_simple_rows_basis [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    (m₀ n₀ : ℕ) (σ₀ : Type*) [Fintype σ₀]
    {D₀ M₀ : Type*} [DivisionRing D₀] [CharZero D₀] [Algebra ℚ D₀] [AddCommGroup M₀]
    [Module ℚ M₀] [Module D₀ M₀] [IsScalarTower ℚ D₀ M₀]
    (P : Basis (Fin m₀) D₀ M₀)
    (split₀ : (F ⊗[ℚ] D₀) ≃ₐ[F] (σ₀ → Matrix (Fin n₀) (Fin n₀) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L]
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom] [IsMonHom iso₀.inv]
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (rat : (ℚ ⊗[ℤ] B₀.points) ≃ₗ[ℚ] M₀)
    (R₀ : (ℚ ⊗[ℤ] fieldEndRing B₀ F) ≃ₐ[ℚ] D₀)
    (transport : ∀ (s : ℚ ⊗[ℤ] fieldEndRing B₀ F) (v : ℚ ⊗[ℤ] B₀.points),
      rat (s • v) = R₀ s • rat v)
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E) :
    let m := fun _ : Unit => m₀
    let n := fun _ : Unit => n₀
    let d := fun _ : Unit => g
    let e := fun _ : Unit => (1 : ℕ)
    let σ := fun _ : Unit => σ₀
    let A := fun _ : Unit => A₀
    let Bfac := fun _ : Unit => B₀
    let iso := fun _ : Unit => iso₀
    let D := fun _ : Unit => D₀
    let R := fun _ : Unit => R₀
    let split := fun _ : Unit => split₀
    let Cfac := fun _ : Unit => C₀
    let hgfac := fun _ : Unit => good₀
    let π := fun (_ : Unit) (_ : Fin 1) => 𝟙 A₀.variety
    ∃ (a : (Σ i, σ i) → ℕ)
      (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F)),
    (∀ (j : Σ i, σ i) (b : Fin (a j))
        (g : (Bfac j.1).variety ⟶ (Bfac j.1).variety) [IsMonHom g],
      (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩) *
        (A j.1).trivialExtension.coordinateMatrix (Cfac j.1)
          ((A j.1).trivial_goodParameters (Cfac j.1) (hgfac j.1))
          ((Cfac j.1).pull (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g))) =
      split j.1 ((1 : F) ⊗ₜ[ℚ] R j.1 (rationalTensor (fieldEndRing (Bfac j.1) F)
        (fieldEnd (Bfac j.1) F g))) j.2 * (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩)) ∧
    (∀ i, d i = ∑ s, n i * a ⟨i,s⟩) ∧
    (∀ i, finrank ℚ (D i) = Fintype.card (σ i) * n i ^ 2) ∧
    (g = ∑ i, e i * d i) ∧
    ∃ Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F),
      (∀ k i b l, Jbase (Pi.single k 1) i b l =
        (A₀.trivialExtension.coordinateMatrix C₀
          (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
            (MonObj.one_comp (X := fieldSource F) (π i b)))) l k) ∧
    ∃ stack : ∀ j : Σ i, σ i, Matrix (Fin (m j.1 * n j.1)) (Fin (a j)) L,
      (∀ (j : Σ i, σ i) (u : Fin (m j.1)) (w : Fin (n j.1)),
        stack j (finProdFinEquiv (u,w)) =
          stackedFactorLog (M := fun _ : Unit => M₀) n d σ a T (fun i => modelRationalLog (A i) (Bfac i) (iso i) rat log₀)
            j (P u) w) ∧
      AlgebraicIndependent F (fun z : Σ j : Σ i, σ i, Fin (m j.1 * n j.1) × Fin (a j) =>
        stack z.1 z.2.1 z.2.2) ∧
      ∀ y : E, y ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))) ↔
        ∀ j b, stackedProjection n d e σ a T (extendJacobian d e Jbase trans) j b y ∈
          Submodule.span L (Set.range fun k : Fin (min (m j.1*n j.1) (a j)) =>
            stack j (Fin.castLE (min_le_left _ _) k)) := by
  obtain ⟨a,T,hT,hd,hD,hg,J,hJ,_,stack,hs,generic,rows⟩ :=
    model_simple_rows_joint m₀ n₀ σ₀ P split₀ A₀ C₀ p good₀ B₀ iso₀ ff polar main hdense
      rat R₀ transport log₀ norm₀ trans
  exact ⟨a,T,hT,hd,hD,hg,J,hJ,stack,hs,generic,rows⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem model_simple_rows [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    (m₀ n₀ : ℕ) (σ₀ : Type*) [Fintype σ₀]
    {D₀ M₀ : Type*} [DivisionRing D₀] [CharZero D₀] [Algebra ℚ D₀] [AddCommGroup M₀]
    [Module ℚ M₀] [Module D₀ M₀] [IsScalarTower ℚ D₀ M₀]
    (P : Basis (Fin m₀) D₀ M₀)
    (split₀ : (F ⊗[ℚ] D₀) ≃ₐ[F] (σ₀ → Matrix (Fin n₀) (Fin n₀) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L]
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom] [IsMonHom iso₀.inv]
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (rat : (ℚ ⊗[ℤ] B₀.points) ≃ₗ[ℚ] M₀)
    (R₀ : (ℚ ⊗[ℤ] fieldEndRing B₀ F) ≃ₐ[ℚ] D₀)
    (transport : ∀ (s : ℚ ⊗[ℤ] fieldEndRing B₀ F) (v : ℚ ⊗[ℤ] B₀.points),
      rat (s • v) = R₀ s • rat v)
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E) :
    let m := fun _ : Unit => m₀
    let n := fun _ : Unit => n₀
    let d := fun _ : Unit => g
    let e := fun _ : Unit => (1 : ℕ)
    let σ := fun _ : Unit => σ₀
    let A := fun _ : Unit => A₀
    let Bfac := fun _ : Unit => B₀
    let iso := fun _ : Unit => iso₀
    let D := fun _ : Unit => D₀
    let R := fun _ : Unit => R₀
    let split := fun _ : Unit => split₀
    let Cfac := fun _ : Unit => C₀
    let hgfac := fun _ : Unit => good₀
    let π := fun (_ : Unit) (_ : Fin 1) => 𝟙 A₀.variety
    ∃ (a : (Σ i, σ i) → ℕ)
      (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F)),
    (∀ (j : Σ i, σ i) (b : Fin (a j))
        (g : (Bfac j.1).variety ⟶ (Bfac j.1).variety) [IsMonHom g],
      (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩) *
        (A j.1).trivialExtension.coordinateMatrix (Cfac j.1)
          ((A j.1).trivial_goodParameters (Cfac j.1) (hgfac j.1))
          ((Cfac j.1).pull (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g))) =
      split j.1 ((1 : F) ⊗ₜ[ℚ] R j.1 (rationalTensor (fieldEndRing (Bfac j.1) F)
        (fieldEnd (Bfac j.1) F g))) j.2 * (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩)) ∧
    (∀ i, d i = ∑ s, n i * a ⟨i,s⟩) ∧
    (∀ i, finrank ℚ (D i) = Fintype.card (σ i) * n i ^ 2) ∧
    (g = ∑ i, e i * d i) ∧
    ∃ Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F),
      (∀ k i b l, Jbase (Pi.single k 1) i b l =
        (A₀.trivialExtension.coordinateMatrix C₀
          (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
            (MonObj.one_comp (X := fieldSource F) (π i b)))) l k) ∧
    ∃ stack : ∀ j : Σ i, σ i, Matrix (Fin (m j.1 * n j.1)) (Fin (a j)) L,
      AlgebraicIndependent F (fun z : Σ j : Σ i, σ i, Fin (m j.1 * n j.1) × Fin (a j) =>
        stack z.1 z.2.1 z.2.2) ∧
      ∀ y : E, y ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))) ↔
        ∀ j b, stackedProjection n d e σ a T (extendJacobian d e Jbase trans) j b y ∈
          Submodule.span L (Set.range fun k : Fin (min (m j.1*n j.1) (a j)) =>
            stack j (Fin.castLE (min_le_left _ _) k)) := by
  obtain ⟨a,T,hT,hd,hD,hg,J,hJ,stack,_,generic,rows⟩ :=
    model_simple_rows_basis m₀ n₀ σ₀ P split₀ A₀ C₀ p good₀ B₀ iso₀ ff polar main hdense
      rat R₀ transport log₀ norm₀ trans
  exact ⟨a,T,hT,hd,hD,hg,J,hJ,stack,generic,rows⟩

end Q484.Curve
