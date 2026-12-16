import Q484.Curve.SplitThresholdOrder
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] fieldPointModule endTensorModule
variable {F L : Type} [Field F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F L] {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem model_stacked_rows_joint [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    {I : Type} [Fintype I] (m n d e : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)]
    {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, Module (D i) (M i)]
    [∀ i, IsScalarTower ℚ (D i) (M i)]
    (P : ∀ i, Basis (Fin (m i)) (D i) (M i))
    (split : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L] [∀ j, CharZero (D j)]
    (A : I → AbelianVariety F)
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (Bfac : I → AbelianVariety k) (iso : ∀ j, (A j).variety ≅ ambientBase (Bfac j).variety F)
    [∀ j, IsMonHom (iso j).hom]
    [∀ j, IsMonHom (iso j).inv]
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (Cfac : ∀ j, (A j).parameters (Fin (d j))) (hgfac : ∀ j, (A j).goodParameters (Cfac j))

    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom]
    (rat : ∀ j, (ℚ ⊗[ℤ] (Bfac j).points) ≃ₗ[ℚ] M j)

    (R : ∀ j, (ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) ≃ₐ[ℚ] D j)
    (transport : ∀ j (s : ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) (v : ℚ ⊗[ℤ] (Bfac j).points),
      rat j (s • v) = R j s • rat j v)
    (πk : ∀ i, Fin (e i) → (B₀.variety ⟶ (Bfac i).variety)) [∀ i b, IsMonHom (πk i b)]
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety)) [∀ i b, IsMonHom (π i b)]
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (A j.1).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (A j.1).variety) ProdA.variety proj))
    (φ : A₀.variety ⟶ ProdA.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (sq : ∀ i b, π i b ≫ (iso i).hom =
      iso₀.hom ≫ (Over.pullback (fieldSpecMap k F)).map (πk i b))
    :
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
    ∃ (logs : ∀ i, (A i).points →+ (Fin (d i) → L)),
      (∀ i, (A i).normalizedLog p (Cfac i) (logs i)) ∧
    AlgebraicIndependent F (fun z : Σ i, Fin (m i) × Fin (d i) =>
      modelRationalLog (A z.1) (Bfac z.1) (iso z.1) (rat z.1) (logs z.1)
        (P z.1 z.2.1) z.2.2) ∧
    ∃ stack : ∀ j : Σ i, σ i, Matrix (Fin (m j.1 * n j.1)) (Fin (a j)) L,
      (∀ (j : Σ i, σ i) (u : Fin (m j.1)) (w : Fin (n j.1)),
        stack j (finProdFinEquiv (u,w)) =
          stackedFactorLog n d σ a T (fun i => modelRationalLog (A i) (Bfac i) (iso i) (rat i) (logs i))
            j (P j.1 u) w) ∧
      AlgebraicIndependent F (fun z : Σ j : Σ i, σ i, Fin (m j.1 * n j.1) × Fin (a j) =>
        stack z.1 z.2.1 z.2.2) ∧
      ∀ y : E, y ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))) ↔
        ∀ j b, stackedProjection n d e σ a T (extendJacobian d e Jbase trans) j b y ∈
          Submodule.span L (Set.range fun k : Fin (min (m j.1*n j.1) (a j)) =>
            stack j (Fin.castLE (min_le_left _ _) k)) := by
  classical
  choose a₀ T hT using fun i => fieldLieSplit (A i) (Bfac i) (iso i) (Cfac i) (hgfac i)
    (ff (A i)) (R i) (split i)
  let a := fun j : Σ i, σ i => a₀ j.1 j.2
  obtain ⟨Jbase,hchart⟩ := mixedJacobian A₀ A d e C₀ good₀ Cfac hgfac π ProdA proj hprod φ fac
  refine ⟨a,T,fun j => hT j.1 j.2,(fun i => splitThresholdDimension (a₀ i) (T i)),
    (fun i => splitThresholdAlgebra (split i)),splitThresholdTotal d e Jbase,Jbase,hchart,?_⟩
  let logfac := fun i => ((A i).exists_unique_normalizedLog (L := L) p (Cfac i) (hgfac i)).exists.choose
  have hl (i : I) : (A i).normalizedLog p (Cfac i) (logfac i) :=
    ((A i).exists_unique_normalizedLog (L := L) p (Cfac i) (hgfac i)).exists.choose_spec
  let localLog := fun i => modelRationalLog (A i) (Bfac i) (iso i) (rat i) (logfac i)
  have compat := fun i => modelRationalLog_compat (A i) (Bfac i) (iso i) (rat i) (logfac i)
  have equiv (j : Σ i, σ i) (r : D j.1) (x : M j.1) :
      stackedFactorLog n d σ a T localLog j (r • x) =
        stackedExtendWedderburn L (split j.1) ((1 : L) ⊗ₜ[ℚ] r) j.2 *
          stackedFactorLog n d σ a T localLog j x := by
    ext v b
    exact congrFun (projectedFieldEndLog (A j.1) (Bfac j.1) (iso j.1) (Cfac j.1)
      (hgfac j.1) p (logfac j.1) (hl j.1) (rat j.1) (R j.1) (transport j.1)
      (localLog j.1) (compat j.1) (split j.1) j.2
      (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩) (hT j.1 j.2 b) r x) v
  let rho (j : I) (g : (Bfac j).variety ⟶ (Bfac j).variety) [IsMonHom g] : D j :=
    R j (rationalTensor (fieldEndRing (Bfac j) F) (fieldEnd (Bfac j) F g))
  have rhoact (j : I) (g : (Bfac j).variety ⟶ (Bfac j).variety) [IsMonHom g] (x : (Bfac j).points) :
      rat j (rationalTensor (Bfac j).points (geomPointHom (Bfac j) (Bfac j) g x)) =
        rho j g • rat j (rationalTensor (Bfac j).points x) := by
    rw [fieldEndActs (Bfac j) F g x, transport]
  have rhof (j : I) (u v : (Bfac j).variety ⟶ (Bfac j).variety) [IsMonHom u] [IsMonHom v]
      (h : rho j u = rho j v) : u = v :=
    fieldEndFaithful (Bfac j) F (fieldEndDivisible (A j) (Bfac j) (iso j) (ff (A j)))
      u v ((R j).injective h)
  let incl := fun j => modelInclusion (A j) (Bfac j) (iso j)
  let ι₀ := modelInclusion A₀ B₀ iso₀
  let forward := mixedArrow B₀ Bfac e πk
  obtain ⟨backward,N,hN,hf,hb⟩ := mixedArrow_inverse A₀ A e B₀ Bfac iso₀ iso π πk sq ProdA proj hprod φ fac
  have hπ : ∀ x i b, mapPoints A₀ (A i) (π i b) (ι₀ x) = incl i (forward x i b) := by
    intro x i b

    apply Additive.toMul.injective
    exact modelInclusion_natural A₀ B₀ iso₀ (A i) (Bfac i) (iso i) (π i b) (πk i b) (sq i b) x
  have base := fun j => modelInclusion_apply (A j) (Bfac j) (iso j)
  letI : ∀ j, DistribMulAction (F ≃ₐ[k] F) (A j).points := fun j => modelAction (A j) (Bfac j) (iso j)
  have fixed (i : I) (x : (Bfac i).points) (σ : F ≃ₐ[k] F) : σ • incl i x = incl i x := by
    let b := modelPointEquiv (A i) (Bfac i) (iso i)
    change b.symm (σ • b (incl i x)) = incl i x
    apply b.injective
    rw [AddEquiv.apply_symm_apply]
    apply Additive.toMul.injective
    change galoisArrow σ ≫ (b (incl i x)).toMul = (b (incl i x)).toMul
    unfold b
    rw [base, ← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    exact Over.w (galoisArrow σ)
  have joint := integralFamilyLogs A m (F ≃ₐ[k] F) (modelOrthogonal A Bfac iso orth)
    (mixedModel_semilinear A Bfac iso) (mixedModel_orbit A Bfac iso)
    ff polar main p hdense Cfac hgfac logfac hl P localLog incl fixed rat
    (fun j => modelInclusion_injective (A j) (Bfac j) (iso j))
    (modelRep A Bfac iso rho)
    (modelAct A Bfac iso rho (fun j x => rat j (rationalTensor (Bfac j).points x)) incl base rhoact)
    (modelFaithful A Bfac iso rho rhof) compat
  let Jtan := extendJacobian d e Jbase trans
  have htrans := extendJacobian_apply d e Jbase trans (fun i b => A₀.trivialExtension.coordinateMatrix C₀
      (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
        (MonObj.one_comp (X := fieldSource F) (π i b)))) hchart
  let log := fun x => trans (log₀ (ι₀ x))
  have hproj (x : B₀.points) (i : I) (b : Fin (e i)) :
      Jtan (log x) i b = logfac i (incl i (forward x i b)) := by
    have h := A₀.normalizedLog_natural (A i) (π i b) C₀ good₀ (Cfac i) (hgfac i) p
      log₀ norm₀ (logfac i) (hl i) (ι₀ x)
    change logfac i (mapPoints A₀ (A i) (π i b) (ι₀ x)) = _ at h
    rw [hπ] at h
    funext k
    rw [h]
    exact htrans _ i b k
  let H : (ℚ ⊗[ℤ] B₀.points) ≃ₗ[ℚ] (∀ i, Fin (e i) → M i) :=
    (stackedRationalPoints e forward backward N hN hf hb).trans
      (LinearEquiv.piCongrRight fun i => LinearEquiv.piCongrRight fun _ => rat i)
  have natural (x : B₀.points) (i : I) (b : Fin (e i)) :
      Jtan (log x) i b = localLog i (H ((1 : ℚ) ⊗ₜ[ℤ] x) i b) := by
    rw [hproj,compat]
    rfl
  let q := stackedFactorLog n d σ a T localLog
  let stack (j : Σ i, σ i) : Matrix (Fin (m j.1 * n j.1)) (Fin (a j)) L :=
    Matrix.of fun w => q j (P j.1 (finProdFinEquiv.symm w).1) (finProdFinEquiv.symm w).2
  have hs' (j : Σ i, σ i) (u : Fin (m j.1)) (w : Fin (n j.1)) :
      stack j (finProdFinEquiv (u,w)) = q j (P j.1 u) w := by
    funext p
    simp only [stack,Matrix.of_apply,Equiv.symm_apply_apply]
  have generic := stackedBasisGeneric m n d σ a P localLog T stack q hs' (fun _ _ _ _ => rfl) joint
  refine ⟨logfac,hl,joint,stack,hs',generic,?_⟩
  exact stackedRowsWedderburn m n e σ P (fun i => stackedExtendWedderburn L (split i))
    (stackedIsogeny L e H) a (stackedProjection n d e σ a T Jtan)
    (stackedProjection_sep n d e σ a T Jtan) stack log
    (fun i c y => H ((1 : ℚ) ⊗ₜ[ℤ] y) i c) (stackedIsogeny_one L e H)
    q equiv hs' (stackedProjection_log n d e σ a T Jtan localLog H log natural)
    (fun j => splitThresholdReindex (m j.1 * n j.1) (a j)) generic

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem model_stacked_rows_basis [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    {I : Type} [Fintype I] (m n d e : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)]
    {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, Module (D i) (M i)]
    [∀ i, IsScalarTower ℚ (D i) (M i)]
    (P : ∀ i, Basis (Fin (m i)) (D i) (M i))
    (split : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L] [∀ j, CharZero (D j)]
    (A : I → AbelianVariety F)
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (Bfac : I → AbelianVariety k) (iso : ∀ j, (A j).variety ≅ ambientBase (Bfac j).variety F)
    [∀ j, IsMonHom (iso j).hom]
    [∀ j, IsMonHom (iso j).inv]
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (Cfac : ∀ j, (A j).parameters (Fin (d j))) (hgfac : ∀ j, (A j).goodParameters (Cfac j))

    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom]
    (rat : ∀ j, (ℚ ⊗[ℤ] (Bfac j).points) ≃ₗ[ℚ] M j)

    (R : ∀ j, (ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) ≃ₐ[ℚ] D j)
    (transport : ∀ j (s : ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) (v : ℚ ⊗[ℤ] (Bfac j).points),
      rat j (s • v) = R j s • rat j v)
    (πk : ∀ i, Fin (e i) → (B₀.variety ⟶ (Bfac i).variety)) [∀ i b, IsMonHom (πk i b)]
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety)) [∀ i b, IsMonHom (π i b)]
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (A j.1).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (A j.1).variety) ProdA.variety proj))
    (φ : A₀.variety ⟶ ProdA.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (sq : ∀ i b, π i b ≫ (iso i).hom =
      iso₀.hom ≫ (Over.pullback (fieldSpecMap k F)).map (πk i b))
    :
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
    ∃ (logs : ∀ i, (A i).points →+ (Fin (d i) → L)),
      (∀ i, (A i).normalizedLog p (Cfac i) (logs i)) ∧
    ∃ stack : ∀ j : Σ i, σ i, Matrix (Fin (m j.1 * n j.1)) (Fin (a j)) L,
      (∀ (j : Σ i, σ i) (u : Fin (m j.1)) (w : Fin (n j.1)),
        stack j (finProdFinEquiv (u,w)) =
          stackedFactorLog n d σ a T (fun i => modelRationalLog (A i) (Bfac i) (iso i) (rat i) (logs i))
            j (P j.1 u) w) ∧
      AlgebraicIndependent F (fun z : Σ j : Σ i, σ i, Fin (m j.1 * n j.1) × Fin (a j) =>
        stack z.1 z.2.1 z.2.2) ∧
      ∀ y : E, y ∈ Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))) ↔
        ∀ j b, stackedProjection n d e σ a T (extendJacobian d e Jbase trans) j b y ∈
          Submodule.span L (Set.range fun k : Fin (min (m j.1*n j.1) (a j)) =>
            stack j (Fin.castLE (min_le_left _ _) k)) := by
  obtain ⟨a,T,hT,hd,hD,hg,Jbase,hchart,logs,hl,_,stack,hs,generic,rows⟩ :=
    model_stacked_rows_joint m n d e σ P split A₀ C₀ p good₀ A Bfac iso orth ff polar main hdense
      Cfac hgfac B₀ iso₀ rat R transport πk log₀ norm₀ trans π ProdA proj hprod φ fac sq
  exact ⟨a,T,hT,hd,hD,hg,Jbase,hchart,logs,hl,stack,hs,generic,rows⟩

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem model_stacked_rows [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    {I : Type} [Fintype I] (m n d e : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)]
    {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, Module (D i) (M i)]
    [∀ i, IsScalarTower ℚ (D i) (M i)]
    (P : ∀ i, Basis (Fin (m i)) (D i) (M i))
    (split : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L] [∀ j, CharZero (D j)]
    (A : I → AbelianVariety F)
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (Bfac : I → AbelianVariety k) (iso : ∀ j, (A j).variety ≅ ambientBase (Bfac j).variety F)
    [∀ j, IsMonHom (iso j).hom]
    [∀ j, IsMonHom (iso j).inv]
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (Cfac : ∀ j, (A j).parameters (Fin (d j))) (hgfac : ∀ j, (A j).goodParameters (Cfac j))

    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom]
    (rat : ∀ j, (ℚ ⊗[ℤ] (Bfac j).points) ≃ₗ[ℚ] M j)

    (R : ∀ j, (ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) ≃ₐ[ℚ] D j)
    (transport : ∀ j (s : ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) (v : ℚ ⊗[ℤ] (Bfac j).points),
      rat j (s • v) = R j s • rat j v)
    (πk : ∀ i, Fin (e i) → (B₀.variety ⟶ (Bfac i).variety)) [∀ i b, IsMonHom (πk i b)]
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety)) [∀ i b, IsMonHom (π i b)]
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (A j.1).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (A j.1).variety) ProdA.variety proj))
    (φ : A₀.variety ⟶ ProdA.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (sq : ∀ i b, π i b ≫ (iso i).hom =
      iso₀.hom ≫ (Over.pullback (fieldSpecMap k F)).map (πk i b))
    :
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
  obtain ⟨a,T,hT,hd,hD,hg,Jbase,hchart,_,_,stack,_,generic,rows⟩ :=
    model_stacked_rows_basis m n d e σ P split A₀ C₀ p good₀ A Bfac iso orth ff polar main hdense
      Cfac hgfac B₀ iso₀ rat R transport πk log₀ norm₀ trans π ProdA proj hprod φ fac sq
  exact ⟨a,T,hT,hd,hD,hg,Jbase,hchart,stack,generic,rows⟩

end Q484.Curve
