import Q484.Curve.ModelStackedRows
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped Classical CategoryTheory.MonObj
noncomputable section
variable {K J : Type} [Field K] [Fintype J] (A : J → AbelianVariety K)
    (r : J → ℕ) (x : ∀ j, Fin (r j) → (A j).points)

variable (G : Type*) [Group G] [∀ j, DistribMulAction G (A j).points]
attribute [local instance] schemePointZariski
set_option maxHeartbeats 1800000 in
theorem familyDenseTuple [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (ho : fixedOrthogonalFactors A G) (hi : fixedIndependentEndRows A r x G)
    (fixed : ∀ j i (σ : G), σ • x j i = x j i)
    (cont : ∀ σ : G, ∃ (baseIn τ : Spec (.of K) ⟶ Spec (.of K)), baseIn ≫ τ = 𝟙 _ ∧
      ∃ f : ∀ j, (A j).variety.left ⟶ (A j).variety.left,
      (∀ j, f j ≫ (A j).variety.hom = (A j).variety.hom ≫ τ) ∧
      ∀ j (x : (A j).points), (σ • x).toMul.left = baseIn ≫ x.toMul.left ≫ f j)
    (orbit : ∀ i j (f : (A i).variety ⟶ (A j).variety) [IsMonHom f],
      (Set.range (fun σ : G => conjugateAdd σ (mapPoints (A i) (A j) f))).Finite ∧
      ∀ σ : G, ∃ (g : (A i).variety ⟶ (A j).variety) (_ : IsMonHom g),
        mapPoints (A i) (A j) g = conjugateAdd σ (mapPoints (A i) (A j) f))
    (ff : ∀ P : AbelianVariety K, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety K) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety K) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    : ∃ (P : AbelianVariety K) (π : ∀ s : Σ j, Fin (r j), P.variety ⟶ (A s.1).variety),
      ∃ _ : ∀ s, IsMonHom (π s),
      Nonempty (IsLimit (Fan.mk (f := fun s : Σ j, Fin (r j) => (A s.1).variety) P.variety π)) ∧
      ∃ z : P.points, (∀ s, z.toMul ≫ π s = (x s.1 s.2).toMul) ∧ P.cyclicDense z := by
  let B := fun s : Σ j, Fin (r j) => A s.1
  obtain ⟨P,π,hπ,⟨h⟩⟩ := existsAbelianFamily B
  letI := mixedAction B P π h G
  have hp (σ : G) (t : P.points) (s : Σ j, Fin (r j)) :
      geomPointHom P (B s) (π s) (σ • t) = σ • geomPointHom P (B s) (π s) t :=
    congrArg Additive.ofMul (mixedAction_proj B P π h G σ t s)
  have hc (σ : G) : Continuous (fun t : P.points => σ • t) := by
    obtain ⟨baseIn,τ,hi',f,hf,act⟩ := cont σ
    exact mixedAction_continuous B P π h G σ baseIn τ hi' (fun s => f s.1)
      (fun s => hf s.1) (fun s => act s.1)
  let z : P.points := Additive.ofMul (Fan.IsLimit.lift h (fun s => (x s.1 s.2).toMul))
  have hz : ∀ s, z.toMul ≫ π s = (x s.1 s.2).toMul :=
    fun s => Fan.IsLimit.fac h (fun t => (x t.1 t.2).toMul) s
  have hf : ∀ σ : G, σ • z = z := by
    intro σ
    apply (mixedPointEquiv B P π h).injective
    funext s
    have eq : geomPointHom P (A s.1) (π s) z = x s.1 s.2 := congrArg Additive.ofMul (hz s)
    exact (hp σ z s).trans ((congrArg (fun t : (A s.1).points => σ • t) eq).trans
      ((fixed s.1 s.2 σ).trans eq.symm))
  have hdense := cyclicDense_of_fixed_separation P z G hf hc (mixedOrbit B P π h G hp (fun s t => orbit s.1 t.1)) (ff P) (polar P)
    (mixedFixedSeparation A r x G ho hi P π h hp z hz)
  exact ⟨P,π,hπ,⟨h⟩,z,hz,hdense⟩

open Module
open scoped TensorProduct
attribute [local instance] fieldPointModule endTensorModule
set_option maxHeartbeats 3000000

theorem familyDenseIndependent [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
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
    {D V : J → Type*} [∀ j, DivisionRing (D j)] [∀ j, CharZero (D j)]
    [∀ j, AddCommGroup (V j)] [∀ j, Module (D j) (V j)]
    [∀ j, Module ℚ (V j)] {B : J → Type*} [∀ j, AddCommGroup (B j)]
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
    (y : ∀ j, Fin (r j) → B j)
    (hi : ∀ j, LinearIndependent (D j) (fun i => e j (rationalTensor (B j) (y j i)))) :
    ∃ (P : AbelianVariety K) (π : ∀ s : Σ j, Fin (r j), P.variety ⟶ (A s.1).variety),
      ∃ _ : ∀ s, IsMonHom (π s),
      Nonempty (IsLimit (Fan.mk (f := fun s : Σ j, Fin (r j) => (A s.1).variety) P.variety π)) ∧
      ∃ z : P.points, (∀ s, z.toMul ≫ π s = (incl s.1 (y s.1 s.2)).toMul) ∧ P.cyclicDense z := by
  let v := fun j => (e j).toLinearMap.toAddMonoidHom.comp (rationalTensor (B j))
  change ∀ j, LinearIndependent (D j) (fun i => v j (y j i)) at hi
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
  exact familyDenseTuple A r x G ho indep (fun j i => fixed j (y j i)) cont orbit ff polar

theorem modelBasisDense {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] {k : Type} [Field k] [CharZero k] [Algebra k F]
    [Algebra.IsAlgebraic k F] [Countable F] {m₀ : ℕ}
    {D₀ M₀ : Type*} [DivisionRing D₀] [Algebra ℚ D₀] [CharZero D₀]
    [AddCommGroup M₀] [Module ℚ M₀] [Module D₀ M₀]
    (A₀ : AbelianVariety F) (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom] [IsMonHom iso₀.inv]
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (rat₀ : (ℚ ⊗[ℤ] B₀.points) ≃ₗ[ℚ] M₀)
    (R₀ : (ℚ ⊗[ℤ] fieldEndRing B₀ F) ≃ₐ[ℚ] D₀)
    (transport : ∀ (s : ℚ ⊗[ℤ] fieldEndRing B₀ F) (v : ℚ ⊗[ℤ] B₀.points),
      rat₀ (s • v) = R₀ s • rat₀ v)
    (v : Fin m₀ → B₀.points)
    (hi : LinearIndependent D₀ (fun i => rat₀ (rationalTensor B₀.points (v i)))) :
    ∃ (P : AbelianVariety F) (π : Fin m₀ → (P.variety ⟶ A₀.variety)),
      ∃ _ : ∀ i, IsMonHom (π i),
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin m₀ => A₀.variety) P.variety π)) ∧
      ∃ z : P.points, (∀ i, z.toMul ≫ π i = (modelInclusion A₀ B₀ iso₀ (v i)).toMul) ∧ P.cyclicDense z := by
  let A := fun _ : Unit => A₀
  let Bfac := fun _ : Unit => B₀
  let iso := fun _ : Unit => iso₀
  let D := fun _ : Unit => D₀
  let rat := fun _ : Unit => rat₀
  let R := fun _ : Unit => R₀
  let rho (j : Unit) (g : (Bfac j).variety ⟶ (Bfac j).variety) [IsMonHom g] : D j :=
    R j (rationalTensor (fieldEndRing (Bfac j) F) (fieldEnd (Bfac j) F g))
  have rhoact (j : Unit) (g : (Bfac j).variety ⟶ (Bfac j).variety) [IsMonHom g] (x : (Bfac j).points) :
      rat j (rationalTensor (Bfac j).points (geomPointHom (Bfac j) (Bfac j) g x)) =
        rho j g • rat j (rationalTensor (Bfac j).points x) := by
    rw [fieldEndActs (Bfac j) F g x]; exact transport _ _
  have rhof (j : Unit) (u v : (Bfac j).variety ⟶ (Bfac j).variety) [IsMonHom u] [IsMonHom v]
      (h : rho j u = rho j v) : u = v :=
    fieldEndFaithful (Bfac j) F (fieldEndDivisible (A j) (Bfac j) (iso j) (ff (A j)))
      u v ((R j).injective h)
  let incl := fun j => modelInclusion (A j) (Bfac j) (iso j)
  have base := fun j => modelInclusion_apply (A j) (Bfac j) (iso j)
  letI : DistribMulAction (F ≃ₐ[k] F) A₀.points := modelAction A₀ B₀ iso₀
  have fixed (i : Unit) (x : (Bfac i).points) (σ : F ≃ₐ[k] F) : σ • incl i x = incl i x := by
    let b := modelPointEquiv (A i) (Bfac i) (iso i)
    change b.symm (σ • b (incl i x)) = incl i x
    apply b.injective
    rw [AddEquiv.apply_symm_apply]
    apply Additive.toMul.injective
    change galoisArrow σ ≫ (b (incl i x)).toMul = (b (incl i x)).toMul
    unfold b
    rw [base i x, ← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    exact Over.w (galoisArrow σ)
  obtain ⟨P,π,hπ,⟨h⟩,z,hz,hd⟩ := familyDenseIndependent (D := D) (V := fun _ => M₀) (B := fun _ => B₀.points) A (fun _ => m₀) (F ≃ₐ[k] F)
    (modelOrthogonal A Bfac iso (fun i j hij => (hij (Subsingleton.elim i j)).elim))
    (mixedModel_semilinear A Bfac iso) (mixedModel_orbit A Bfac iso)
    ff polar incl fixed rat (fun j => modelInclusion_injective (A j) (Bfac j) (iso j))
    (modelRep A Bfac iso rho)
    (modelAct A Bfac iso rho (fun j x => rat j (rationalTensor (Bfac j).points x)) incl base rhoact)
    (modelFaithful A Bfac iso rho rhof) (fun _ => v) (fun _ => hi)
  refine ⟨P,fun i => π ⟨(),i⟩,fun i => hπ ⟨(),i⟩,⟨?_⟩,z,fun i => hz ⟨(),i⟩,hd⟩
  refine Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift h (fun j => s.proj j.2)) ?_ ?_
  · intro s i
    exact Fan.IsLimit.fac h (fun j => s.proj j.2) ⟨(),i⟩
  · intro s u hu
    apply Fan.IsLimit.hom_ext h
    intro j
    rw [Fan.IsLimit.fac]
    exact hu j.2

end
end Q484.Curve
