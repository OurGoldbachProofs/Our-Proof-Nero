import Q484.Curve.FieldEndDivision
import Q484.Curve.StollSchemeSumActual
import Q484.Curve.SubgroupFaithful
import Q484.Curve.MaximalLie

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {k F K : Type} [Field k] [Field F] [Algebra k F]
    [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra F K]
    (A : AbelianVariety F) (B₀ : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B₀.variety F) [IsMonHom iso.hom]

theorem sigma_model_continuous (σ : F ≃ₐ[k] F) :
    letI := modelAction A B₀ iso
    Continuous (fun x : A.points => σ • x) := by
  letI := modelAction A B₀ iso
  let s : A.points → A.variety.left := fun x => pointSupport A.variety x.toMul
  have hs : Topology.IsInducing s := ⟨rfl⟩
  apply hs.continuous_iff.mpr
  have he : s ∘ (fun x : A.points => σ • x) = modelTwist A B₀ iso σ ∘ s := by
    funext x
    change (σ • x).toMul.left (⊥ : PrimeSpectrum F) =
      modelTwist A B₀ iso σ (x.toMul.left (⊥ : PrimeSpectrum F))
    rw [modelTwist_point A B₀ iso σ x]
    exact congrArg (fun z => modelTwist A B₀ iso σ (x.toMul.left z))
      (Subsingleton.elim (α := PrimeSpectrum F) ((galoisArrow σ).left (⊥ : PrimeSpectrum F)) (⊥ : PrimeSpectrum F))
  rw [he]
  exact (modelTwist A B₀ iso σ).continuous.comp hs.continuous

theorem sigma_stable_closed (simple : modelSimple A B₀ iso)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {d : ℕ}
    (D : A.parameters (Fin d)) (good : A.goodParameters D)
    (W : AddSubgroup A.points) (proper : W ≠ ⊤)
    (stable : letI := modelAction A B₀ iso
              ∀ σ : F ≃ₐ[k] F, ∀ y ∈ W, σ • y ∈ W)
    (B : AbelianVariety F) (j : B.variety ⟶ A.variety)
    [IsMonHom j] [IsClosedImmersion j.left] (hj : subgroupPoints B A j ≤ W) :
    subgroupPoints B A j = ⊥ := by
  classical
  letI := modelAction A B₀ iso
  let test : ℕ → Prop := fun n => ∃ (H : AbelianVariety F) (i : H.variety ⟶ A.variety)
    (_ : IsMonHom i) (_ : IsClosedImmersion i.left), subgroupPoints H A i ≤ W ∧
      d - finrank F (subgroupLie H A i D) = n
  have ex : ∃ n, test n := ⟨_,B,j,inferInstance,inferInstance,hj,rfl⟩
  obtain ⟨H,i,mi,ci,inside,dim⟩ := Nat.find_spec ex
  have largest (J : AbelianVariety F) (u : J.variety ⟶ A.variety)
      [IsMonHom u] (hu : subgroupPoints J A u ≤ W) :
      subgroupPoints J A u ≤ subgroupPoints H A i := by
    obtain ⟨S,s,ms,cs,eq⟩ := stoll_scheme_sum A H J i u
    have hs : subgroupPoints S A s ≤ W := eq.le.trans (sup_le inside hu)
    have hmin := Nat.find_min' ex (show test (d - finrank F (subgroupLie S A s D)) from
      ⟨S,s,ms,cs,hs,rfl⟩)
    obtain ⟨hl,hi,hj'⟩ := stoll_scheme_sum_lie K p
      (fun T {_} C hc log hn => log_span_actual T p C hc log hn) A H J S D i u s eq
    have hd : finrank F (subgroupLie S A s D) ≤ d := by
      simpa only [Module.finrank_pi,Fintype.card_fin] using (subgroupLie S A s D).finrank_le
    have e := Submodule.eq_of_le_of_finrank_le
      (show subgroupLie H A i D ≤ subgroupLie S A s D from le_sup_left.trans hl.ge) (by omega)
    exact hj'.trans (subgroup_points_reverse A D good H S i s hi e.ge)
  letI := H.points_connected
  have cl : IsClosed (subgroupPoints H A i : Set A.points) :=
    stoll_points_closed H.variety A i
  have con : IsConnected (subgroupPoints H A i : Set A.points) :=
    isConnected_range (show Continuous (mapPoints H A i) from
      pointZariski_continuous H.variety A.variety i)
  have inv (σ : F ≃ₐ[k] F) : ∀ y ∈ subgroupPoints H A i, σ • y ∈ subgroupPoints H A i := by
    let f : A.points →+ A.points :=
      { toFun := fun x => σ • x
        map_zero' := smul_zero σ
        map_add' := smul_add σ }
    let U := (subgroupPoints H A i).map f
    have eu : (U : Set A.points) = (fun x : A.points => σ⁻¹ • x) ⁻¹' (subgroupPoints H A i : Set A.points) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        change σ⁻¹ • (σ • y) ∈ subgroupPoints H A i
        rwa [inv_smul_smul]
      · intro hx
        exact ⟨σ⁻¹ • x,hx,smul_inv_smul σ x⟩
    have cu : IsClosed (U : Set A.points) := by
      rw [eu]
      exact cl.preimage (sigma_model_continuous A B₀ iso σ⁻¹)
    have co : IsConnected (U : Set A.points) :=
      con.image _ (sigma_model_continuous A B₀ iso σ).continuousOn
    obtain ⟨J,u,mu,_,hu⟩ := abelian_subgroup A U cu co
    change subgroupPoints J A u = U at hu
    have sub : U ≤ W := by
      rintro _ ⟨y,hy,rfl⟩
      exact stable σ y (inside hy)
    have h := largest J u (hu.le.trans sub)
    rw [hu] at h
    exact fun y hy => h (show f y ∈ U from ⟨y,hy,rfl⟩)
  have bot := (simple _ cl con inv).resolve_right (fun e => proper (top_unique (e.ge.trans inside)))
  exact bot_unique ((largest B j hj).trans bot.le)

theorem sigma_stable_simple (simple : modelSimple A B₀ iso)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {d : ℕ}
    (D : A.parameters (Fin d)) (good : A.goodParameters D)
    (Γ : AddSubgroup A.points) (L : A.points →+ (Fin d → K)) (hn : A.normalizedLog p D L)
    (proper : Submodule.span K (L '' (Γ : Set A.points)) ≠ ⊤)
    (stable : letI := modelAction A B₀ iso
              ∀ σ : F ≃ₐ[k] F, ∀ y ∈ logPreimage Γ L K, σ • y ∈ logPreimage Γ L K)
    (B : AbelianVariety F) (i : B.variety ⟶ A.variety)
    [IsMonHom i] [IsClosedImmersion i.left]
    (inside : ∀ v ∈ subgroupLie B A i D, algebraMap F K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points))) :
    subgroupPoints B A i = ⊥ := by
  let W := (Submodule.span K (L '' (Γ : Set A.points))).toAddSubgroup.comap L
  have ne : W ≠ ⊤ := by
    intro e
    apply proper
    apply top_unique
    rw [← log_span_actual A p D good L hn]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change x ∈ W
    rw [e]
    exact AddSubgroup.mem_top x
  apply sigma_stable_closed A B₀ iso simple (K := K) p D good W ne stable B i
  intro y hy
  change L y ∈ Submodule.span K (L '' (Γ : Set A.points))
  refine (Submodule.span_le.mpr ?_) (subgroup_tangent B A i D good p L hn y hy)
  rintro _ ⟨v,hv,rfl⟩
  exact inside v hv

end Q484.Curve

