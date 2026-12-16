import Q484.Curve.MixedModel
import Q484.Curve.QuotientEvaluation
import Q484.Rank.BaireOrbit

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Filter Topology
open scoped CategoryTheory.MonObj
noncomputable section

universe v
theorem mixedFiniteOrbit {G : Type*} {X Y : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [AddCommGroup X] [AddCommGroup Y] [DistribMulAction G X] [DistribMulAction G Y]
    (hx : ∀ x : X, IsOpen {g : G | g • x = x})
    (hy : ∀ y : Y, IsOpen {g : G | g • y = y})
    (u : X →+ Y) (hc : (Set.range (fun g : G => conjugateAdd g u)).Countable) :
    (Set.range (fun g : G => conjugateAdd g u)).Finite := by
  refine finite_orbit_baire (fun g : G => fun f : X →+ Y => conjugateAdd g f)
    conjugateAdd_one conjugateAdd_mul u ?_ hc
  have hfix (g : G) : conjugateAdd g u = u ↔ ∀ x, u (g • x) = g • u x := by
    constructor
    · intro h x
      have hv := DFunLike.congr_fun h (g • x)
      change g • u (g⁻¹ • g • x) = u (g • x) at hv
      rw [inv_smul_smul] at hv
      exact hv.symm
    · intro h
      apply AddMonoidHom.ext
      intro x
      change g • u (g⁻¹ • x) = u x
      rw [← h, smul_inv_smul]
  have loc {Z : Type v} [MulAction G Z] (g : G) (z : Z)
      (hop : IsOpen {t : G | t • z = z}) : ∀ᶠ t : G in 𝓝 g, t • z = g • z := by
    have h : Continuous (fun t : G => g⁻¹ * t) := continuous_const.mul continuous_id
    have hmem : g ∈ (fun t : G => g⁻¹ * t) ⁻¹' {s : G | s • z = z} := by simp
    filter_upwards [(hop.preimage h).mem_nhds hmem] with t ht
    change (g⁻¹ * t) • z = z at ht
    rw [mul_smul] at ht
    exact inv_smul_eq_iff.mp ht
  change IsClosed {g : G | conjugateAdd g u = u}
  simp only [hfix]
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  change ¬ ∀ x, u (g • x) = g • u x at hg
  obtain ⟨x, hn⟩ := not_forall.mp hg
  filter_upwards [loc g x (hx x), loc g (u x) (hy _)] with t ht hu
  intro he
  apply hn
  rw [← ht, ← hu]
  exact he x

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

set_option maxHeartbeats 1200000 in
theorem modelConjugate (A C : AbelianVariety K) (B D : AbelianVariety k)
    (e : A.variety ≅ ambientBase B.variety K) (d : C.variety ≅ ambientBase D.variety K)
    [IsMonHom e.hom] [IsMonHom d.hom] (f : A.variety ⟶ C.variety) [IsMonHom f]
    (σ : K ≃ₐ[k] K) :
    letI := modelAction A B e
    letI := modelAction C D d
    ∃ (g : A.variety ⟶ C.variety) (_ : IsMonHom g),
      mapPoints A C g = conjugateAdd σ (mapPoints A C f) := by
  letI := modelAction A B e
  letI := modelAction C D d
  have hi : (galoisArrow σ).left ≫ (galoisArrow σ⁻¹).left = 𝟙 _ := by
    change (galoisArrow σ ≫ galoisArrow σ⁻¹).left = _
    rw [← galoisArrow_mul, mul_inv_cancel, galoisArrow_one]
    rfl
  let g : A.variety ⟶ C.variety :=
    Over.homMk (modelTwist A B e σ⁻¹ ≫ f.left ≫ modelTwist C D d σ) (by
      rw [Category.assoc,Category.assoc,modelTwist_base,← Category.assoc f.left,Over.w,
        ← Category.assoc,modelTwist_base,inv_inv,Category.assoc,hi]
      exact Category.comp_id A.variety.hom)
  have he (x : A.points) :
      Additive.ofMul (x.toMul ≫ g) = conjugateAdd σ (mapPoints A C f) x := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change x.toMul.left ≫ modelTwist A B e σ⁻¹ ≫ f.left ≫ modelTwist C D d σ =
      (σ • mapPoints A C f (σ⁻¹ • x)).toMul.left
    rw [modelTwist_point C D d]
    change _ = (galoisArrow σ).left ≫ ((σ⁻¹ • x).toMul.left ≫ f.left) ≫ modelTwist C D d σ
    rw [modelTwist_point A B e]
    simp only [Category.assoc]
    rw [← Category.assoc (galoisArrow σ).left (galoisArrow σ⁻¹).left,hi,Category.id_comp]
  exact ⟨g,quotient_group_of_points A C g _ he,AddMonoidHom.ext he⟩

end
end Q484.Curve

