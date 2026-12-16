import Q484.Curve.ExtendedEnd
import Q484.Rank.PowerBaseObject
import Q484.Rank.PolarRealization
import Q484.Rank.GeometricOrbit
import Q484.Rank.GeometricDescent
import Q484.Rank.DoubleReduced
import Q484.Rank.OverSmooth
import Q484.Rank.BaseReduced
import Q484.Spread.Count

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

private theorem descend_projection (A : AbelianVariety ℚ)
    (H : AddSubgroup (A.pointsOver Ω))
    (stable : ∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ x ∈ H, σ • x ∈ H)
    (n : ℕ) (hn : 0 < n) (q : AddMonoid.End (A.pointsOver Ω))
    (hq : q ∈ geometricEndomorphisms A Ω)
    (image : ∀ x, q x ∈ H) (restriction : ∀ x ∈ H, q x = n • x) :
    ∃ (m : ℕ) (u : endRing A Ω), 0 < m ∧
      (∀ x, u.val x ∈ H) ∧ ∀ x ∈ H, u.val x = m • x := by
  classical
  have : Countable Ω := by
    let R (p : Polynomial ℚ) := {x : Ω | x ∈ p.aroots Ω}
    have hc : (⋃ p, R p).Countable := Set.countable_iUnion fun p =>
      (Multiset.finite_toSet (p.aroots Ω)).countable
    apply Set.countable_univ_iff.mp
    apply hc.mono
    intro x _
    obtain ⟨p, hp, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
    exact Set.mem_iUnion.mpr ⟨p, Polynomial.mem_aroots.mpr ⟨hp, hx⟩⟩
  have := Q484.Spread.geometric_countable A Ω
  have := over_smooth A.variety A.variety
  have := baseOver_reduced A Ω
  have := reduced_smooth_scheme (A.variety ⊗ A.variety).hom
  let J := Set.range (fun σ : Ω ≃ₐ[ℚ] Ω => conjugateAdd σ q)
  let _ : Fintype J := (geometric_conjugacy_finite A Ω q hq).fintype
  let _ : Nonempty J := ⟨⟨_, 1, rfl⟩⟩
  have hg : (∑ j : J, j.val) ∈ geometricEndomorphisms A Ω := by
    apply AddSubgroup.sum_mem
    rintro ⟨_, σ, rfl⟩ _
    exact geometric_end_stable A Ω σ q hq
  have hd := geometric_end_descent A Ω (doubleBase_reduced A Ω) _ hg
    (projectionTrace_equivariant (fun j : J => j.val) (conjugateAdd_perm q))
  refine ⟨Fintype.card J * n, ⟨_, hd⟩, Nat.mul_pos Fintype.card_pos hn,
    projectionTrace_mem H (fun j : J => j.val) ?_,
    projectionTrace_restrict H (fun j : J => j.val) n ?_⟩
  · rintro ⟨_, σ, rfl⟩ x
    exact stable σ _ (image _)
  · rintro ⟨_, σ, rfl⟩ x hx
    change σ • q (σ⁻¹ • x) = n • x
    rw [restriction _ (stable σ⁻¹ x hx)]
    let a : AddMonoid.End (A.pointsOver Ω) :=
      { toFun := fun y => σ • y
        map_zero' := smul_zero σ
        map_add' := smul_add σ }
    change a (n • (σ⁻¹ • x)) = n • x
    rw [map_nsmul]
    exact congrArg (n • ·) (smul_inv_smul σ x)

set_option backward.isDefEq.respectTransparency false in
private theorem projection_regular (A : AbelianVariety ℚ)
    (q : AddMonoid.End (A.pointsOver Ω))
    (f : (powerBaseObject A).variety ⟶ (powerBaseObject A).variety)
    (hf : ∀ x : (powerBaseObject A).points,
      q ((extendedPoints A).symm x) =
        (extendedPoints A).symm (Additive.ofMul (x.toMul ≫ f))) :
    q ∈ geometricEndomorphisms A Ω := by
  let u := f.left ≫ pullback.fst A.variety.hom (fieldSpecMap ℚ Ω)
  have hu : u ≫ A.variety.hom = (baseOver A Ω).hom := by
    unfold u
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun z => z ≫ fieldSpecMap ℚ Ω) (Over.w f)
  refine ⟨Additive.ofMul (Over.homMk u hu), fun x => ?_⟩
  have h := hf (extendedPoints A x)
  rw [AddEquiv.symm_apply_apply] at h
  rw [h]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change ((ambientBasePoint x.toMul).left ≫ f.left) ≫ pullback.fst _ _ =
    baseLift A Ω x ≫ u
  rw [Category.assoc]
  rfl

set_option maxHeartbeats 1200000 in
theorem trace_projection_of_polarization
    (polar : ∀ A : AbelianVariety ℚ,
      letI := baseTopology A Ω
      ∀ H : AddSubgroup (A.pointsOver Ω),
        IsClosed (H : Set (A.pointsOver Ω)) → IsConnected (H : Set (A.pointsOver Ω)) →
        H ≠ ⊥ → H ≠ ⊤ →
        ∃ (C D : AbelianVariety Ω) (r : C.points ≃+ H)
          (i : C.variety ⟶ (powerBaseObject A).variety) (_ : IsMonHom i)
          (φ : (powerBaseObject A).variety ⟶ D.variety),
          IsMonHom φ ∧ (∀ x : C.points,
            (extendedPoints A).symm (Additive.ofMul (x.toMul ≫ i)) = H.subtype (r x)) ∧
          IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left) :
    ∀ A : AbelianVariety ℚ,
      letI := baseTopology A Ω
      ∀ H : AddSubgroup (A.pointsOver Ω),
        IsClosed (H : Set (A.pointsOver Ω)) → IsConnected (H : Set (A.pointsOver Ω)) →
        (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H) → H ≠ ⊥ → H ≠ ⊤ →
        ∃ (n : ℕ) (u : endRing A Ω), 0 < n ∧
          (∀ x, u.val x ∈ H) ∧ ∀ x ∈ H, u.val x = n • x := by
  intro A H hc hk stable hb ht
  obtain ⟨C,D,r,i,hi,φ,hφ,hr,hf,hs,he⟩ := polar A H hc hk hb ht
  obtain ⟨ψ, hsur, hfin, hreal⟩ :=
    polar_realization (powerBaseObject A) C D (extendedPoints A).symm H r i hr φ
  obtain ⟨n,u,hn,hu⟩ := inverse_multiple (ψ.comp H.subtype) hsur
  obtain ⟨f,hf'⟩ := hreal n u hu
  refine descend_projection A H stable n hn (H.subtype.comp (u.comp ψ))
    (projection_regular A _ f hf') (fun x => (u (ψ x)).property) ?_
  intro x hx
  exact (congrArg H.subtype (hu ⟨x,hx⟩)).trans (map_nsmul H.subtype n ⟨x,hx⟩)

end
end Q484.Curve
