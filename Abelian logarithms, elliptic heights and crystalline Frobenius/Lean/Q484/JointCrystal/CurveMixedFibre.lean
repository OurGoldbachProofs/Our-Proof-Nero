import Q484.JointCrystal.CurveComponentFrame
import Q484.Height.FibreRealization
import Q484.Height.FibreChange
import Q484.Height.SchemeFibre
import Q484.JointCrystal.CurveMixedScheme
open CategoryTheory.Limits
open Q484.Height
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout Q484.Mixed

variable {K L I : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [IsAlgClosed L] [CharZero L]

set_option maxHeartbeats 4000000 in
theorem curve_mixed_fibre_fields
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (R : schemePoints G (fieldSource K))
    (A B : AbelianVariety K)
    {C : PairIndex I → Over (Spec (.of K))}
    (p : ∀ j, C j ⟶ A.variety)
    (u : G ⟶ (∏ᶜ fun _ : I => A.variety)) (v : G ⟶ (∏ᶜ C))
    (sq : IsPullback u v (fibreBaseArrow I A.variety) (fibreTupleArrow p))
    [∀ j, GrpObj (C j)] [∀ j, IsCommMonObj (C j)]
    [∀ j, IsMonHom (p j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => A.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π C j)]
    {Y : Type} [AddCommGroup Y] (b : fieldRows A.variety L ≃+ Y)
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (C j) L)
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, b (mapFieldPoints (L := L) (p j) y) = 0 ↔ ∃ z, incMap j z = y)
    (hgA : milneGoodModel A) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (frames :
      let π := fun j => b.toAddMonoidHom.comp (mapFieldPoints (L := L) (p j))
      let φ := (schemeFibreEquiv (L := L) p u v sq).trans
        (fibreChange b (fun j => mapFieldPoints (L := L) (p j)))
      let inc := realizedInjection π incMap hex φ
      ∀ N : ℕ, 0 < N → ∀ Q : fieldRows G L,
      N • Q = restrictPoints G (fieldPointArrow K L) R →
      ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
        M.fixingSubgroup = divStabilizer K L N Q ⊓
          divStabilizer K L N (0 : fieldRows B.variety L) ⊓
          divStabilizer K L N (0 : fieldRows A.variety L) →
        ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), ∀ [v.IsMaximal],
          v.LiesOver (Ideal.span {(q : ℤ)}) → (N : 𝓞 K) ∉ v →
          ∀ (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver v],
            ∃ f : fieldRows G L → PairIndex I → M,
              (∀ x, N • x = N • Q → ∀ j, localPowerUnit w (f x j ^ N)) ∧
              (∀ (σ : M ≃ₐ[K] M) x, N • x = N • Q →
                (∀ i, mapFieldPoints (u ≫ Pi.π (fun _ : I => A.variety) i) (σ.liftNormal L • x) = mapFieldPoints (u ≫ Pi.π (fun _ : I => A.variety) i) x) →
                ∀ j, f (σ.liftNormal L • x) j = σ (f x j)) ∧
              (∀ y, N • y = N • Q → ∀ t, N • t = 0 → ∀ j,
                algebraMap M L (f (y + inc t) j : M) =
                  algebraMap M L (f y j : M) * ((t j).toMul : L))) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  let π := fun j => b.toAddMonoidHom.comp (mapFieldPoints (L := L) (p j))
  let φ := (schemeFibreEquiv (L := L) p u v sq).trans
    (fibreChange b (fun j => mapFieldPoints (L := L) (p j)))
  have hi : Function.Injective (realizedInjection π incMap hex φ) :=
    φ.symm.injective.comp (fibreInjection_injective π incMap hex inj)
  have he : ∀ y, realizedProjection π φ y = 0 ↔ ∃ z, realizedInjection π incMap hex φ z = y := by
    intro y
    change fibreProjection π (φ y) = 0 ↔ ∃ z, φ.symm (fibreInjection π incMap hex z) = y
    rw [fibre_exact π incMap hex]
    apply exists_congr
    intro z
    constructor
    · intro h
      rw [h, φ.symm_apply_apply]
    · intro h
      exact (φ.apply_symm_apply _).symm.trans (congrArg φ h)
  refine curve_mixed_scheme_fields G R A B (fun i => u ≫ Pi.π (fun _ : I => A.variety) i)
    hgA hgB hetA hetB S hS (realizedInjection π incMap hex φ) hi ?_ frames
  intro y
  rw [← he]
  constructor
  · intro h
    funext i
    change b (mapFieldPoints (u ≫ Pi.π (fun _ : I => A.variety) i) y) = 0
    rw [h i, map_zero]
  · intro h i
    apply b.injective
    rw [map_zero]
    exact congrFun h i

set_option maxHeartbeats 4000000 in
theorem curve_mixed_component_fields
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (R : schemePoints G (fieldSource K))
    (A B : AbelianVariety K)
    {C : PairIndex I → Over (Spec (.of K))}
    (p : ∀ j, C j ⟶ A.variety)
    (u : G ⟶ (∏ᶜ fun _ : I => A.variety)) (v : G ⟶ (∏ᶜ C))
    (sq : IsPullback u v (fibreBaseArrow I A.variety) (fibreTupleArrow p))
    [∀ j, GrpObj (C j)] [∀ j, IsCommMonObj (C j)]
    [∀ j, IsMonHom (p j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => A.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π C j)]
    {Y : Type} [AddCommGroup Y] (b : fieldRows A.variety L ≃+ Y)
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (C j) L)
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, b (mapFieldPoints (L := L) (p j) y) = 0 ↔ ∃ z, incMap j z = y)
    (hgA : milneGoodModel A) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (frames :
      ∀ N : ℕ, 0 < N → ∀ Q : fieldRows G L,
      N • Q = restrictPoints G (fieldPointArrow K L) R →
      ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
        M.fixingSubgroup = divStabilizer K L N Q ⊓
          divStabilizer K L N (0 : fieldRows B.variety L) ⊓
          divStabilizer K L N (0 : fieldRows A.variety L) →
        ∀ q : ℕ, q.Prime → q ∉ S → ∀ r : Ideal (𝓞 K), ∀ [r.IsMaximal],
          r.LiesOver (Ideal.span {(q : ℤ)}) → (N : 𝓞 K) ∉ r →
          ∀ (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver r],
            ∀ j, let c := mapFieldPoints (L := L) (v ≫ Pi.π C j)
                 ∃ f : fieldRows (C j) L → M,
                  ∀ y, (∃ x, N • x = N • Q ∧ c x = y) →
                    localPowerUnit w (f y ^ N) ∧
                    (∀ σ : M ≃ₐ[K] M,
                      mapFieldPoints (p j) (σ.liftNormal L • y) = mapFieldPoints (p j) y →
                      f (σ.liftNormal L • y) = σ (f y)) ∧
                    (∀ t : Additive Lˣ, N • t = 0 →
                      algebraMap M L (f (y + incMap j t)) =
                        algebraMap M L (f y) * (t.toMul : L))) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  let π := fun j => b.toAddMonoidHom.comp (mapFieldPoints (L := L) (p j))
  let φ := (schemeFibreEquiv (L := L) p u v sq).trans
    (fibreChange b (fun j => mapFieldPoints (L := L) (p j)))
  let c := fun j => mapFieldPoints (L := L) (v ≫ Pi.π C j)
  have hinc (j : PairIndex I) (t : PairIndex I → Additive Lˣ) :
      c j (realizedInjection π incMap hex φ t) = incMap j (t j) :=
    congrArg (fibreComponent π j) (φ.apply_symm_apply (fibreInjection π incMap hex t))
  have hproj (j : PairIndex I) (x : fieldRows G L) :
      mapFieldPoints (p j) (c j x) =
        mapFieldPoints (u ≫ Pi.π (fun _ : I => A.variety) j.val.1) x :=
    (schemeFibreEquiv (L := L) p u v sq x).property j
  refine curve_mixed_fibre_fields G R A B p u v sq b incMap inj hex hgA hgB hetA hetB S hS ?_
  intro π₁ φ₁ inc₁ N hN Q hQ M hM gM dM hfix q hq hqS r hr hrq hNr w hw hwr
  choose f hf using frames N hN Q hQ M hfix q hq hqS r hrq hNr w
  refine ⟨fun x j => f j (c j x), ?_, ?_, ?_⟩
  · intro x hx j
    exact (hf j (c j x) ⟨x,hx,rfl⟩).1
  · intro σ x hx hp j
    change f j (c j (σ.liftNormal L • x)) = σ (f j (c j x))
    have hc : c j (σ.liftNormal L • x) = σ.liftNormal L • c j x :=
      mapFieldPoints_smul (v ≫ Pi.π C j) (σ.liftNormal L) x
    rw [hc]
    apply (hf j (c j x) ⟨x,hx,rfl⟩).2.1 σ
    rw [← hc, hproj, hproj]
    exact hp j.val.1
  · intro y hy t ht j
    change algebraMap M L (f j (c j (y + realizedInjection π incMap hex φ t))) =
      algebraMap M L (f j (c j y)) * ((t j).toMul : L)
    rw [map_add, hinc]
    exact (hf j (c j y) ⟨y,hy,rfl⟩).2.2 (t j) (congrFun ht j)

set_option maxHeartbeats 4000000 in
theorem curve_mixed_read_fields
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (R : schemePoints G (fieldSource K))
    (A B : AbelianVariety K)
    {C : PairIndex I → Over (Spec (.of K))}
    (p : ∀ j, C j ⟶ A.variety)
    (u : G ⟶ (∏ᶜ fun _ : I => A.variety)) (v : G ⟶ (∏ᶜ C))
    (sq : IsPullback u v (fibreBaseArrow I A.variety) (fibreTupleArrow p))
    [∀ j, GrpObj (C j)] [∀ j, IsCommMonObj (C j)]
    [∀ j, IsMonHom (p j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => A.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π C j)]
    {Y : Type} [AddCommGroup Y] (b : fieldRows A.variety L ≃+ Y)
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (C j) L)
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, b (mapFieldPoints (L := L) (p j) y) = 0 ↔ ∃ z, incMap j z = y)
    (hgA : milneGoodModel A) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (frames :
      ∀ N : ℕ, 0 < N → ∀ Q : fieldRows G L,
      N • Q = restrictPoints G (fieldPointArrow K L) R →
      ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
        M.fixingSubgroup = divStabilizer K L N Q ⊓
          divStabilizer K L N (0 : fieldRows B.variety L) ⊓
          divStabilizer K L N (0 : fieldRows A.variety L) →
        ∀ q : ℕ, q.Prime → q ∉ S → ∀ r : Ideal (𝓞 K), ∀ [r.IsMaximal],
          r.LiesOver (Ideal.span {(q : ℤ)}) → (N : 𝓞 K) ∉ r →
          ∀ (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver r],
            ∀ j, let c := mapFieldPoints (L := L) (v ≫ Pi.π C j)
                 ∃ read : fieldRows (C j) L → L,
                   (∀ (g : L ≃ₐ[K] L) y,
                     mapFieldPoints (p j) (g • y) = mapFieldPoints (p j) y →
                     read (g • y) = g (read y)) ∧
                   (∀ x, N • x = N • Q →
                     ∃ z : M, algebraMap M L z = read (c x) ^ N ∧ localPowerUnit w z) ∧
                   (∀ x, N • x = N • Q → ∀ t : Additive Lˣ, N • t = 0 →
                     read (c x + incMap j t) = read (c x) * (t.toMul : L))) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  refine curve_mixed_component_fields G R A B p u v sq b incMap inj hex hgA hgB hetA hetB S hS ?_
  intro N hN Q hQ M hM gM dM hfix q hq hqS r hr hrq hNr w hw hwr j
  obtain ⟨read,eqv,unit,trans⟩ := frames N hN Q hQ M hfix q hq hqS r hrq hNr w j
  have sub : M.fixingSubgroup ≤ divStabilizer K L N Q := by
    rw [hfix]
    exact le_trans inf_le_left inf_le_left
  exact curve_component_frame M w N Q sub
    (mapFieldPoints (L := L) (v ≫ Pi.π C j)) (mapFieldPoints_smul (v ≫ Pi.π C j))
    (mapFieldPoints (L := L) (p j)) (incMap j) read eqv unit trans

end Q484.JointCrystal
