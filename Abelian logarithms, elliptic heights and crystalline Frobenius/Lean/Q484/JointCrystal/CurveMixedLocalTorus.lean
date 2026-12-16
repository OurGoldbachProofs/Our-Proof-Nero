import Q484.JointCrystal.CurveMixedLocalFrames

open NumberField
namespace Q484.JointCrystal
open Q484.Division

variable {K L G A I J : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [AddCommGroup G] [AddCommGroup A]
  [DistribMulAction (L ≃ₐ[K] L) G] [DistribMulAction (L ≃ₐ[K] L) A]

theorem curveMixedLocalCharts_of_torus
    (M : IntermediateField K L) [NumberField M] (w : Ideal (𝓞 M)) (N : ℕ) (hnN : 0 < N)
    (Q : G) (π : I → G →+ A)
    (comm : ∀ i (g : L ≃ₐ[K] L) x, π i (g • x) = g • π i x)
    (fixed : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (T : Subgroup (L ≃ₐ[K] L))
    (ker : M.fixingSubgroup = divStabilizer K L N Q ⊓ T)
    (roots : ∀ g ∈ T, ∀ z : L, z ^ N = 1 → g z = z)
    (f : G → J → M)
    (unit : ∀ x, N • x = N • Q → ∀ j, localPowerUnit w (f x j ^ N))
    (action : ∀ (σ : M ≃ₐ[K] M) x, N • x = N • Q →
      (∀ i, π i (σ.liftNormal L • x) = π i x) →
      ∀ j, f (σ.liftNormal L • x) j = σ (f x j))
    (inc : (J → Additive Lˣ) →+ G) (hinj : Function.Injective inc)
    (exactness : ∀ x, (∀ i, π i x = 0) ↔ ∃ t, inc t = x)
    (translate : ∀ y, N • y = N • Q → ∀ t, N • t = 0 → ∀ j,
      algebraMap M L (f (y + inc t) j : M) =
        algebraMap M L (f y j : M) * ((t j).toMul : L)) :
    curveMixedLocalCharts M w N ((⨅ i, divStabilizer K L N (π i Q)) ⊓ T) := by
  have lift (x y : G) (hx : N • x = N • Q) (hy : N • y = N • Q)
      (hp : ∀ i, π i x = π i y) : ∃ t, N • t = 0 ∧ x = y + inc t := by
    obtain ⟨t,ht⟩ := (exactness (x - y)).mp (fun i => by rw [map_sub,hp,sub_self])
    refine ⟨t,hinj ?_,?_⟩
    · rw [map_nsmul,ht,smul_sub,hx,hy,sub_self,map_zero]
    · rw [ht,add_comm,sub_add_cancel]
  apply curveMixedLocalCharts_of_frames M w N Q π comm fixed T ker roots f unit action
  · intro x y hx hy hp j
    obtain ⟨t,ht,rfl⟩ := lift x y hx hy hp
    have hpow : ((t j).toMul : L) ^ N = 1 := by
      have he : (t j).toMul ^ N = 1 := by
        change (N • t j).toMul = (0 : Additive Lˣ).toMul
        exact congrArg Additive.toMul (congrFun ht j)
      exact congrArg (fun u : Lˣ => (u : L)) he

    apply (algebraMap M L).injective
    change algebraMap M L ((f (y + inc t) j : M) ^ N) = algebraMap M L ((f y j : M) ^ N)
    rw [map_pow,map_pow,translate y hy t ht j,mul_pow,hpow,mul_one]
  · intro x y hx hy hp eq
    obtain ⟨t,ht,rfl⟩ := lift x y hx hy hp
    have zero : t = 0 := by
      funext j
      have hn : f y j ≠ 0 := fun h => localPowerUnit_ne_zero (unit y hy j) (by rw [h,zero_pow hnN.ne'])
      have hn' : algebraMap M L (f y j : M) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap M L).injective).mpr
          hn
      have e := translate y hy t ht j
      rw [eq j] at e
      apply Additive.toMul.injective
      apply Units.ext
      change ((t j).toMul : L) = 1
      exact mul_left_cancel₀ hn' (e.symm.trans (mul_one _).symm)
    rw [zero,map_zero,add_zero]

end Q484.JointCrystal

