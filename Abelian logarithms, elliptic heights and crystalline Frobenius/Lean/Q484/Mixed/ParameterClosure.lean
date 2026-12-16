import Q484.Geometry.UniversalStatement
import Q484.Mixed.ClosureField

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry

variable {K L I : Type} [Field K] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [Fintype I] {A : AbelianVariety K} (E : VectorExtension A)
    (p : ℕ) (C : E.parameters I) (log : E.points →+ (I → L))

theorem normalizedLog_mem_closure (hn : E.normalizedLog p C log) (x : E.points) (i : I) :
    log x i ∈ closure (Set.range (algebraMap K L)) := by
  obtain ⟨n, hn', h⟩ := hn x
  have ht := tendsto_pi_nhds.mp (h 1 Nat.one_pos) i
  simp only [one_mul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at ht
  have hs := ht.const_mul ((n : L)⁻¹)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn'.ne')] at hs
  apply isClosed_closure.mem_of_tendsto hs
  refine Eventually.of_forall fun k => subset_closure ?_
  have hm (y : E.points) : E.parameterValues (L := L) C y i ∈ Set.range (algebraMap K L) := by
    unfold VectorExtension.parameterValues
    split
    · exact ⟨_, rfl⟩
    · exact ⟨0, map_zero _⟩
  obtain ⟨a, ha⟩ := hm ((p ^ k) • (n • x))
  refine ⟨(n : K)⁻¹ * (((p : K) ^ k)⁻¹ * a), ?_⟩
  rw [map_mul, map_inv₀, map_natCast, map_mul, map_inv₀, map_pow, map_natCast, ha]

theorem normalizedLog_mem_closed (hn : E.normalizedLog p C log) (D : Subfield L)
    (hD : IsClosed (D : Set L)) (hK : ∀ a : K, algebraMap K L a ∈ D)
    (x : E.points) (i : I) : log x i ∈ D := by
  have h : Set.range (algebraMap K L) ⊆ (D : Set L) := by
    rintro _ ⟨a, rfl⟩
    exact hK a
  exact closure_minimal h hD (normalizedLog_mem_closure E p C log hn x i)

theorem normalizedLog_mem_closureField (hn : E.normalizedLog p C log)
    {F : Type} [Field F] [Algebra K F] (σ : F →ₐ[K] L)
    (x : E.points) (i : I) : log x i ∈ closureField σ := by
  change log x i ∈ closure (Set.range σ)
  refine closure_mono ?_ (normalizedLog_mem_closure E p C log hn x i)
  rintro _ ⟨a, rfl⟩
  exact ⟨algebraMap K F a, σ.commutes a⟩

noncomputable def closureLog (hn : E.normalizedLog p C log)
    {F : Type} [Field F] [Algebra K F] (σ : F →ₐ[K] L) :
    E.points →+ (I → closureField σ) where
  toFun x i := ⟨log x i, normalizedLog_mem_closureField E p C log hn σ x i⟩
  map_zero' := by funext i; apply Subtype.ext; exact congrFun (map_zero log) i
  map_add' x y := by funext i; apply Subtype.ext; exact congrFun (map_add log x y) i

open scoped Classical in
noncomputable def closureParameters {F : Type} [Field F] [Algebra K F]
    (σ : F →ₐ[K] L) (x : E.points) : I → closureField σ :=
  if h : pointSupport E.total x.toMul ∈ C.U then
    fun i => algebraMap K (closureField σ) (C.evalK x.toMul h i)
  else 0

theorem closureLog_limit (hn : E.normalizedLog p C log)
    {F : Type} [Field F] [Algebra K F] (σ : F →ₐ[K] L) (x : E.points) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m →
      Tendsto (fun k : ℕ => ((p : closureField σ)^k)⁻¹ •
        closureParameters E C σ ((p^k) • ((m*n) • x)))
        atTop (𝓝 ((m*n) • closureLog E p C log hn σ x)) := by
  obtain ⟨n, hn0, h⟩ := hn x
  refine ⟨n, hn0, ?_⟩
  intro m hm
  apply tendsto_pi_nhds.mpr
  intro i
  apply Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  have hv (y : E.points) :
      (closureField σ).val (closureParameters E C σ y i) =
        E.parameterValues (L := L) C y i := by
    unfold closureParameters VectorExtension.parameterValues
    split
    · exact (closureField σ).val.commutes _
    · exact map_zero _
  change Tendsto (fun k : ℕ => (closureField σ).val
    (((p : closureField σ)^k)⁻¹ * closureParameters E C σ
      ((p^k) • ((m*n) • x)) i)) atTop
    (𝓝 ((closureField σ).val ((m*n) • closureLog E p C log hn σ x i)))
  simp only [map_mul, map_inv₀, map_pow, map_natCast, hv, map_nsmul]
  exact tendsto_pi_nhds.mp (h m hm) i

theorem normalizedLog_map (hn : E.normalizedLog p C log)
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    (σ : L →ₐ[K] M) (hc : Continuous σ)
    (log' : E.points →+ (I → M)) (hn' : E.normalizedLog p C log')
    (x : E.points) (i : I) : σ (log x i) = log' x i := by
  have hval (y : E.points) :
      σ (E.parameterValues (L := L) C y i) = E.parameterValues (L := M) C y i := by
    unfold VectorExtension.parameterValues
    split
    · exact σ.commutes _
    · exact map_zero σ
  obtain ⟨n, hn0, h⟩ := hn x
  obtain ⟨m, hm0, h'⟩ := hn' x
  have ht := (hc.tendsto _).comp (tendsto_pi_nhds.mp (h m hm0) i)
  have ht' := tendsto_pi_nhds.mp (h' n hn0) i
  rw [Nat.mul_comm n m] at ht'
  simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
    map_mul, map_natCast, map_inv₀, map_pow, hval] at ht ht'
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.mul_pos hm0 hn0).ne')
    (tendsto_nhds_unique ht ht')

end Q484.Mixed
