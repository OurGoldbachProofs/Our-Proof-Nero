import Q484.Geometry.LogLinear

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj

attribute [local instance] VectorExtension.ambientTopology

variable {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]

set_option maxHeartbeats 1000000 in
/-- On algebraic points the normalized logarithm has exactly torsion kernel.
The local exponential contains an open subgroup in its image. -/
theorem extensionLog_zero_iff_torsion {A : AbelianVariety K} (E : VectorExtension A)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] {d : ℕ}
    (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log) (x : E.points) :
    log x = 0 ↔ ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  constructor
  swap
  · rintro ⟨m,hm,hx⟩
    have he := congrArg log hx
    rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul L] at he
    exact (smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
  intro hlog
  obtain ⟨exp, he, h0, ha, hder, han⟩ := VectorExtension.local_exp_all p L E C good
  let i := restrictPoints E.total (fieldPointArrow K L)
  obtain ⟨_,ultra,hc,integral⟩ := local_norm p L
  obtain ⟨s,_,hs0,hst,hts,_,_⟩ := Q484.Local.ambientInverse p E C ultra good
  have ht0 : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    simpa only [hs0] using hts.self_of_nhds
  have hdom : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero i]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  have hinj : ∃ U ∈ 𝓝 (0 : E.ambientPoints L), Set.InjOn (E.ambientCoord C) U := by
    refine ⟨{y | s (E.ambientCoord C y) = y}, hst, ?_⟩
    intro y hy z hz e
    exact Eq.trans (Eq.symm hy) ((congrArg s e).trans hz)
  have hnorm : ∀ y, ParameterLimit (K := L) p (E.ambientCoord C ∘ i) y (log y) := by
    rw [show E.ambientCoord C ∘ i = E.parameterValues C from funext (E.ambientCoord_extend C)]
    exact hn
  have hv := logarithm_on_local_exp p (Fact.out : p.Prime).pos hc integral i exp h0 ha
    (E.ambientCoord C) ht0 _ hder log hnorm
  have him := local_exp_image exp (E.ambientCoord C) he h0
    (E.ambientCoord_continuousAt C 0 hdom) ht0 hinj (han C) hder _ hv
  obtain ⟨H,ho,hsub⟩ := E.regular_open_subgroup_basis p L C good _ him
  obtain ⟨m,hm,hx⟩ := E.cover_open_subgroup p H ho x
  have hy : i (m • x) ∈ H := by rw [map_nsmul]; exact hx
  obtain ⟨z,hz,heq⟩ := hsub hy
  have ez : log (m • x) = z := hz _ heq.symm
  rw [map_nsmul, hlog, smul_zero] at ez
  refine ⟨m,hm,?_⟩
  have hi : Function.Injective i := fieldPoints_injective K L E.total
  apply hi
  rw [← heq, ← ez, h0, map_zero]

theorem nonTorsionLog (A : AbelianVariety K) (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] L] {n : ℕ} (C : A.parameters (Fin n)) (good : A.goodParameters C)
    (log : A.points →+ (Fin n → L)) (hn : A.normalizedLog p C log)
    (x : A.points) (hx : ∀ m : ℤ, m • x = 0 → m = 0) : log x ≠ 0 := by
  intro h
  obtain ⟨m,hm,he⟩ := (extensionLog_zero_iff_torsion A.trivialExtension p C
    (A.trivial_goodParameters C good) log hn x).mp h
  have hz := hx (m : ℤ) (by simpa only [natCast_zsmul] using he)
  exact hm.ne' (by exact_mod_cast hz)

end Q484.Rank
