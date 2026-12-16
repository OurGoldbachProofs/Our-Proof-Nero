import Q484.Curve.StollRationalFiniteKernel
import Q484.Curve.ModelBaseObject
import Q484.Curve.ModelInclusion
import Q484.Curve.ModelEtaleBase
import Q484.Curve.MixedAction
import Q484.Curve.MordellWeilRanks
import Q484.Rank.PolarKernel
import Q484.Rank.TensorLog

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

private theorem finiteKernelRank {G B : Type*} [AddCommGroup G] [AddCommGroup B]
    [Module.Finite ℤ B] (f : G →+ B) [Finite f.ker] :
    finrank ℤ G ≤ finrank ℤ B := by
  rw [← mordell_weil_rank,← mordell_weil_rank B]
  apply LinearMap.finrank_le_finrank_of_injective
    (f := rationalLift ((rationalTensor B).comp f))
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,ha,y,hy⟩ := rationalTensor_denominator x
  have hz := congrArg (rationalLift ((rationalTensor B).comp f)) hy
  rw [map_zsmul,hx,smul_zero,rationalLift_apply,AddMonoidHom.comp_apply] at hz
  obtain ⟨b,hb,hby⟩ := (rationalTensor_eq_zero_iff (f y)).mp hz.symm
  let z : f.ker := ⟨b • y, AddMonoidHom.mem_ker.mpr (by rw [map_zsmul,hby])⟩
  have hk := congrArg f.ker.subtype
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard z))
  rw [map_nsmul,map_zero] at hk
  have ht : rationalTensor G y = 0 := by
    apply (rationalTensor_eq_zero_iff y).mpr
    refine ⟨(Nat.card f.ker : ℤ) * b, mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hb, ?_⟩
    rw [mul_smul]
    change Nat.card f.ker • (b • y) = 0 at hk
    simpa using hk
  rw [ht,← Int.cast_smul_eq_zsmul ℚ] at hy
  exact (smul_eq_zero.mp hy).resolve_left (by exact_mod_cast ha)

theorem stollLowRank {F I : Type} [Field F] [Fintype I] (e : I → ℕ)
    (B₀ : AbelianVariety ℚ) (Bfac : I → AbelianVariety ℚ)
    [∀ i, Module.Finite ℤ (Bfac i).points]
    (P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B₀.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left]
    (d : I → ℕ) {g : ℕ}
    (Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (low : ∀ i, finrank ℤ (Bfac i).points < d i) (hg : 0 < g) :
    finrank ℤ B₀.points < g := by
  classical
  let E := mixedPointEquiv (fun j : Σ i, Fin (e i) => Bfac j.1) P ρ h
  let f := E.toAddMonoidHom.comp (mapPoints B₀ P φ)
  letI := stollRationalFiniteKernel B₀ P φ
  haveI : Finite f.ker := by
    apply Finite.of_injective (fun x : f.ker =>
      (⟨x.val, AddMonoidHom.mem_ker.mpr (E.injective
        ((AddMonoidHom.mem_ker.mp x.property).trans (map_zero E).symm))⟩ :
        (mapPoints B₀ P φ).ker))
    exact fun x y he => Subtype.ext (congrArg (fun t : (mapPoints B₀ P φ).ker => t.val) he)
  refine (finiteKernelRank f).trans_lt ?_
  rw [← mordell_weil_rank, (TensorProduct.piRight ℤ ℚ ℚ
    (fun j : Σ i, Fin (e i) => (Bfac j.1).points)).finrank_eq, Module.finrank_pi_fintype]
  have dim := Jbase.finrank_eq
  rw [Module.finrank_pi,Fintype.card_fin,Module.finrank_pi_fintype] at dim
  have sum : g = ∑ j : Σ i, Fin (e i), d j.1 := by
    rw [Fintype.sum_sigma]
    simpa [Module.finrank_pi_fintype] using dim
  haveI : Nonempty (Σ i, Fin (e i)) := by
    by_contra he
    letI := not_nonempty_iff.mp he
    simp at sum
    omega
  rw [sum]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro j _
  rw [mordell_weil_rank]
  exact low j.1

end Q484.Curve




