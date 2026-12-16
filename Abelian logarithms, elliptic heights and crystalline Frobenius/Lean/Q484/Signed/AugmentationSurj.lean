import Q484.Signed.AugmentationFinite

namespace Q484.Signed
open PowerSeries

theorem padicFreeProjection (p : ℕ) [Fact p.Prime] {Q : Type*} [AddCommGroup Q]
    [Module ℤ_[p] Q] [Module.Finite ℤ_[p] Q] {r : ℕ}
    (hr : r ≤ Module.finrank ℤ_[p] Q) :
    ∃ f : Q →ₗ[ℤ_[p]] (Fin r → ℤ_[p]), Function.Surjective f := by
  classical
  let N := Submodule.torsion ℤ_[p] Q
  have hz : Module.rank ℤ_[p] N = 0 := by
    by_contra hn
    obtain ⟨f,hf⟩ := Module.one_le_rank_iff.mp (Cardinal.one_le_iff_ne_zero.mpr hn)
    obtain ⟨c,hc⟩ := (Submodule.mem_torsion_iff (R := ℤ_[p]) (f 1).val).mp (f 1).property
    have he : f ((c : ℤ_[p]) • (1 : ℤ_[p])) = f 0 := by
      rw [map_smul, map_zero]
      exact Subtype.ext hc
    exact nonZeroDivisors.ne_zero c.property (by simpa using hf he)
  have hr' : r ≤ Module.finrank ℤ_[p] (Q ⧸ N) := by
    have hn : Module.finrank ℤ_[p] N = 0 := by simp [Module.finrank,hz]
    have h := N.finrank_quotient_add_finrank
    rw [hn, add_zero] at h
    rwa [h]
  let e := (Module.finBasis ℤ_[p] (Q ⧸ N)).equivFun
  let j : Fin r → Fin (Module.finrank ℤ_[p] (Q ⧸ N)) := Fin.castLE hr'
  let F : Q →ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
    { toFun := fun q i => e (N.mkQ q) (j i)
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro a x; funext i; simp }
  refine ⟨F, ?_⟩
  intro v
  let w : Fin (Module.finrank ℤ_[p] (Q ⧸ N)) → ℤ_[p] :=
    fun i => if h : i.val < r then v ⟨i.val, h⟩ else 0
  obtain ⟨q, hq⟩ := N.mkQ_surjective (e.symm w)
  refine ⟨q, ?_⟩
  funext i
  change e (N.mkQ q) (j i) = v i
  rw [hq, e.apply_symm_apply]
  simp [w, j, i.isLt]

theorem augmentationSurj (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] [Module (PowerSeries ℤ_[p]) M]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M]
    (E : M →ₗ[ℤ_[p]] M) (hE : ∀ x, E x = (X : PowerSeries ℤ_[p]) • x)
    {r : ℕ} (hr : r ≤ Module.finrank ℤ_[p] (M ⧸ LinearMap.range E)) :
    ∃ f : M →ₗ[PowerSeries ℤ_[p]]
      (Fin r → (PowerSeries ℤ_[p] ⧸ Ideal.span {(X : PowerSeries ℤ_[p])})),
      Function.Surjective f := by
  haveI := (augmentationFinite p E hE).2
  obtain ⟨f, hf⟩ := padicFreeProjection p hr
  let I := Ideal.span {(X : PowerSeries ℤ_[p])}
  let q := Ideal.Quotient.mk I
  let π := E.range.mkQ
  have he (a : PowerSeries ℤ_[p]) : q (C (constantCoeff a)) = q a := by
    symm
    rw [← sub_eq_zero, ← map_sub]
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    rw [show I = Ideal.span {(X : PowerSeries ℤ_[p])} from rfl,
      Ideal.mem_span_singleton, X_dvd_iff]
    simp
  have hs (a : PowerSeries ℤ_[p]) (x : M) : π (a • x) = constantCoeff a • π x := by
    obtain ⟨b, hb⟩ := X_dvd_iff.mpr (show constantCoeff (a - C (constantCoeff a)) = 0 by simp)
    rw [← map_smul, ← IsScalarTower.algebraMap_smul (PowerSeries ℤ_[p]) (constantCoeff a) x]
    change π (a • x) = π (C (constantCoeff a) • x)
    rw [← sub_eq_zero, ← map_sub, ← sub_smul, hb, mul_smul, ← hE]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
  let F : M →ₗ[PowerSeries ℤ_[p]] (Fin r → (PowerSeries ℤ_[p] ⧸ I)) :=
    { toFun := fun x i => q (C (f (π x) i))
      map_add' := by intro x y; funext i; simp
      map_smul' := by
        intro a x
        funext i
        change q (C (f (π (a • x)) i)) = a • q (C (f (π x) i))
        rw [hs, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, he]
        rfl }
  refine ⟨F, ?_⟩
  intro v
  choose a ha using fun i => Ideal.Quotient.mk_surjective (v i)
  obtain ⟨y, hy⟩ := hf (fun i => constantCoeff (a i))
  obtain ⟨x, hx⟩ := E.range.mkQ_surjective y
  refine ⟨x, ?_⟩
  funext i
  change q (C (f (E.range.mkQ x) i)) = v i
  rw [hx, hy]
  exact (he (a i)).trans (ha i)

end Q484.Signed
