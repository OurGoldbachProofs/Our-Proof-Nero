import Q484.Mixed.DenseMultiple
import Q484.Mixed.VectorPoints
import Q484.Mixed.NormalizeCompletion

open Q484.Geometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem choose_mark {K F T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (milne : A.MilneFiniteFlat)
    (R : E.points) (dense : DenseRange (fun m : ℤ =>
      pointSupport A.variety (m • E.project (fieldSource K) R).toMul))
    (B : Type) [NontriviallyNormedField B] [CharZero B]
    [ProperSpace B] [NormedAlgebra B F] [IsScalarTower ℚ B F]
    {p : ℕ} (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (embed : K →+* F) (logp : Kˣ →* Multiplicative F)
    (u : Kˣ) (hu : (u : K) = p) (hlog : logp u = 1) (a : T → Kˣ)
    (hind : independentModP u a)
    (d : ℕ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ d ∣ k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      ∀ i, ‖embed (M.2.toMul i : K) - 1‖ < ε ∧
        logp (M.2.toMul i) = (logp (a i)) ^ (e * k) := by
  obtain ⟨e, he, v, hv, hi, k, hk, hdv, hnear⟩ :=
    normalize_in_completion B hp hsmall embed logp u hu hlog a hind d hd ε hε
  refine ⟨e, k, he, hk, hdv, v, ((e * k) • R,
    Additive.ofMul (fun i => (a i ^ e / u ^ v i) ^ k)), rfl, ?_, hv, hi, rfl, ?_⟩
  · simp only [map_nsmul]
    exact dense_multiple A milne _ dense _ (Nat.mul_pos he hk)
  · intro i
    refine ⟨?_, (hnear i).2⟩
    change ‖embed (((a i ^ e / u ^ v i) ^ k : Kˣ) : K) - 1‖ < ε
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact (hnear i).1

end Q484.Mixed

