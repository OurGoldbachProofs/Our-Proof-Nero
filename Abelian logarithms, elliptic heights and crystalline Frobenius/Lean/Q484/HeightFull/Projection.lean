import Mathlib

namespace Q484.Height
open scoped nonZeroDivisors
noncomputable section

variable {p : ℕ} [Fact p.Prime] {I T Y : Type*}
  [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup Y] [Module ℤ_[p] Y]
  (φ : ((Option I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y)

def kernelTail : LinearMap.ker φ →ₗ[ℤ_[p]] (I → ℤ_[p]) where
  toFun z i := z.val.1 (some i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype I]

/-- Projecting away the first free generator and the global torsion gives a full
lattice. The denominator for the logarithms is uniform in the target vector. -/
theorem kernelTail_full (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (q : Option I → ℚ_[p]) (a : ℕ)
    (ht : Function.Injective (fun t : T => φ (0,t)))
    (hk : ∀ y, log y = 0 → (p : ℤ_[p]) ^ a • y = 0)
    (hq : ∀ x t, log (φ (x,t)) = ∑ i, q i * algebraMap ℤ_[p] ℚ_[p] (x i))
    (hn : q none ≠ 0) :
    Function.Injective (kernelTail φ) ∧
      ∃ b : ℕ, ∀ x : I → ℤ_[p], (p : ℤ_[p]) ^ b • x ∈ LinearMap.range (kernelTail φ) := by
  have hinj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) :=
    IsFractionRing.injective ℤ_[p] ℚ_[p]
  constructor
  · rintro ⟨⟨x,t⟩,hx⟩ ⟨⟨y,s⟩,hy⟩ he
    change φ (x,t) = 0 at hx
    change φ (y,s) = 0 at hy
    have he' : ∀ i, x (some i) = y (some i) := fun i => congrFun he i
    have hl := (hq x t).symm.trans ((congrArg log (hx.trans hy.symm)).trans (hq y s))
    rw [Fintype.sum_option, Fintype.sum_option] at hl
    simp only [he'] at hl
    have hxy : x = y := by
      funext i
      cases i with
      | none => exact hinj (mul_left_cancel₀ hn (add_right_cancel hl))
      | some i => exact he' i
    subst y
    have hts : t = s := by
      apply ht
      change φ (0,t) = φ (0,s)
      apply add_left_cancel (a := φ (x,0))
      rw [← map_add, ← map_add]
      simpa using hx.trans hy.symm
    subst s
    rfl
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (ℤ_[p])⁰ Finset.univ q
  have hd' : ∀ i, ∃ c : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] c =
      algebraMap ℤ_[p] ℚ_[p] d.val * q i := by
    intro i
    obtain ⟨c,hc⟩ := hd i (Finset.mem_univ _)
    rw [Algebra.smul_def] at hc
    exact ⟨c,hc⟩
  choose c hc using hd'
  have hdn := (map_ne_zero_iff (algebraMap ℤ_[p] ℚ_[p]) hinj).mpr
    (nonZeroDivisors.ne_zero d.property)
  have hcn : c none ≠ 0 := by
    intro hz
    exact mul_ne_zero hdn hn ((hc none).symm.trans (by rw [hz,map_zero]))
  let u := PadicInt.unitCoeff hcn
  have hu : (↑u⁻¹ : ℤ_[p]) * c none = (p : ℤ_[p]) ^ (c none).valuation := by
    calc
      _ = (↑u⁻¹ : ℤ_[p]) * (↑u * (p : ℤ_[p]) ^ (c none).valuation) :=
        congrArg ((↑u⁻¹ : ℤ_[p]) * ·) (PadicInt.unitCoeff_spec hcn)
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨a + (c none).valuation, ?_⟩
  intro x
  let z : Option I → ℤ_[p] := fun i =>
    i.elim (-(∑ j, c (some j) * x j)) (fun j => c none * x j)
  have hz : ∑ i, c i * z i = 0 := by
    rw [Fintype.sum_option]
    change c none * (-(∑ j, c (some j) * x j)) +
      (∑ j, c (some j) * (c none * x j)) = 0
    rw [mul_neg, Finset.mul_sum]
    have e : (∑ j, c none * (c (some j) * x j)) = ∑ j, c (some j) * (c none * x j) :=
      Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [e, neg_add_cancel]
  have hl : log (φ (z,0)) = 0 := by
    apply mul_left_cancel₀ hdn
    rw [hq, Finset.mul_sum, mul_zero]
    simpa only [map_sum, map_mul, hc, mul_assoc, map_zero] using
      congrArg (algebraMap ℤ_[p] ℚ_[p]) hz
  refine ⟨⟨(p : ℤ_[p]) ^ a • ((↑u⁻¹ : ℤ_[p]) • (z,(0 : T))), ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, map_smul, map_smul, smul_comm, hk _ hl, smul_zero]
  · funext i
    change (p : ℤ_[p]) ^ a * ((↑u⁻¹ : ℤ_[p]) * (c none * x i)) =
      (p : ℤ_[p]) ^ (a + (c none).valuation) * x i
    rw [← mul_assoc (↑u⁻¹ : ℤ_[p]), hu, pow_add, mul_assoc]

end
end Q484.Height


