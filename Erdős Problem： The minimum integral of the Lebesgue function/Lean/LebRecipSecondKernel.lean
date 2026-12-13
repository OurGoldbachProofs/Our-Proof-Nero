import LebBase
open Real
open scoped Real ComplexConjugate
noncomputable section
namespace Leb
namespace ReciprocalB
variable {n : ℕ}

lemma cis_norm (t : ℝ) : ‖cis t‖ = 1 := by simp [cis,Complex.norm_exp]
lemma cis_conj (t : ℝ) : conj (cis t) = cis (-t) := by
  simp [cis, ← Complex.exp_conj]
lemma cis_add (t s : ℝ) : cis (t+s) = cis t * cis s := by
  simp [cis, add_mul, Complex.exp_add]

lemma kernel_split {ρ : ℝ} (hr : 0 < ρ) (hlt : ρ < 1) (t s : ℝ) :
    (poisson ρ (t-s) : ℂ) =
      1 / (1 - ρ * cis t * cis (-s)) -
      1 / (1 - (conj (ρ * cis t))⁻¹ * cis (-s)) := by
  let z := (ρ : ℂ) * cis t * cis (-s)
  have hz : ‖z‖ = ρ := by simp [z, cis_norm, abs_of_pos hr]
  have ne : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hr : 0 < ‖z‖)
  have ne' : conj z ≠ 0 := by simpa using ne
  have h1 : 1 - z ≠ 0 := by
    intro h; rw [← sub_eq_zero.mp h,norm_one] at hz; linarith
  have h2 : 1 - conj z ≠ 0 := by
    intro h; apply h1; simpa using congrArg (conj : ℂ → ℂ) h
  have rev : (conj (ρ * cis t))⁻¹ * cis (-s) = (conj z)⁻¹ := by
    simp [z, cis, ← Complex.exp_conj, ← Complex.exp_neg, mul_comm]
  have prod : z * conj z = (ρ : ℂ)^2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_cast
  have sm : z + conj z = 2 * (ρ : ℂ) * Real.cos (t-s) := by
    rw [Complex.add_conj]
    dsimp [z]
    rw [mul_assoc,← cis_add,← sub_eq_add_neg]
    simp [cis,Complex.exp_re]
    ring
  rw [rev]
  unfold poisson
  push_cast at sm ⊢
  rw [← prod, ← sm]
  change _ = 1 / (1-z) - _
  have h3 : 1 - (z + conj z) + z * conj z = (1-z)*(1-conj z) := by ring
  rw [h3]
  have h4 : 1 - (conj z)⁻¹ = -(1-conj z) / conj z := by field_simp; ring
  rw [h4,div_div_eq_mul_div]
  field_simp
  ring

theorem bound {x : Fin n → ℝ} (hn : 2 ≤ n) (hr : 0 < r n) (hlt : r n < 1) (t : ℝ)
    (hi : ∀ z : ℂ, z ≠ 0 → F x z = z^(2*n) * F x z⁻¹)
    (hc : ∀ z : ℂ, F x (conj z) = conj (F x z))
    (hf : ∀ z : ℂ, ‖z‖ < 1 → F x z ≠ 0)
    (frac : ∃ c : Fin n × Bool → ℂ, (∀ j, ‖c j‖ = atom x j) ∧
      ∀ z : ℂ, F x z ≠ 0 → (1-z^2)/F x z = ∑ j,c j * (1/(1-z*cis (-phi x j)))) :
    (1-r n^(2*n-2))*‖1-((r n : ℂ)*cis t)^2‖ / (2 * π * ‖F x ((r n : ℂ)*cis t)‖) ≤ smoothB x t := by
  let z := (r n : ℂ) * cis t
  have hz : ‖z‖ = r n := by simp [z,cis_norm,abs_of_pos hr]
  have nz : z ≠ 0 := norm_pos_iff.mp (by rwa [hz])
  have nz' : conj z ≠ 0 := by simpa using nz
  have fz := hf z (by rwa [hz])
  have fw : F x (conj z)⁻¹ ≠ 0 := by
    intro he
    have h := hi (conj z) nz'
    rw [hc,he,mul_zero] at h
    exact fz (by simpa using h)
  obtain ⟨c,cn,fr⟩ := frac
  let R := fun u : ℂ => (1-u^2)/F x u
  have rev : R (conj z)⁻¹ = -(conj z)^(2*n-2) * conj (R z) := by
    unfold R
    rw [map_div₀,map_sub,map_one,map_pow,← hc,hi _ nz',
      show (conj z)^(2*n) = (conj z)^(2*n-2)*(conj z)^2 by rw [← pow_add]; congr 1; omega]
    field_simp
    ring
  have eq : R z - R (conj z)⁻¹ = ∑ j, c j * (poisson (r n) (t-phi x j) : ℂ) := by
    unfold R
    rw [fr _ fz,fr _ fw, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [kernel_split hr hlt, mul_sub]
  have tri := norm_sub_norm_le (R z) (R (conj z)⁻¹)
  rw [eq,rev,norm_mul,norm_neg,norm_pow,Complex.norm_conj,hz,Complex.norm_conj] at tri
  have h := tri.trans (norm_sum_le _ _)
  have goal : (1-r n^(2*n-2))*‖R z‖ ≤ ∑ j, poisson (r n) (t-phi x j) * atom x j := by
    rw [sub_mul,one_mul]
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    have hp : 0 ≤ poisson (r n) (t-phi x j) := by
      unfold poisson
      exact div_nonneg (by nlinarith) (by nlinarith [Real.cos_le_one (t-phi x j),sq_nonneg (1-r n)])
    rw [norm_mul,cn,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,mul_comm]
  unfold R at goal
  rw [norm_div, ← mul_div_assoc] at goal
  unfold smoothB
  rw [mul_comm (2*π), ← div_div,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right goal (by positivity)
#print axioms bound
end ReciprocalB
end Leb
