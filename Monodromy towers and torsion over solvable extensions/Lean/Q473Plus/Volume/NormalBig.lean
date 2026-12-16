import Q473Plus.Volume.FiniteCenters
import Q473Plus.Volume.Descent

namespace Q473Plus.Volume
open Filter Topology Module

variable {A M I G H : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [Group G] [Group H] {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]

/-- Rational log forms after removing the common mεD factor. On the
normal model the extension test is imposed at each prime divisor. -/
def normalSections (chart : ∀ i, M →ₗ[ℂ] R i) (y : ∀ i, R i) :
    Submodule ℂ M where
  carrier := {s | ∀ i, y i ∣ chart i s}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x z hx hz i
    rw [map_add]
    exact dvd_add (hx i) (hz i)
  smul_mem' := by
    intro c x hx i
    rw [map_smul, Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hx i) _

open scoped Classical

noncomputable def correction (reduction : G →* H)
    (T : I → G) (short : I → Prop) (sheet : I → H) (z : ∀ i, R i) (m : ℕ)
    (i : I) : R i :=
  if short i ∧ IsOfFinOrder (T i) then
    (z i ^ Function.minimalPeriod (Equiv.mulLeft (reduction (T i))) (sheet i)) ^
      (m / orderOf (T i)) else 1

noncomputable def normalInjection (reduction : G →* H)
    (torsionFree : ∀ g : G, reduction g = 1 → IsOfFinOrder g → g = 1)
    (T : I → G) (short : I → Prop) (sheet : I → H) (z : ∀ i, R i) (m : ℕ)
    (hm : ∀ i, short i → IsOfFinOrder (T i) → orderOf (T i) ∣ m)
    (chart : ∀ i, M →ₗ[ℂ] R i) (pull : A →ₗ[ℂ] M)
    (regular : ∀ i, short i → IsOfFinOrder (T i) → ∀ s, z i ^ m ∣ chart i (pull s)) :
    A →ₗ[ℂ] normalSections chart (correction reduction T short sheet z m) := by
  refine pull.codRestrict _ ?_
  intro s i
  unfold correction
  split
  · rename_i h
    obtain ⟨b, hb⟩ := regular i h.1 h.2 s
    rw [hb]
    exact finite_normal_correction_dvd reduction torsionFree (T i) h.2 (sheet i)
      m (hm i h.1 h.2) (z i) b
  · exact one_dvd _

theorem big_from_normal_sections {Y V : ℕ → Type}
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℂ (Y k)] [∀ k, FiniteDimensional ℂ (Y k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)] [∀ k, FiniteDimensional ℂ (V k)]
    (inc : ∀ k, Y k →ₗ[ℂ] V k) (hi : ∀ k, Function.Injective (inc k))
    {scale : ℕ → ℝ} (hs : ∀ k, 0 ≤ scale k)
    {growth base : ℝ} {d : ℕ} (hg : 0 < growth)
    (source : Tendsto (fun k => scale k * finrank ℂ (Y k)) atTop (𝓝 growth))
    (pull : Tendsto (fun k => scale k * finrank ℂ (V k)) atTop (𝓝 ((d : ℝ) * base))) :
    0 < base := by
  refine big_of_growth_injection hg source pull (Eventually.of_forall fun k => ?_)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    LinearMap.finrank_le_finrank_of_injective (hi k)) (hs k)

end Q473Plus.Volume
