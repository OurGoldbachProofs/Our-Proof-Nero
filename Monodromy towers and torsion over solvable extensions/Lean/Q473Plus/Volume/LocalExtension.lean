import Q473Plus.Volume.CartierCover
import Q473Plus.Volume.Extension

namespace Q473Plus.Volume

def Ray.marked (v : Ray) (ε : ℚ) : Prop := by
  classical
  exact ε * v.length < 1 ∧
    (if v.finiteRay then v.e < v.order else ε * v.e * v.length < 1)

noncomputable def Ray.fixedPart (v : Ray) (ε : ℚ) : ℚ := by
  classical
  exact ε * v.e * v.length +
    (if ε * v.length < 1 ∧ v.finiteRay then v.e / v.order else 0)

theorem Ray.fixedPart_enough (v : Ray) (m : ℕ) {ε : ℚ} (hε : 0 ≤ ε)
    (hu : ¬ v.marked ε) : (m : ℚ) ≤ m * v.fixedPart ε := by
  classical
  have h := v.enough m hε
  unfold Ray.marked at hu
  simpa only [Ray.zeros, Ray.fixedPart, if_neg hu, add_zero] using h

namespace Cartier

/-- In the root chart a logarithmic pluriform is regular across t=0
when its coefficient belongs to (t^m). Marked components contribute
the full m-th power of the local Cartier equation. -/
theorem local_extension {R : Type} [CommRing R]
    (v : Ray) {ε : ℚ} (hε : 0 ≤ ε) (m k : ℕ) (t b s : R)
    (hk : (k : ℚ) = m * v.fixedPart ε)
    (hb : t ^ k ∣ b)
    (hs : v.marked ε → ∃ x : R, t ∣ x ∧ x ^ m ∣ s) :
    t ^ m ∣ b * s := by
  by_cases h : v.marked ε
  · obtain ⟨x, hx, hx'⟩ := hs h
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hx m).trans hx') b
  · have hmk : m ≤ k := by
      exact_mod_cast ((v.fixedPart_enough m hε h).trans_eq hk.symm)
    exact dvd_mul_of_dvd_left ((pow_dvd_pow t hmk).trans hb) s

variable {A I ι : Type} [AddCommGroup A] [Module ℂ A]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    (chart : ∀ i, A →ₗ[ℂ] R i) (x : ι → ∀ i, R i)
    (t b : ∀ i, R i) (m : ℕ)

noncomputable def regularForms : Submodule ℂ A :=
  globalVanishing (fun i => (LinearMap.mul ℂ (R i) (b i)).comp (chart i)) t m

/-- All surviving forms land in the regular subspace, including when
the finite set of short rays is empty. -/
theorem surviving_regular (ray : I → Ray) {ε : ℚ} (hε : 0 ≤ ε) (k : I → ℕ)
    (hk : ∀ i, (k i : ℚ) = m * (ray i).fixedPart ε)
    (hb : ∀ i, t i ^ k i ∣ b i)
    (hmark : ∀ i, (ray i).marked ε → ∃ v, t i ∣ x v i) :
    (⨅ v, globalVanishing chart (x v) m) ≤ regularForms chart t b m := by
  intro s hs
  apply (Submodule.mem_iInf _).mpr
  intro i
  refine local_extension (ray i) hε m (k i) (t i) (b i) (chart i s)
    (hk i) (hb i) ?_
  intro hi
  obtain ⟨v, hv⟩ := hmark i hi
  have h := (Submodule.mem_iInf (fun v => globalVanishing chart (x v) m)).mp hs v
  exact ⟨x v i, hv, (Submodule.mem_iInf
    (fun j => vanishing (chart j) (x v j) m)).mp h i⟩

end Cartier
end Q473Plus.Volume
