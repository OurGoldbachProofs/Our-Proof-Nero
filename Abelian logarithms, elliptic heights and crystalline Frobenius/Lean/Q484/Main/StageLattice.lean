import Q484.Main.StageChoice
import Q484.Stopping.Saturated

namespace Q484.Main
open Q484.Stopping Q484.Readout

variable {κ : Type} [Fintype κ]

def integralSolutions (F : Set (κ → ℤ)) : Submodule ℤ (κ → ℤ) where
  carrier := {x | ∀ f ∈ F, ∑ i, f i * x i = 0}
  zero_mem' := by intro f _; simp
  add_mem' := by
    intro x y hx hy f hf
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx f hf, hy f hf, add_zero]
  smul_mem' := by
    intro z x hx f hf
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      _ = z * ∑ i, f i * x i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := by rw [hx f hf, mul_zero]

theorem integralSolutions_iff (F : Set (κ → ℤ)) (v : κ → ℤ) :
    v ∈ integralSolutions F ↔ ∀ f ∈ F, ∑ i, f i * v i = 0 := Iff.rfl

theorem integralSolutions_complex (F : Set (κ → ℤ)) (v : κ → ℤ) :
    v ∈ integralSolutions F ↔ (fun i => (v i : ℂ)) ∈ equationSpace ℂ F := by
  simp only [integralSolutions_iff, equationSpace_iff, integralForm_int_cast, Int.cast_eq_zero]

theorem small_form_integral (F : Set (κ → ℤ)) (f : κ → ℤ)
    (h : ∀ v ∈ equationSpace ℂ F, integralForm ℂ f v = 0) :
    ∀ v ∈ integralSolutions F, ∑ i, f i * v i = 0 := by
  intro v hv
  simpa only [integralForm_int_cast, Int.cast_eq_zero] using
    h _ ((integralSolutions_complex F v).mp hv)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Use the largest earlier height, without charging the larger height of
the new test. The basis spans the full integral lattice and the rational space. -/
theorem stage_lattice (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (d : ℕ) (hd : d = Fintype.card (Fin k → Letter ι)) (size : ℕ → ℕ)
    (H : ℕ → ℕ → ℤ) (n j R : ℕ) (hr : 1 ≤ R) (hb : ∀ l < j, H n l ≤ (R : ℤ)) :
    let F := stageSystem k τ U b d size H n j
    ∃ r m : ℕ, r + m = d ∧ ∃ B : Module.Basis (Fin m) ℤ (integralSolutions F),
      (∀ i y, |(B i : (Fin k → Letter ι) → ℤ) y| ≤ (r.factorial : ℤ) * (R : ℤ)^r * m) ∧
      equationSpace ℚ F = Submodule.span ℚ
        (Set.range fun i => fun y => ((B i : (Fin k → Letter ι) → ℤ) y : ℚ)) := by
  intro F
  have hR (f) (hf : f ∈ F) (y) : (f y).natAbs ≤ R := by
    rcases hf with hs | ⟨l,hl,hf,_⟩
    · exact (symmetric_form_bound hs y).trans hr
    · have hh : ((f y).natAbs : ℤ) ≤ (R : ℤ) := by
        rw [Int.natCast_natAbs]
        exact (hf y).trans (hb l hl)
      exact_mod_cast hh
  obtain ⟨r,m,hm,B,hB⟩ := saturatedBasis F _ R (integralSolutions_iff F) hR
  exact ⟨r,m,hm.trans hd.symm,B,hB,saturatedSpan F _ (integralSolutions_iff F) B⟩

end Q484.Main

