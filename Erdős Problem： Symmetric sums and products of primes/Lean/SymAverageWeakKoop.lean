import Mathlib
open MeasureTheory Filter
namespace Sym.Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem koop (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x = x) :
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ,
      (∀ n : ℕ, ∀ f : Lp ℂ 2 μ, ∀ᵐ x ∂μ, ((U^n) f) x = f (T n x)) ∧
      (∀ n : ℕ, ∀ f : Lp ℂ 2 μ, ∀ᵐ x ∂μ, ((U.symm^n) f) x = f (T (-↑n) x)) := by
  let V (i : ℤ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (T i) (hT i)
  have act (i : ℤ) (f : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, V i f x = f (T i x) :=
    Lp.coeFn_compMeasurePreserving f (hT i)
  have cancel (i : ℤ) (f : Lp ℂ 2 μ) : V (-i) (V i f) = f := by
    apply Lp.ext
    filter_upwards [act (-i) (V i f), (hT (-i)).quasiMeasurePreserving.ae (act i f)] with x hx hy
    rw [hx, hy, grp, add_neg_cancel, idT]
  let U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { V 1 with
      invFun := V (-1)
      left_inv := cancel 1
      right_inv := by intro f; simpa using cancel (-1) f }
  have powers (W : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (i : ℤ)
      (h : ∀ f : Lp ℂ 2 μ, W f = V i f) (n : ℕ) (f : Lp ℂ 2 μ) :
      ∀ᵐ x ∂μ, ((W^n) f) x = f (T (n*i) x) := by
    induction n with
    | zero => simp [idT]
    | succ n ih =>
      rw [pow_succ']
      change ∀ᵐ x ∂μ, W ((W^n) f) x = _
      rw [h]
      filter_upwards [act i ((W^n) f), (hT i).quasiMeasurePreserving.ae ih] with x hx hy
      rw [hx, hy, grp]
      simp [add_mul]
  exact ⟨U,fun n f => by simpa using powers U 1 (fun _ => rfl) n f,
    fun n f => by simpa using powers U.symm (-1) (fun _ => rfl) n f⟩
#print axioms koop
end Sym.Average
#check MeasureTheory.Lp.compMeasurePreservingₗᵢ
#check MeasureTheory.Lp.coeFn_compMeasurePreserving
