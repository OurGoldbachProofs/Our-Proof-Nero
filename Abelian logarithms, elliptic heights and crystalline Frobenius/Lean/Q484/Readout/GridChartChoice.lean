import Q484.Readout.SectionProduct
import Q484.Readout.GaloisJet

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth

theorem gridChartChoice {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N d : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (keep : FullGrid (Fin n) N → Prop)
    (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    {r W : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hW : 2 ≤ W)
    (ht : ∀ x, keep x → ∀ ψ j u (w : Fin n → ℂ), ‖w‖ ≤ r →
      ∃ z, sectionTube C c good ψ (gridBlock Q label x j) (C.coord u) w z ∧ ‖z‖ ≤ W) :
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      (∀ x, ¬keep x → ∀ ψ v, (∀ l, ‖v l‖ = 1) → z x ψ v = 0) ∧
      (∀ x, keep x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (r : ℂ) * v i) ∧
      (∀ x, keep x → ∀ ψ v j u, (∀ l, ‖v l‖ = 1) →
        sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (r : ℂ) * v (e j l)) (z x ψ v (.inr (j,u)))) ∧
      ∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ W := by
  classical
  have hdir (v : Fin d → ℂ) (hv : ∀ l, ‖v l‖ = 1) (j : Option (Fin n)) :
      ‖fun l => (r : ℂ) * v (e j l)‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro l
    simp [norm_mul, hv, abs_of_nonneg hr]
  choose f hf using ht
  let z := fun (x : FullGrid (Fin n) N) (ψ : L →+* ℂ) (v : Fin d → ℂ) =>
    if hx : keep x then
      if hv : ∀ l, ‖v l‖ = 1 then
        Sum.elim (fun _ : Unit => (x.1.val : ℂ) / N + (r : ℂ) * v i)
          (fun q : Option (Fin n) × ρ => f x hx ψ q.1 q.2 _ (hdir v hv q.1))
      else 0
    else 0
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro x hx ψ v hv
    simp [z,hx]
  · intro x hx ψ v hv
    simp [z,hx,hv]
  · intro x hx ψ v j u hv
    simpa [z,hx,hv] using (hf x hx ψ j u _ (hdir v hv j)).1
  · intro x ψ v hv l
    by_cases hx : keep x
    · rcases l with (_ | ⟨j,u⟩)
      · simp only [z, dif_pos hx, dif_pos hv, Sum.elim_inl]
        apply (norm_add_le _ _).trans
        rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hv, mul_one]
        have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
        have hj : (x.1.val : ℝ) / N ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast x.1.isLt.le)
        linarith
      · simpa [z,hx,hv] using (hf x hx ψ j u _ (hdir v hv j)).2
    · simp [z,hx,show 0 ≤ W by linarith]

end Q484.Readout

