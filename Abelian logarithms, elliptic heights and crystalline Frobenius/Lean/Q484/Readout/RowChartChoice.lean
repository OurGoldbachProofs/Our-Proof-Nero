import Q484.Readout.RowGalois

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry

set_option maxHeartbeats 2000000 in
theorem rowChartChoice {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N d : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    {r W : FullGrid (Fin n) N → (L →+* ℂ) → ℝ}
    (hr : ∀ x ψ, 0 ≤ r x ψ) (hr' : ∀ x ψ, r x ψ ≤ 1) (hW : ∀ x ψ, 2 ≤ W x ψ)
    (ht : ∀ x (hx : chartKeep C Q label x) (ψ : L →+* ℂ) j u (w : Fin n → ℂ), ‖w‖ ≤ r x ψ →
      ∃ z, HasSum (fun k => ψ (sectionJet C D (gridBlock Q label x j) (hx j) (C.coord u) k) *
        ∏ l, w l ^ k l) z ∧ ‖z‖ ≤ W x ψ) :
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      (∀ x, ¬chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) → z x ψ v = 0) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (r x ψ : ℂ) * v i) ∧
      (∀ x (hx : chartKeep C Q label x) (ψ : L →+* ℂ) (v : Fin d → ℂ) j u, (∀ i, ‖v i‖ = 1) →
        HasSum (fun k => ψ (sectionJet C D (gridBlock Q label x j) (hx j) (C.coord u) k) *
          ∏ l, ((r x ψ : ℂ) * v (e j l)) ^ k l) (z x ψ v (.inr (j,u)))) ∧
      ∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ W x ψ := by
  classical
  have hdir (x : FullGrid (Fin n) N) (ψ : L →+* ℂ) (v : Fin d → ℂ) (hv : ∀ l, ‖v l‖ = 1) (j : Option (Fin n)) :
      ‖fun l => (r x ψ : ℂ) * v (e j l)‖ ≤ r x ψ := by
    apply (pi_norm_le_iff_of_nonneg (hr x ψ)).mpr
    intro l
    simp [norm_mul, hv, abs_of_nonneg (hr x ψ)]
  choose f hf using ht
  let z := fun (x : FullGrid (Fin n) N) (ψ : L →+* ℂ) (v : Fin d → ℂ) =>
    if hx : chartKeep C Q label x then
      if hv : ∀ l, ‖v l‖ = 1 then
        Sum.elim (fun _ : Unit => (x.1.val : ℂ) / N + (r x ψ : ℂ) * v i)
          (fun q : Option (Fin n) × ρ => f x hx ψ q.1 q.2 _ (hdir x ψ v hv q.1))
      else 0
    else 0
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro x hx ψ v hv
    simp [z,hx]
  · intro x hx ψ v hv
    simp [z,hx,hv]
  · intro x hx ψ v j u hv
    simpa [z,hx,hv] using (hf x hx ψ j u _ (hdir x ψ v hv j)).1
  · intro x ψ v hv l
    by_cases hx : chartKeep C Q label x
    · rcases l with (_ | ⟨j,u⟩)
      · simp only [z, dif_pos hx, dif_pos hv, Sum.elim_inl]
        apply (norm_add_le _ _).trans
        rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr x ψ), hv, mul_one]
        have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
        have hj : (x.1.val : ℝ) / N ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast x.1.isLt.le)
        linarith [hr' x ψ, hW x ψ]
      · simpa [z,hx,hv] using (hf x hx ψ j u _ (hdir x ψ v hv j)).2
    · simp [z,hx,show 0 ≤ W x ψ by linarith [hW x ψ]]

end Q484.Readout


