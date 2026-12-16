import Q484.Readout.RowOrbitLetter

namespace Q484.Local
open Q484.Readout Q484.Arch Q484.Smooth MvPolynomial

theorem letterIdentity {σ F X Y : Type} [Field F] [DecidableEq X] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (e : Y ≃ X × ↥S) (p : Equiv.Perm X)
    (i : F) (bits D : ℕ) (rad : X → (F →+* ℂ) → ℝ)
    (chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ) (U : Matrix Y Y F)
    (hU : jetPresentation S e p i bits D rad chart U)
    (ρ : F →+* ℂ) (hr : ∀ x, 0 < rad x ρ)
    (actual : MvPolynomial σ F → X → (Fin d → ℕ) → F)
    (hactual : ∀ q : MvPolynomial σ F, q.totalDegree ≤ D →
      ∀ x (v : Fin d → ℂ), (∀ l, ‖v l‖ = 1) →
      HasSum (fun k => ρ (actual q x k) * (rad x ρ : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (chart x ρ v) (MvPolynomial.map ρ q))) :
    ∃ q : MvPolynomial σ F, U = shiftedJet S e p (actual q) ∧ q.totalDegree ≤ D ∧
      ∀ j, ∃ l n : ℤ, (2 : F)^bits * q.coeff j = (l : F) + (n : F) * i := by
  obtain ⟨a,q,hu,hd,hden,ha⟩ := hU
  refine ⟨q, ?_, hd, hden⟩
  have he : a = actual q := by
    funext x k
    let b := fun t : Fin d → ℕ =>
      (ρ (a x t) - ρ (actual q x t)) * (rad x ρ : ℂ) ^ (∑ l, t l)
    have hs (v : Fin d → ℂ) (hv : ∀ l, ‖v l‖ = 1) :
        HasSum (fun t => b t * ∏ l, v l ^ t l) (0 : ℂ) := by
      simpa only [b, sub_mul, sub_self, Pi.sub_apply] using
        (ha x ρ v hv).sub (hactual q hd x v hv)
    have hc : Summable (fun t => ‖b t‖) := by
      simpa using (hs (fun _ => 1) (by simp)).summable.norm
    have hb := polycircle_series_coeff_le b k (fun _ => 0) hc hs
      (show ∀ v : Fin d → ℂ, (∀ l, ‖v l‖ = 1) → ‖(0 : ℂ)‖ ≤ 0 from by simp)
    have hz : b k = 0 := norm_le_zero_iff.mp hb
    have hn : (rad x ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr x).ne'
    exact ρ.injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hn)))
  rw [he] at hu
  exact hu

end Q484.Local
