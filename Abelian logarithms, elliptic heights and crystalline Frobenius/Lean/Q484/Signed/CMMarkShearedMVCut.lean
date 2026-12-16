import Q484.Signed.CMMarkShearedJet
import Q484.Signed.CMMarkShearMonomial
import Q484.Signed.CMMarkShearMVNorm

namespace Q484.Signed

variable {K ι : Type} [NormedField K] [IsUltrametricDist K] [Fintype ι] [DecidableEq ι]

noncomputable def cmShearEntry (P : ι → Polynomial (MvPolynomial ι K))
    (t u : ι → ℕ) (k : ℕ) : K :=
  ((∏ i, (P i)^(t i)).coeff k).coeff (Finsupp.equivFunOnFinite.symm u)

theorem cm_sheared_mv_cut (P : ι → Polynomial (MvPolynomial ι K))
    (S : Finset (ι → ℕ)) (a : ℕ → (ι → ℕ) → K) (J L : ℕ)
    {A B r : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hS : ∀ t ∈ S, ∑ i, t i ≤ J) (hd : ∀ i, (P i).natDegree ≤ 2)
    (hx : ∀ i, (P i).eval 1 = MvPolynomial.X i)
    (hn : ∀ i k d, ‖((P i).coeff k).coeff d‖ ≤ B)
    (ha : ∀ h t, t ∈ S → ‖a h t‖ ≤ A*r^h)
    (u : ι → ℕ) (hu : u ∈ S) (v : K) (hs : HasSum (fun h => a h u) v) :
    ‖v - cmShearedCut (fun h k => ∑ t ∈ S, a h t * cmShearEntry P t u k) J L‖ ≤
      A * B^J * r^(L+1-2*J) := by
  have hB₀ := zero_le_one.trans hB
  refine cm_sheared_jet_cut S a (cmShearEntry P) J L hA (pow_nonneg hB₀ _) hr hr'
    ha ?_ ?_ u hu v hs
  · intro t ht u _ k _
    exact (cm_mark_shear_mv_norm P t hB₀ hn k _).trans
      (pow_le_pow_right₀ hB (hS t ht))
  · intro t ht u _
    unfold cmShearEntry
    rw [cm_shear_monomial_coeff_sum P t _ hd hx (hS t ht)]
    by_cases e : t = u
    · subst t; simp
    · rw [ite_eq_right (fun h => e (Finsupp.equivFunOnFinite.symm.injective h.symm)), ite_eq_right e]

end Q484.Signed
