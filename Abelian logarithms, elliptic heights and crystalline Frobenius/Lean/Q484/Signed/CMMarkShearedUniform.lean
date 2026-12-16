import Q484.Signed.CMMarkShearedBound
import Q484.Signed.CMMarkShearedActual

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial

theorem cm_sheared_uniform {F I T Z V : Type} [Field F] [NumberField F] [Finite V] {m : ℕ}
    (K : V → Type) [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)]
    (φ : ∀ v, MvPolynomial (MarkParam I T) F →+* K v)
    (e : Col I T ≃ Fin m) (i row : T → I) (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (S : Finset (Fin m → ℕ)) (W : ↥S → MarkSeries I T F Z)
      (c : I → F) (J cut base N factor d j : ℕ),
      (∀ t ∈ S, ∑ k, t k ≤ J) →
      (∀ t ∈ S, ∀ u, u ≤ t → u ∈ S) →
      (∀ t, (W t).layerIntegral c base N factor cut d j) →
      (∀ t h, h ≤ cut → ∀ b ∈ (W t).terms h, ((W t).jet h b).totalDegree ≤ d) →
      let Q := cmShearedSymbol S (cmShearCoordinates F e i row n) W c J cut
      (∀ u, clearsGrid (jetDenominator base N factor cut d j) (Q u)) ∧
      (∀ u, (Q u).totalDegree ≤ cut+d+2*J) ∧
      ∀ (v : V) (A r : ℝ) (a : (Fin m → ℕ) → K v),
      0 ≤ A → 0 ≤ r → r ≤ 1 →
      (∀ t h, ‖φ v ((W t).layer c h)‖ ≤ A * r^h) →
      (∀ t, HasSum (fun h => φ v ((W t).layer c h)) (a t.val)) →
      ∀ u w, ‖cmJetMatrix S a u w - cmJetMatrix S (φ v ∘ Q) u w‖ ≤
        A * B^J * r^(cut+1-2*J) := by
  classical
  let P := cmShearCoordinates F e i row n
  have hg : ∀ t u k, (cmShearCoeff P t u k).totalDegree ≤ 2 * ∑ a, t a := by
    intro t u k
    exact cm_shear_fin_coeff_totalDegree i (n : F)
      (fun a b => X (.inl (.inl (a,b)) : MarkParam I T))
      (fun a => X (.inl (.inr a))) (fun a => X (.inr (row a)))
      (fun a => X (.inl (.inl (row a,0))))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) e t u k
  choose b hb H using fun v => cm_sheared_symbol_bound (Z := Z) P
    (cm_shear_fin_degree _ _ _ _ _ _ _) (cm_shear_fin_one _ _ _ _ _ _ _) (φ v)
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro S W c J cut base N factor d j hJ hS hi hd
  refine ⟨?_,?_,?_⟩
  · intro u
    exact cm_sheared_symbol_clear S P W c J cut u base N factor d j hi
      (fun t k => cm_shear_coordinates_integral F e i row n t.val u k)
  · intro u
    exact cm_sheared_symbol_degree S P W c J cut u d _ hd
      (fun t k => (hg t.val u k).trans (Nat.mul_le_mul_left _ (hJ t.val t.property)))
  · intro v A r a hA hr hr' hw ha u w
    have hle : b v ≤ max 1 B := (hB (Set.mem_range_self v)).trans (le_max_right _ _)
    exact (H v S W c J cut A r a hA hr hr' hJ hS hw ha u w).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hb v)) hle _) hA)
        (pow_nonneg hr _))

end Q484.Signed
