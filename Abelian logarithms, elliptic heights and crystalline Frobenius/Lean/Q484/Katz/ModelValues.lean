import Q484.Katz.ModelZero

namespace Q484.Katz.ModelData
open Q484.Crystal WeierstrassCurve

variable {F K H : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
  [DecidableEq K] [Algebra F K] [IsUltrametricDist K] [IsAlgClosed K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K] [IsAlgClosed F]
  [NormedAddCommGroup H] [NormedSpace ℂ H] (G : ModelData F K)

theorem good_change {W : WeierstrassCurve K} (h : potentialGood W)
    (e : VariableChange K) : potentialGood (e • W) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d * e⁻¹,?_⟩
  simpa only [← mul_smul, mul_assoc, inv_mul_cancel, mul_one] using hd

def independentValues (F : Type) [Field F] [Algebra F K] (M : Matrix (Fin 2) (Fin 2) K)
    (E₂ : K) : Prop :=
  Transcendental ℚ E₂ ∧
    ∃ (a : Fin 2 → F) (c : Fin 2 → K), ‖algebraMap F K (a 0)‖ = 1 ∧
      a 0 ≠ a 1 ∧ 12 * c 0 = E₂ ∧ AlgebraicIndependent F c ∧
      ∀ i, KatzEigen M (algebraMap F K (a i)) (c i)

theorem short_values (hf : G.formula)
    (hc : ∀ x y, G.family.admissible x y → G.compatible (shortModel x y))
    (cmp : ShortFamily.physical H G.family) {x y : K}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (ho : G.ordinary (shortModel x y)) (hn : scalars (shortModel x y)) :
    independentValues F (G.frobenius (shortModel x y)) (G.value (shortModel x y)) := by
  letI := ho.1
  have hd := (shortModel x y).isUnit_Δ
  rw [shortModel_delta,isUnit_iff_ne_zero] at hd
  have ha : G.family.admissible x y := ⟨hd,hx,hy,ho,(G.scalar_iff _ _).mpr hn⟩
  have tr := G.transported hc
  obtain ⟨hv,u,hu,he⟩ := G.family_slope hf hx hy ho
  obtain ⟨ht,a,c,h₀,hne,hc',ind,eig⟩ :=
    G.family.values tr (G.family.sampling_of_physical tr cmp) ha hv he
  rw [G.family_value] at ht hc'
  exact ⟨ht,a,c,by rw [h₀,hu],hne,hc',ind,eig⟩

theorem normalized_values (hf : G.formula)
    (hc : ∀ x y, G.family.admissible x y → G.compatible (shortModel x y))
    (cmp : ShortFamily.physical H G.family)
    (W : WeierstrassCurve K) [W.IsElliptic] (u : Kˣ)
    (h₁ : IsAlgebraic ℚ W.a₁) (h₂ : IsAlgebraic ℚ W.a₂)
    (h₃ : IsAlgebraic ℚ W.a₃) (h₄ : IsAlgebraic ℚ W.a₄)
    (h₆ : IsAlgebraic ℚ W.a₆) (hu : IsAlgebraic ℚ (u : K))
    (ho : ∀ e : VariableChange K, G.ordinary (e • W))
    (hn : ∀ e : VariableChange K, scalars (e • W)) :
    ∃ (e : VariableChange K) (x y : K), e.u = u ∧ e • W = shortModel x y ∧
      independentValues F (G.frobenius (e • W)) (G.value (e • W)) := by
  obtain ⟨e,x,y,he,eq,hx,hy,_⟩ := normalize_algebraic W u h₁ h₂ h₃ h₄ h₆ hu
  refine ⟨e,x,y,he,eq,?_⟩
  rw [eq]
  exact G.short_values hf hc cmp hx hy (eq ▸ ho e) (eq ▸ hn e)

end Q484.Katz.ModelData
