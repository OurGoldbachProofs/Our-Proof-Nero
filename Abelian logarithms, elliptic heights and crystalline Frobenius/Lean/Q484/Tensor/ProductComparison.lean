import Q484.Spectral.FullComparison

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
noncomputable section

theorem comparison_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (Y : ι → ℝ) (P : (κ → ℝ) → ℝ) (diam a : ℝ)
    (h : exactComparison (Y ∘ e.symm) P diam a) :
    exactComparison Y (fun X => P (X ∘ e.symm)) diam a := by
  intro Z W b q hq hz hz' hw
  have hn : Z ∘ e.symm ≠ 0 := by
    intro he
    apply hz
    funext i
    simpa using congrFun he (e i)
  have hnorm (X : ι → ℝ) : frob (X ∘ e.symm) = frob X := by
    unfold frob
    exact congrArg Real.sqrt (e.symm.sum_comp (fun i => X i ^ 2))
  have hh := h (Z ∘ e.symm) (W ∘ e.symm) b q hq hn
    (fun i => hz' (e.symm i)) (fun i => hw (e.symm i))
  have hsub : Y ∘ e.symm - Z ∘ e.symm - W ∘ e.symm = (Y - Z - W) ∘ e.symm := rfl
  rw [hsub, hnorm, hnorm, ← Fintype.card_congr e] at hh
  exact hh

variable {Γ : Type*} {Δ : Set (ℝ × ℝ) → ℝ}

/-- The comparison for the diagonal hypergraph array on its actual product basis. -/
def productComparison (G : Γ → WholePlane Δ) : Prop :=
  ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p))
    (D : S → Type) [∀ i, Fintype (D i)] (J : Type) [Fintype J]
    (support : J → Set S) (_ : ∀ j, (support j).Nonempty)
    (A : J → Type) [∀ j, Fintype (A j)] (_ : ∀ j, 0 < Fintype.card (A j))
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j)),
    exactComparison (fun x : ∀ i, D i =>
      if ∃ a : ∀ j, A j, ∀ i j (h : i ∈ support j), read i (x i) j h = a j
      then 1 else 0) (fun X => ⨆ γ, Δ (Set.range p) *
      (log (((G γ).atSites S p hp ap).value D (fun x => (X x : ℂ))) / log 2))
      (sSup (Set.range fun ij : S × S => cartesianLength (p ij.1) (p ij.2)))
      (Δ (Set.range p))

theorem productComparison.full {G : Γ → WholePlane Δ} (h : productComparison G) :
    fullComparison G := by
  intro S _ p hp ap D _ ι _ e J _ support anchor A _ hA read Y hY
  have hr := h S p hp ap D J support (fun j => ⟨_,(anchor j).property⟩) A hA read
  have he : Y ∘ e.symm = fun x : ∀ i, D i =>
      if ∃ a : ∀ j, A j, ∀ i j (hi : i ∈ support j), read i (x i) j hi = a j
      then (1:ℝ) else 0 := by
    funext x
    apply Complex.ofReal_injective
    rw [Function.comp_apply, hY, e.apply_symm_apply]
    by_cases hex : ∃ a : ∀ j, A j, ∀ i j (hi : i ∈ support j), read i (x i) j hi = a j
    · rw [if_pos hex]
      obtain ⟨a,ha⟩ := hex
      rw [Complex.ofReal_one]
      apply Finset.prod_eq_one
      intro j _
      exact if_pos (fun i hi => (ha i j hi).trans (ha _ j (anchor j).property).symm)
    · rw [if_neg hex]
      rw [Complex.ofReal_zero]
      by_contra hne
      apply hex
      refine ⟨fun j => read (anchor j).val (x (anchor j).val) j (anchor j).property, ?_⟩
      intro i j hi
      by_contra hij
      apply hne
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact if_neg (fun h => hij (h i hi))
  rw [← he] at hr
  exact comparison_reindex e Y _ _ _ hr

end
end Q484.Tensor
