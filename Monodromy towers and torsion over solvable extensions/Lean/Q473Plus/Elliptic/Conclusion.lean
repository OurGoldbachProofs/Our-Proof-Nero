import Q473Plus.Elliptic.Principal
import Q473Plus.Elliptic.ResidualStep

noncomputable section
namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact Matrix Filter
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime]

theorem dual_det_one (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]))
    (n : ℕ) (hn : 1 ≤ n) (g : Subgroup.derivedSeries H n) : (dual H n g).det = 1 := by
  change (standard H (g⁻¹).val)ᵀ.det = 1
  rw [Matrix.det_transpose]
  exact det_derived (standard H) n hn (g⁻¹).val (g⁻¹).property

theorem dual_near (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]))
    (n : ℕ) (deep : Subgroup.derivedSeries H n ≤ congruence (standard H) (4 * (p : ℤ_[p])))
    (g : Subgroup.derivedSeries H n) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℤ_[p], dual H n g = 1 + (4 * (p : ℤ_[p])) • X := by
  obtain ⟨X,hX⟩ := deep (show (g⁻¹).val ∈ Subgroup.derivedSeries H n from (g⁻¹).property)
  refine ⟨Xᵀ,?_⟩
  change (standard H (g⁻¹).val)ᵀ = _
  rw [hX, Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul]

theorem elliptic {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (E : LayerCoordinates p (Fin 2) A.Points) [∀ n, Finite (PrimaryTower A p n)] :
    (∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
      (∀ j, Monotone (a j)) ∧ (∀ i, Function.Periodic (b i) 2) ∧
      ∀ᶠ j in atTop, Nonempty (PrimaryTower A p j ≃+ (∀ i, ZMod (p ^ a j i))) ∧
        ∀ i, (a j i : ℚ) = r i * 2^j + b i j) ∧
    Two (fun j => Real.log (Nat.card (PrimaryTower A p j))) := by
  by_cases hz : ∀ j, PrimaryTower A p j = ⊥
  · exact boundary A E (.inl ⟨0,fun j _ => (hz j).trans (hz 0).symm⟩)
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  obtain ⟨v,fixed,hv⟩ := residual_vector A E j hj
  let H := (LayerCoordinates.representation (Gal K) E).range
  have deep := deep_congruence H j v hv fixed
  exact principal_tower A E H rfl (j+4)
    (dual_det_one H (j+4) (by omega)) (dual_near H (j+4) deep)

end Q473Plus.Elliptic.Theta
