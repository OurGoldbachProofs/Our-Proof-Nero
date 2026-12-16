import Q484.HeightGrid.NodesCost
import Q484.General.Clear

namespace Q484.HeightGrid
open NumberField Q484.Crystal MvPolynomial
open scoped NumberField

theorem fixed_grid_denominator {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) :
    ∃ b : ℕ, 0 < b ∧ ∀ (F : Type) [Field F] [NumberField F] (w : Word I J r),
      clearsGrid b (coefficients row col r f a F w) := by
  let p := markedJet row col (2*r)
    (fun j => (((Sum.elim a (0 : I → ℤ) j) : ℤ) : ℚ)) (rename Sum.inl f)
  let T : Matrix (Word I J r) (Word I J r) (MvPolynomial (MarkParam I J) ℚ) :=
    Matrix.of fun w _ => p w
  obtain ⟨b, L, hb, hL⟩ := Q484.General.clear_matrix T
  refine ⟨b, hb, ?_⟩
  intro F _ _ w
  refine ⟨MvPolynomial.map (Int.castRingHom (𝓞 F)) (L w w), ?_⟩
  have e : (algebraMap ℚ F).comp (Int.castRingHom ℚ) =
      (algebraMap (𝓞 F) F).comp (Int.castRingHom (𝓞 F)) := by
    ext <;> simp
  have h := congrArg (MvPolynomial.map (algebraMap ℚ F)) (hL w w)
  rw [map_map, e, map_nsmul, nsmul_eq_mul] at h
  rw [map_map, map_natCast]
  exact h.symm

noncomputable def gridDenominator {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) : ℕ :=
  (fixed_grid_denominator row col r f a).choose

end Q484.HeightGrid

