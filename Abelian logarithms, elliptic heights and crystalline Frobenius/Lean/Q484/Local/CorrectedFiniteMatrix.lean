import Q484.Local.ReindexCorrection

namespace Q484.Local
open NumberField MvPolynomial

variable {F I D W S T : Type*} [Field F] [NumberField F] [Fintype I]
  [Fintype D] [DecidableEq D] {t c : ℕ}

/-- A common approximant V acts on every frequency and receiving place.
The exceptional rows depend only on the estimating place l. -/
theorem corrected_finite_matrix (e : W → I ≃ Fin t × D)
    (V : Matrix (Fin c) (Fin t) F) (shift : W → S → Matrix I I (MvPolynomial T F))
    (bad : FinitePlace F → Finset (Fin t)) (b M : FinitePlace F → ℝ)
    (B : ℕ) (hm : ∀ l, 0 < M l) (hc : ∀ l, (bad l).card ≤ c)
    (hv : ∀ (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (bad l) c h j - V h j) ≤
      (l ((2 : F) ^ B))⁻¹ / M l) :
    let A := fun (w : W) (u : S) (d : T →₀ ℕ) =>
      ((shift w u).map (fun q => q.coeff d)).submatrix (e w).symm (e w).symm
    (∀ w u d (i j : Fin t × D), i.1 ≠ j.1 → A w u d i j = 0) →
    (∀ (l : FinitePlace F) w u d i k n, l (A w u d (i,k) (i,n)) ≤ M l) →
    (∀ (l : FinitePlace F) w u d i, i ∉ bad l → ∀ k n,
      l (A w u d (i,k) (i,n)) ≤ (2 : ℝ) ^ b l) →
    ∀ (l : FinitePlace F) w u i j (d : T →₀ ℕ),
      l (((shift w u).map (fun q => q.coeff d) *
        reindexedCorrection (e w) V : Matrix I I F) i j) ≤
        max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((t.factorial : F) ^ c))⁻¹) := by
  intro A block hfull hreg l w u i j d
  have hna : IsNonarchimedean l := fun x y => map_add_le_max l x y
  have hi : ∀ z : ℤ, l (z : F) ≤ 1 := by
    intro z
    exact hna.apply_intCast_le_one (by simp) (map_one l) (fun a => l.val.map_neg a)
  rw [reindexedCorrection_mul]
  exact finiteRows l.val hna hi (bad l) (hc l) V (A w u d) (block w u d)
    B (b l) (M l) (hm l) (hv l) (hfull l w u d) (hreg l w u d)
    (e w i).1 (e w j).1 (e w i).2 (e w j).2

end Q484.Local


