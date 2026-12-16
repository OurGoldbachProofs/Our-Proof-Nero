import Q473.Variety.FieldStatements
import Q473Plus.FiniteFromIndex
import Q473Plus.ActualCoordinates
import Q473Plus.RelativeOrder
import Q473Plus.Exact.RealizationIndices

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem word_fields_from_lattices (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : n ≤ r)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (hm : middle.val = (n+1)/2-1)
    (A B : AbelianVariety K)

    (awayA : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    (awayB : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion B, l • x = 0 → x = 0)
    (E : LayerCoordinates p (Fin (2*n)) A.Points)
    (F : LayerCoordinates p (Fin (2*n)) B.Points)
    (f g : (Fin (2*n) → ℤ_[p]) →+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (rangeA : f.range = (planeMap first last middle).range.comap (residueReduction p n))
    (rangeB : g.range = ⊤)
    (S : ℕ → Submodule ℤ_[p] (Matrix (Fin n) (Fin n) ℤ_[p]))
    (eq : ∀ h, S h = weightSL (p : ℤ_[p]) n (r*2^h))
    (ha : ∀ h x, x ∈ integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h ↔
      f x ∈ matrixImages (S h) ((planeMap first last middle).range.comap (residueReduction p n)))
    (hb : ∀ h x, x ∈ integralCoinvariants (LayerCoordinates.representation (Gal K) F).range h ↔
      g x ∈ matrixImages (S h) ⊤) :
    ∀ h, Nat.card (A.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
      Nat.card (B.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h) := by
  obtain ⟨i,j,k,hi,hj,hk,H⟩ := matrix_word p bits period hq cop hu hun hr frac large S eq
  have ei : i = first := Fin.ext (hi.trans hf.symm)
  have ej : j = last := Fin.ext (hj.trans hl.symm)
  have ek : k = middle := Fin.ext (hk.trans hm.symm)
  subst i j k
  intro h
  have tors (X : AbelianVariety K) (k : ℕ) (hk : 0 < k) : Finite (division X.Points k) := by
    obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 X
    exact (X.division_card_eq ι e k hk).1
  letI : Finite (PrimaryTower A p h) := by
    apply finite_from_index A E (tors A) h
    have he : (integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h).toAddSubgroup =
        (matrixImages (S h) ((planeMap first last middle).range.comap (residueReduction p n))).comap f :=
      AddSubgroup.ext (ha h)
    rw [he,AddSubgroup.index_comap,rangeA,(H h).2]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  letI : Finite (PrimaryTower B p h) := by
    apply finite_from_index B F (tors B) h
    have he : (integralCoinvariants (LayerCoordinates.representation (Gal K) F).range h).toAddSubgroup =
        (matrixImages (S h) ⊤).comap g := AddSubgroup.ext (hb h)
    rw [he,AddSubgroup.index_comap,rangeB,AddSubgroup.relIndex_top_right,(H h).1]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  rw [Nat.card_congr (A.fieldTorsionEquiv (solvableLayer K h)).toEquiv,
      Nat.card_congr (B.fieldTorsionEquiv (solvableLayer K h)).toEquiv]
  refine ⟨(field_relative_order A awayA E h f _ _ rangeA (ha h)).trans (H h).2,?_⟩
  rw [field_relative_order B awayB F h g _ _ rangeB (hb h),AddSubgroup.relIndex_top_right]
  exact (H h).1

end Q473Plus


