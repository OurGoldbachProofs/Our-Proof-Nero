import Q484.Local.DiscOffsetBlock
import Q484.Main.JetControl
import Q484.Local.WeightedLetterIdentity

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Geometry Q484.Readout Q484.Division Q484.Spread Q484.TangentBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} {n l N : ℕ} [NeZero N]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (E : VectorExtension A) {base : fieldSource K ⟶ E.total}
    {ρ : Type} [Fintype ρ] (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (σ : F →ₐ[K] L) (ep : (Fin n → L) → E.ambientPoints L)

def discSectionSeries (H δ : ℝ) (y : E.ambientPoints F)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U) : Prop :=
  ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ δ →
      (receivingPoints E σ y + ep z).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
    ∀ i, let b := fun m => σ (sectionJet C D y hy (C.coord i) m);
         (∀ m, ‖b m‖ * δ ^ (∑ j, m j) ≤ H) ∧
         ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ δ,
           Summable (fun m => ‖b m * ∏ j, z j ^ m j‖) ∧
           sectionValue C.U (C.coord i) (receivingPoints E σ y + ep z).toMul.left (hm z hz) =
             ∑' m, b m * ∏ j, z j ^ m j

theorem discOffsetSeries [CompleteSpace L] (Q : E.ambientPoints F)
    (label : (Fin n → ZMod N) →+ E.ambientPoints F)
    (x y : FullGrid (Fin n) N) (hx : chartKeep C Q label x) (hy : chartKeep C 0 label y)
    (_hxy : x.1 = y.1) (a : L) (v : Fin n → L)
    (zero : ep 0 = 0)
    (marked : receivingPoints E σ (gridBlock Q label x none) =
      receivingPoints E σ (gridBlock 0 label y none) + ep (fun u => a * v u))
    (fixed : ∀ c, x.2.2 c = y.2.2 c)
    {H δ : ℝ} (hd : 0 < δ) (ha : ‖a‖ ≤ 1) (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (h₁ : ∀ j, discSectionSeries E C D σ ep H δ (gridBlock Q label x j) (hx j))
    (h₂ : ∀ j, discSectionSeries E C D σ ep H δ (gridBlock 0 label y j) (hy j))
    (ξ : Fin l → L) (hξ : ‖ξ‖ ≤ δ/2) (j : Option (Fin n)) (t : ρ) :
    ∃ z : L,
      HasSum (fun k => σ (sectionJet C D (gridBlock Q label x j) (hx j) (C.coord t) k) *
        ∏ u, ξ (shiftBlock h j u) ^ k u) z ∧
      HasSum (fun k => σ (sectionJet C D (gridBlock 0 label y j) (hy j) (C.coord t) k) *
        ∏ u, (ξ + discOffset h a v) (shiftBlock h j u) ^ k u) z := by
  let s := fun j u => ξ (shiftBlock h j u)
  let w := fun j u => discOffset h a v (shiftBlock h j u)
  have hs (r) : ‖s r‖ ≤ δ/2 :=
    (pi_norm_le_iff_of_nonneg (half_pos hd).le).mpr
      (fun u => (norm_le_pi_norm ξ (shiftBlock h r u)).trans hξ)
  have hw (r) : ‖w r‖ ≤ δ/2 := by
    refine (pi_norm_le_iff_of_nonneg (half_pos hd).le).mpr ?_
    intro u
    simp only [w, discOffset_block]
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hv u)
    · simpa only [norm_zero] using (half_pos hd).le
  have hsum : ‖s j + w j‖ ≤ δ :=
    (norm_add_le _ _).trans ((add_le_add (hs j) (hw j)).trans_eq (add_halves δ))
  have he := discOffset_receiving h E Q label σ x y a v ep
    (discOffset_marked h E Q label σ x y a v ep zero marked fixed) ξ
    (fun r => add (s r) (w r) ((hs r).trans (half_lt_self hd).le)
      ((hw r).trans (half_lt_self hd).le)) j
  obtain ⟨hm₁,b₁⟩ := h₁ j
  obtain ⟨hm₂,b₂⟩ := h₂ j
  have hsj := (hs j).trans (half_lt_self hd).le
  obtain ⟨sm₁,eq₁⟩ := (b₁ t).2 (s j) hsj
  obtain ⟨sm₂,eq₂⟩ := (b₂ t).2 (s j + w j) hsum
  have same (p q : E.ambientPoints L) (hp : p.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
      (hq : q.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (e : p = q) :
      sectionValue C.U (C.coord t) p.toMul.left hp =
        sectionValue C.U (C.coord t) q.toMul.left hq := by subst q; rfl
  have eq := same _ _ (hm₁ (s j) hsj) (hm₂ (s j + w j) hsum) he
  rw [eq₁, eq₂] at eq
  have second := sm₂.of_norm.hasSum
  rw [← eq] at second
  exact ⟨_, sm₁.of_norm.hasSum, second⟩

end Q484.Local
