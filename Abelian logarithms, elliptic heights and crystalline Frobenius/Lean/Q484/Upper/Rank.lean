import Q484.Compression.Diagonal
import Q484.Compression.Projection
import Q484.Compression.Transport
import Q484.Tensor.Index
import Q484.Spectral.EdgeRank

namespace Q484.Upper
open Q484.Compression
set_option maxRecDepth 4096

variable {X Y Z C H L : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype C] [Fintype H] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  [DecidableEq C] [DecidableEq H]

def columnCharge (extra : ℕ) (bad : L → Finset Y) (terms : List (ℂ × List L)) : ℕ :=
  (terms.map fun t => if t.2.isEmpty then extra else 0).sum +
  (terms.map fun t => (t.2.map fun l => (bad l).card).sum).sum

set_option maxHeartbeats 800000 in
/-- Each retained column is transported by the cyclic action. Empty
words pay exactly the dimension added by padding. -/
theorem station_column_charge
    (e : X ↪ Y) (U : Matrix Z X ℂ) (V : Matrix X Z ℂ)
    (hu : U * V = 1) (hv : V * U = 1)
    (F : Matrix (C × H) Y ℂ) (G : Matrix Y (C × H) ℂ) (hF : G * F = 1)
    (B : L → Matrix Z Z ℂ) (σ : L → Equiv.Perm Y) (c : L → ℂ)
    (bad : L → Finset Y)
    (good : ∀ l, ∀ j ∉ bad l, ∃ x z, e x = j ∧ e z = σ l j ∧
      ∀ k, (B l * U) k x = c l * U k z)
    (terms : List (ℂ × List L)) :
    let i := F * (inclusion e * V)
    let p := U * (inclusion e).transpose * G
    let M := fun l => F * Matrix.of (fun a b => if a = σ l b then c l else 0) * G
    (i * station B terms * p - station M terms).rank ≤
      columnCharge (Fintype.card C * Fintype.card H - Fintype.card Z) bad terms := by
  intro i p M
  have hp : p * i = 1 := mode_retraction e U V hu F G hF
  have bound := diagonal_station_rank i p hp B M (fun l => (bad l).card)
    (fun l => mode_rank e U V hv F G (B l) (σ l) (c l) (bad l) (good l)) terms
  rw [rank_projection_sub_one i p hp, Fintype.card_prod] at bound
  exact bound

omit [DecidableEq Z] in
/-- The original register uses the full subgroup and jet index.
The reduced lattice determines the column count in each coset. -/
theorem register_card {T : Type*} [AddCommGroup T] (S W : AddSubgroup T)
    (d n : ℕ) (hZ : Fintype.card Z =
      d * ((S ⊓ W).relIndex S * (S.index * Nat.card ↥(S ⊓ W))) ^ n) :
    Fintype.card Z = d * ((S ⊓ W).relIndex S *
      ((S ⊔ W).index * Nat.card W)) ^ n := by
  rw [hZ, Q484.Tensor.intersection_frequencies S W]

omit [DecidableEq C] [DecidableEq H] in
/-- This is the single-bit input of Spectral.stepCostOfEdges. -/
theorem rank_fraction_of_charge (A : Matrix (C × H) (C × H) ℂ)
    {charge : ℕ} {U : ℝ} (hU : 0 < U) (ha : A.rank ≤ charge)
    (hb : (charge : ℝ) * U ^ 500 ≤ (Fintype.card C : ℝ) * Fintype.card H) :
    (A.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hU 500)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (pow_pos hU 500).le).trans hb

set_option maxHeartbeats 1000000 in
/-- Supply a bit slice using only the action on uncharged columns,
the coset multiplicities, and the numerical boundary budget. -/
theorem mode_station_fraction {T : Type*} [AddCommGroup T] (S W : AddSubgroup T)
    (d n : ℕ) (hZ : Fintype.card Z =
      d * ((S ⊓ W).relIndex S * (S.index * Nat.card ↥(S ⊓ W))) ^ n)
    (e : X ↪ Y) (U : Matrix Z X ℂ) (V : Matrix X Z ℂ)
    (hu : U * V = 1) (hv : V * U = 1)
    (F : Matrix (C × H) Y ℂ) (G : Matrix Y (C × H) ℂ) (hF : G * F = 1)
    (B : L → Matrix Z Z ℂ) (σ : L → Equiv.Perm Y) (c : L → ℂ)
    (bad : L → Finset Y)
    (good : ∀ l, ∀ j ∉ bad l, ∃ x z, e x = j ∧ e z = σ l j ∧
      ∀ k, (B l * U) k x = c l * U k z)
    (terms : List (ℂ × List L)) {u : ℝ} (hu' : 0 < u)
    (budget : (columnCharge (Fintype.card C * Fintype.card H -
      d * ((S ⊓ W).relIndex S * ((S ⊔ W).index * Nat.card W)) ^ n) bad terms : ℝ)
      * u ^ 500 ≤ (Fintype.card C : ℝ) * Fintype.card H) :
    let i := F * (inclusion e * V)
    let p := U * (inclusion e).transpose * G
    let M := fun l => F * Matrix.of (fun a b => if a = σ l b then c l else 0) * G
    ((i * station B terms * p - station M terms).rank : ℝ) ≤
      (Fintype.card C : ℝ) * Fintype.card H * (u^500)⁻¹ := by
  intro i p M
  rw [← register_card (Z := Z) S W d n hZ] at budget
  exact rank_fraction_of_charge _ hu'
    (station_column_charge e U V hu hv F G hF B σ c bad good terms) budget

set_option maxHeartbeats 1000000 in
/-- Mixed letters may carry both a factored correction and a boundary
error. The dimension of the intermediate space counts the former. -/
theorem mixed_station_fraction (i : Matrix (C × H) Z ℂ) (p : Matrix Z (C × H) ℂ)
    (hp : p * i = 1) (B : L → Matrix Z Z ℂ) (M : L → Matrix (C × H) (C × H) ℂ)
    (r : L → ℕ) (D : ∀ l, Matrix (C × H) (Fin (r l)) ℂ)
    (E : ∀ l, Matrix (Fin (r l)) (C × H) ℂ)
    (bad : L → Finset (C × H))
    (good : ∀ l, ∀ j ∉ bad l, ∀ k, (i * B l * p - D l * E l) k j = M l k j)
    (terms : List (ℂ × List L)) {u : ℝ} (hu : 0 < u)
    (budget : (((terms.map fun t => if t.2.isEmpty then
        Fintype.card C * Fintype.card H - Fintype.card Z else 0).sum +
      (terms.map fun t => (t.2.map fun l => r l + (bad l).card).sum).sum : ℕ) : ℝ)
      * u ^ 500 ≤ (Fintype.card C : ℝ) * Fintype.card H) :
    ((i * station B terms * p - station M terms).rank : ℝ) ≤
      (Fintype.card C : ℝ) * Fintype.card H * (u^500)⁻¹ := by
  have letter (l : L) : (i * B l * p - M l).rank ≤ r l + (bad l).card := by
    have hf : (D l * E l).rank ≤ r l :=
      (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (D l))
    have hb := rank_sub_le_bad_card (i * B l * p - D l * E l) (M l) (bad l) (good l)
    have split : i * B l * p - M l =
        D l * E l + (i * B l * p - D l * E l - M l) := by abel
    rw [split]
    exact (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add hf hb)
  have h := diagonal_station_rank i p hp B M (fun l => r l + (bad l).card) letter terms
  rw [rank_projection_sub_one i p hp, Fintype.card_prod] at h
  exact rank_fraction_of_charge _ hu h budget

end Q484.Upper
