import Q484.Smooth.IdealNorm

namespace Q484.PositiveSection

open Q484.Smooth
open scoped NumberField

theorem letterTensorDen {R S K : Type*} [Fintype R] [CommRing S] [CommRing K]
    [Algebra S K] {J : Ideal S} {x : R → K} (h : ∀ r, IdealClears J (x r)) :
    IdealClears (J ^ Fintype.card R) (∏ r, x r) := by
  classical
  suffices ∀ s : Finset R, IdealClears (J ^ s.card) (∏ r ∈ s, x r) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact fun a _ => ⟨a, mul_one _⟩
  | @insert r s hr ih =>
    rw [Finset.card_insert_of_notMem hr, pow_succ', Finset.prod_insert hr]
    exact (h r).mul ih

theorem letterTensorEntries {R K I L : Type*} [Fintype R] [Field K] [NumberField K]
    {J : Ideal (𝓞 K)} {U : R → Matrix I L K} (h : ∀ r i j, IdealClears J (U r i j))
    (i : R → I) (j : R → L) :
    IdealClears (J ^ Fintype.card R) (∏ r, U r (i r) (j r)) :=
  letterTensorDen (fun r => h r (i r) (j r))

theorem letterTensorDenNorm (R : Type*) [Fintype R] {K : Type*} [Field K] [NumberField K]
    (J : Ideal (𝓞 K)) :
    normalizedLogNorm (J ^ Fintype.card R) =
      (Fintype.card R : ℝ) * normalizedLogNorm J := by
  unfold normalizedLogNorm
  rw [map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc]

end Q484.PositiveSection
