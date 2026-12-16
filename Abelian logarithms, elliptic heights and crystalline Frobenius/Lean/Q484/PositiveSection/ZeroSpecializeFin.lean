import Q484.PositiveSection.ZeroSpecialize
import Q484.Local.DiscReceivingRate
import Q484.Smooth.JetLayers

namespace Q484.PositiveSection
open MvPolynomial NumberField Q484.Smooth
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [NumberField F]

theorem zeroSpecializeFin (v : FinitePlace F)
    (p : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) {B : ℝ}
    (hb : 0 ≤ B) (hp : ∀ m, v (p.coeff m) ≤ B) (j : Fin n →₀ ℕ) :
    v ((zeroSpecialize p).coeff j) ≤ B := by
  rw [zeroSpecialize_coeff]
  suffices ∀ s : Finset ((Fin n ⊕ (Fin n × Fin n)) →₀ ℕ),
      v (∑ m ∈ s, if zeroSpecializeKeep m j then p.coeff m else 0) ≤ B from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert m s hm ih =>
    rw [Finset.sum_insert hm]
    refine (map_add_le_max v _ _).trans (max_le ?_ ih)
    split
    · exact hp m
    · simpa using hb

theorem zeroSpecializeReceive {W X U : Type*} {l order : ℕ}
    (v : W → FinitePlace F)
    (jet : U → X → (Fin l → ℕ) → MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F)
    (r : FinitePlace F → ℝ) {Good : (W → X → Prop) → Prop}
    (receive : ∀ accept : W → X → Prop, Good accept →
      ∀ w x, accept w x → ∀ u, ∀ j ∈ jetIndices l order, ∀ m,
        v w ((jet u x j).coeff m) ≤ Real.exp (r (v w))) :
    ∀ accept : W → X → Prop, Good accept →
      ∀ w x, accept w x → ∀ u, ∀ j ∈ jetIndices l order, ∀ m,
        v w ((zeroSpecialize (jet u x j)).coeff m) ≤ Real.exp (r (v w)) := by
  intro accept ha w x hx u j hj
  exact zeroSpecializeFin (v w) _ (Real.exp_pos _).le (receive accept ha w x hx u j hj)

end Q484.PositiveSection

#print axioms Q484.PositiveSection.zeroSpecializeFin
#print axioms Q484.PositiveSection.zeroSpecializeReceive
