import Q484.Curve.IndependentFrame
import Q484.Local.SeparateSections

namespace Q484.Curve

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R] {g : ℕ}

theorem tangent_derivation_specialize (D : Fin g → Derivation F R R)
    (ev : R →ₐ[F] F) (w : Fin g → F) :
    ∃ v : R →ₐ[F] DualNumber F, (∀ x, (v x).fst = ev x) ∧
      ∀ x, (v x).snd = ∑ i, w i * ev (D i x) := by
  let δ : R → F := fun x => ∑ i, w i * ev (D i x)
  have hd (x y : R) : δ (x*y) = ev x * δ y + δ x * ev y := by
    simp only [δ, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let v : R →ₐ[F] DualNumber F :=
    { toFun := fun x => (ev x,δ x)
      map_zero' := TrivSqZeroExt.ext (map_zero ev) (show δ 0 = 0 by simp [δ])
      map_one' := TrivSqZeroExt.ext (map_one ev) (show δ 1 = 0 by simp [δ])
      map_add' := fun x y => TrivSqZeroExt.ext (map_add ev x y)
        (show δ (x+y) = δ x + δ y by simp [δ,mul_add,Finset.sum_add_distrib])
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul ev x y) (hd x y)
      commutes' := fun c => TrivSqZeroExt.ext (ev.commutes c)
        (show δ (algebraMap F R c) = 0 by simp [δ]) }
  exact ⟨v,fun _ => rfl,fun _ => rfl⟩

variable [CharZero F] [IsDomain R] [Algebra.FiniteType F R]

theorem tangent_specialize (t : Fin g → R) (ht : AlgebraicIndependent F t) :
    ∃ s : R, s ≠ 0 ∧ ∀ ev : R →ₐ[F] F, ev s ≠ 0 → ∀ w : Fin g → F,
      ∃ v : R →ₐ[F] DualNumber F, (∀ x, (v x).fst = ev x) ∧ ∀ j, (v (t j)).snd = w j := by
  obtain ⟨s,hs,D,hD⟩ := independent_frame t ht
  refine ⟨s,hs,fun ev he w => ?_⟩
  obtain ⟨v,hv,h⟩ := tangent_derivation_specialize D ev (fun i => w i / ev s)
  refine ⟨v,hv,fun j => ?_⟩
  rw [h, Finset.sum_eq_single j]
  · simp [hD, div_mul_cancel₀ _ he]
  · intro i _ hij
    simp [hD,hij]
  · simp

theorem tangent_specialize_exists [IsAlgClosed F] (t : Fin g → R)
    (ht : AlgebraicIndependent F t) :
    ∃ ev : R →ₐ[F] F, ∀ w : Fin g → F, ∃ v : R →ₐ[F] DualNumber F,
      (∀ x, (v x).fst = ev x) ∧ ∀ j, (v (t j)).snd = w j := by
  obtain ⟨s,hs,h⟩ := tangent_specialize t ht
  have hex : ∃ ev : R →ₐ[F] F, ev s ≠ 0 := by
    by_contra! hn
    exact hs (Q484.Local.separateSections (K := F) (fun ev => (hn ev).trans (map_zero ev).symm))
  obtain ⟨ev,he⟩ := hex
  exact ⟨ev,h ev he⟩

end Q484.Curve
