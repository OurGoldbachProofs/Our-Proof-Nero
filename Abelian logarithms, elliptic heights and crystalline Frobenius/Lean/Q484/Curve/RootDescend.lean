import Mathlib

namespace Q484.Curve
open Polynomial

theorem rootDescend {F L ι : Type*} [Field F] [IsAlgClosed F] [Field L] [Algebra F L]
    (x : ι → F) (P : (MvPolynomial ι F)[X]) (y : L)
    (hp : P.eval₂ (MvPolynomial.eval₂Hom (algebraMap F L) (algebraMap F L ∘ x)) y = 0)
    (hd : P.derivative.eval₂ (MvPolynomial.eval₂Hom (algebraMap F L)
      (algebraMap F L ∘ x)) y ≠ 0) :
    (∃ b : F, algebraMap F L b = y) ∧
      ∀ Q : (MvPolynomial ι F)[X], ∃ b : F, algebraMap F L b =
        Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap F L) (algebraMap F L ∘ x)) y := by
  classical
  have he : MvPolynomial.eval₂Hom (algebraMap F L) (algebraMap F L ∘ x) =
      (algebraMap F L).comp (MvPolynomial.eval x) := by
    ext <;> simp
  rw [← eval_map,he,← Polynomial.map_map] at hp
  rw [← eval_map,he,← Polynomial.map_map,← derivative_map,← derivative_map] at hd
  have hn : (P.map (MvPolynomial.eval x)).map (algebraMap F L) ≠ 0 := by
    intro h
    apply hd
    rw [h]
    simp
  have hr := (Polynomial.mem_roots hn).mpr (show IsRoot _ y from hp)
  rw [Splits.roots_map (IsAlgClosed.splits _), Multiset.mem_map] at hr
  obtain ⟨b,_,hb⟩ := hr
  refine ⟨⟨b,hb⟩,?_⟩
  intro Q
  refine ⟨(Q.map (MvPolynomial.eval x)).eval b,?_⟩
  rw [← eval_map,he,← Polynomial.map_map,← hb,eval_map_algebraMap,
    aeval_algebraMap_apply_eq_algebraMap_eval]

end Q484.Curve
