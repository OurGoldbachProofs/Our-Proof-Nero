import Mathlib

namespace Q484.Crystal
open MvPowerSeries
set_option maxHeartbeats 3200000

theorem trace_transport_degree_zero {σ : Type*} {d : σ →₀ ℕ} (h : d.degree = 0) :
    d = 0 := by
  exact (Finsupp.degree_eq_zero_iff d).mp h

theorem trace_transport_fixed {σ K : Type*} [CommRing K]
    (T : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K) →
      Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (init : ∀ R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K), R.map constantCoeff = 1 → (T R).map constantCoeff = 1)
    (contract : ∀ (R S : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K)) (n : ℕ), 0 < n →
      (∀ d : σ →₀ ℕ, d.degree < n → ∀ i j, coeff d (R i j) = coeff d (S i j)) →
      ∀ d : σ →₀ ℕ, d.degree = n → ∀ i j, coeff d ((T R) i j) = coeff d ((T S) i j)) :
    ∃! R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K), R.map constantCoeff = 1 ∧ R = T R := by
  let A : ℕ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K) :=
    fun n => T^[n] 1
  have step (n : ℕ) : A (n+1) = T (A n) := Function.iterate_succ_apply' T n 1
  have zero (n : ℕ) : (A n).map constantCoeff = 1 := by
    induction n with
    | zero =>
      change (1 : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K)).map constantCoeff = 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply,e]
    | succ n ih => rw [step]; exact init _ ih
  have stable (k : ℕ) (d : σ →₀ ℕ) (hd : d.degree = k) (n : ℕ) (hn : k ≤ n)
      (i j : Fin 2) : coeff d (A k i j) = coeff d (A n i j) := by
    induction k using Nat.strong_induction_on generalizing d n i j with
    | ind k ih =>
      cases k with
      | zero =>
        have e := trace_transport_degree_zero hd
        subst d
        change ((A 0).map constantCoeff) i j = ((A n).map constantCoeff) i j
        rw [zero,zero]
      | succ k =>
        obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
        subst n
        rw [step,step]
        apply contract _ _ (k+1) (by omega) _ d hd i j
        intro a ha u v
        exact (ih a.degree ha a rfl k (by omega) u v).symm.trans
          (ih a.degree ha a rfl m (by omega) u v)
  let R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K) :=
    Matrix.of fun i j => fun d => coeff d (A d.degree i j)
  have eq (d : σ →₀ ℕ) (i j : Fin 2) :
      coeff d (R i j) = coeff d (A d.degree i j) := rfl
  have initR : R.map constantCoeff = 1 := by
    apply Matrix.ext
    intro i j
    change coeff 0 (R i j) = _
    rw [eq,map_zero]
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) (zero 0)
  have fixed : R = T R := by
    apply Matrix.ext
    intro i j
    ext d
    by_cases hd : d.degree = 0
    · have e := trace_transport_degree_zero hd
      subst d
      change (R.map constantCoeff) i j = ((T R).map constantCoeff) i j
      rw [initR,init _ initR]
    · rw [eq,stable d.degree d rfl (d.degree+1) (by omega) i j,step]
      apply contract _ _ d.degree (by omega) _ d rfl i j
      intro a ha u v
      rw [eq]
      exact (stable _ a rfl _ ha.le u v).symm
  refine ⟨R,⟨initR,fixed⟩,?_⟩
  rintro S ⟨s0,hs⟩
  apply Matrix.ext
  intro i j
  ext d
  generalize hd : d.degree = k
  induction k using Nat.strong_induction_on generalizing d i j with
  | ind k ih =>
    by_cases hz : k = 0
    · have e := trace_transport_degree_zero (hd.trans hz)
      subst d
      change (S.map constantCoeff) i j = (R.map constantCoeff) i j
      rw [s0,initR]
    · rw [hs,fixed]
      apply contract _ _ k (by omega) _ d hd i j
      intro a ha u v
      exact ih _ ha u v a rfl

end Q484.Crystal



