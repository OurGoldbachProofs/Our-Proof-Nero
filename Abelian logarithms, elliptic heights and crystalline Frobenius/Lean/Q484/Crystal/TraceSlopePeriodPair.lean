import Q484.Crystal.TracePeriodPair
import Q484.Crystal.TraceSlopeComplex
import Q484.Crystal.TracePeriodVector

namespace Q484.Crystal
open IsLocalRing
open scoped PeriodPair
set_option maxHeartbeats 2400000

theorem trace_slope_period_pair {R K : Type*} [CommRing R] [IsLocalRing R]
    [NormedField K] [CharZero K] 
    [DecidableEq (ResidueField (PowerSeries R))]
    (i : R →+* K) (hi : ∀ r, ‖i r‖ ≤ 1) (j : PowerSeries K →+* ℂ)
    (W : WeierstrassCurve.Affine (ResidueField (PowerSeries R))) [W.IsElliptic]
    (N : ℕ) (positive : 0 < N) (unit : IsUnit (N : PowerSeries R))
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (x y : W.Point → PowerSeries R)
    (red : ∀ P, N • P = 0 → P ≠ 0 → residue _ (x P) = affineCoords W P false)
    (E : WeierstrassCurve.Affine ℂ) (a₁ a₃ b₂ : PowerSeries R)
    (e₁ : E.a₁ = j (a₁.map i)) (e₃ : E.a₃ = j (a₃.map i)) (e₂ : E.b₂ = j (b₂.map i))
    (L : PeriodPair) (ζ : ℂ → ℂ) (z : W.Point → ℂ)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → ℘[L] (z P) = j ((x P).map i) + E.b₂/12)
    (hy : ∀ P, N • P = 0 → P ≠ 0 →
      ℘'[L] (z P) = 2*j ((y P).map i) + E.a₁*j ((x P).map i) + E.a₃)
    (add : ∀ P Q, N • P = 0 → N • Q = 0 → z P + z Q - z (P+Q) ∈ L.lattice)
    (mem : ∀ P, N • P = 0 → P ≠ 0 → z P ∉ L.lattice)
    (dz : ∀ u ∉ L.lattice, HasDerivAt ζ (-℘[L] u) u)
    (secant : ∀ u ∉ L.lattice, ∀ w ∉ L.lattice, ℘[L] u ≠ ℘[L] w →
      ℘[L] (u+w) = ((℘'[L] u-℘'[L] w)/(2*(℘[L] u-℘[L] w)))^2 - ℘[L] u - ℘[L] w)
    (ez : ∀ u ∉ L.lattice, ζ (-u) = -ζ u) :
    ∃ (η : L.lattice.toAddSubgroup →+ ℂ) (t : W.Point → ℂ),
      (∀ u ∉ L.lattice, ∀ w : L.lattice.toAddSubgroup, ζ (u+w.val) = ζ u + η w) ∧
      (∀ P, N • P = 0 → ∃ w : L.lattice.toAddSubgroup,
        w.val = N • z P ∧ (N : ℂ) * t P = η w) ∧
      ∀ T, N • T = 0 → T ≠ 0 →
        ∃ U v V : PowerSeries K, j U = ℘'[L] (z T) ∧ j v = t T - ζ (z T) ∧ j V = ℘[L] (z T) ∧
          ∀ n : ℕ, ‖U.coeff n‖ ≤ 1 ∧ ‖v.coeff n‖ ≤ ‖(2 : K)⁻¹‖ ∧
            ‖V.coeff n‖ ≤ ‖(12 : K)⁻¹‖ := by
  obtain ⟨η,quasi⟩ := trace_period_quasi L ζ dz
  obtain ⟨t,ht,period⟩ := trace_period_vector N positive L.lattice.toAddSubgroup η z add
  refine ⟨η,t,quasi,ht,?_⟩
  intro T hT nz
  refine trace_slope_complex i hi j W N positive unit card x y red E a₁ a₃ b₂ e₁ e₃ e₂
    ℘[L] ℘'[L] ζ z t hx hy L.lattice.toAddSubgroup η period
    (fun P hp np => quasi _ (mem P hp np)) L.g₂ L.g₃ L.latticeᶜ mem
    L.derivWeierstrassP_sq (trace_period_dx L) (trace_period_dy L) dz ?_
    L.isClosed_lattice.isOpen_compl ?_ ?_ (fun u _ => L.weierstrassP_neg u)
    (fun u _ => L.derivWeierstrassP_neg u) ez
    (fun u _ w => L.weierstrassP_add_coe u ⟨w.val,w.property⟩) T hT nz
  · intro u hu w hw h
    refine ⟨?_,secant u hu w hw h⟩
    intro hm
    apply h
    have e : ℘[L] (-w+(u+w)) = ℘[L] (-w) := L.weierstrassP_add_coe (-w) ⟨_,hm⟩
    rwa [show -w+(u+w) = u by ring,L.weierstrassP_neg] at e
  · rw [compl_compl]
    exact countable_of_Lindelof_of_discrete (X := L.lattice)
  · intro u hu h
    exact hu (by simpa using L.lattice.neg_mem h)

noncomputable def tracePeriodOdd (ζ : ℂ → ℂ) (z : ℂ) : ℂ := (ζ z - ζ (-z))/2

theorem trace_period_odd (ζ : ℂ → ℂ) (z : ℂ) :
    tracePeriodOdd ζ (-z) = -tracePeriodOdd ζ z := by
  unfold tracePeriodOdd
  rw [neg_neg]
  ring

theorem trace_period_odd_deriv (L : PeriodPair) (ζ : ℂ → ℂ)
    (dz : ∀ u ∉ L.lattice, HasDerivAt ζ (-℘[L] u) u) (u : ℂ) (hu : u ∉ L.lattice) :
    HasDerivAt (tracePeriodOdd ζ) (-℘[L] u) u := by
  have hn : -u ∉ L.lattice := fun h => hu (by simpa using L.lattice.neg_mem h)
  have h := ((dz u hu).sub ((dz (-u) hn).comp u (hasDerivAt_id' u).neg)).div_const 2
  rw [L.weierstrassP_neg,show (-℘[L] u - -℘[L] u * -1)/2 = -℘[L] u by ring] at h
  exact h

theorem trace_slope_period_primitive {R K : Type*} [CommRing R] [IsLocalRing R]
    [NormedField K] [CharZero K] 
    [DecidableEq (ResidueField (PowerSeries R))]
    (i : R →+* K) (hi : ∀ r, ‖i r‖ ≤ 1) (j : PowerSeries K →+* ℂ)
    (W : WeierstrassCurve.Affine (ResidueField (PowerSeries R))) [W.IsElliptic]
    (N : ℕ) (positive : 0 < N) (unit : IsUnit (N : PowerSeries R))
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (x y : W.Point → PowerSeries R)
    (red : ∀ P, N • P = 0 → P ≠ 0 → residue _ (x P) = affineCoords W P false)
    (E : WeierstrassCurve.Affine ℂ) (a₁ a₃ b₂ : PowerSeries R)
    (e₁ : E.a₁ = j (a₁.map i)) (e₃ : E.a₃ = j (a₃.map i)) (e₂ : E.b₂ = j (b₂.map i))
    (L : PeriodPair) (ζ : ℂ → ℂ) (z : W.Point → ℂ)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → ℘[L] (z P) = j ((x P).map i) + E.b₂/12)
    (hy : ∀ P, N • P = 0 → P ≠ 0 →
      ℘'[L] (z P) = 2*j ((y P).map i) + E.a₁*j ((x P).map i) + E.a₃)
    (add : ∀ P Q, N • P = 0 → N • Q = 0 → z P + z Q - z (P+Q) ∈ L.lattice)
    (mem : ∀ P, N • P = 0 → P ≠ 0 → z P ∉ L.lattice)
    (dz : ∀ u ∉ L.lattice, HasDerivAt ζ (-℘[L] u) u)
    (secant : ∀ u ∉ L.lattice, ∀ w ∉ L.lattice, ℘[L] u ≠ ℘[L] w →
      ℘[L] (u+w) = ((℘'[L] u-℘'[L] w)/(2*(℘[L] u-℘[L] w)))^2 - ℘[L] u - ℘[L] w) :
    ∃ (η : L.lattice.toAddSubgroup →+ ℂ) (t : W.Point → ℂ),
      (∀ u ∉ L.lattice, ∀ w : L.lattice.toAddSubgroup, tracePeriodOdd ζ (u+w.val) = tracePeriodOdd ζ u + η w) ∧
      (∀ P, N • P = 0 → ∃ w : L.lattice.toAddSubgroup,
        w.val = N • z P ∧ (N : ℂ) * t P = η w) ∧
      ∀ T, N • T = 0 → T ≠ 0 →
        ∃ U v V : PowerSeries K, j U = ℘'[L] (z T) ∧ j v = t T - tracePeriodOdd ζ (z T) ∧ j V = ℘[L] (z T) ∧
          ∀ n : ℕ, ‖U.coeff n‖ ≤ 1 ∧ ‖v.coeff n‖ ≤ ‖(2 : K)⁻¹‖ ∧
            ‖V.coeff n‖ ≤ ‖(12 : K)⁻¹‖ := by
  exact trace_slope_period_pair i hi j W N positive unit card x y red E a₁ a₃ b₂ e₁ e₃ e₂
    L (tracePeriodOdd ζ) z hx hy add mem (trace_period_odd_deriv L ζ dz) secant
    (fun u _ => trace_period_odd ζ u)

end Q484.Crystal
