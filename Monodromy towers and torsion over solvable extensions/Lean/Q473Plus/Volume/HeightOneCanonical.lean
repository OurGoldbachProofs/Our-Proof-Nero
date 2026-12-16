import Q473Plus.Volume.MarkedCanonical
import Q473Plus.Volume.PrimeParameter
import Q473Plus.Volume.KaehlerTop

namespace Q473Plus.Volume.Cartier

variable {S : Type} [CommRing S] [IsDomain S] [Algebra ℂ S] [IsLocalRing S]

/-- A chart localized at a boundary prime. Only one boundary parameter
is noninvertible. Transverse coordinates need not vanish there. -/
structure BoundaryPrimeChart (S : Type) [CommRing S] [Algebra ℂ S] [IsLocalRing S]
    (m : ℕ) (den num : S) where
  d : ℕ
  B : Module.Basis (Fin d) S (KaehlerDifferential ℂ S)
  w : Fin d → Fin d → ℕ
  z : Fin d → S
  u : Fin d → Sˣ
  coordinates : ∀ j, KaehlerDifferential.D ℂ S (z j) = B j
  boundary : Finset (Fin d)
  j : Fin d
  parameter : IsLocalRing.maximalIdeal S = Ideal.span {z j}
  fixed : S
  sectionValue : S
  denominator : den = (∏ i ∈ boundary, toricCoordinates w z (fun k => ↑(u k)) i) ^ m
  numerator : num =
    B.det (fun i => KaehlerDifferential.D ℂ S (toricCoordinates w z (fun l => ↑(u l)) i)) ^ m *
      (fixed * sectionValue)
  ray : Ray
  ε : ℚ
  hε : 0 ≤ ε
  chart : MonomialChart ray m ε (z j) fixed
  marked : ray.marked ε → ∃ x : S, z j ∣ x ∧ x ^ m ∣ sectionValue

theorem BoundaryPrimeChart.dvd {m : ℕ} {den num : S}
    (P : BoundaryPrimeChart S m den num) : den ∣ num := by
  let C := P.chart
  have hz := coordinateDerivation_self P.B P.z P.coordinates
  have ho := coordinateDerivation_other P.B P.z P.coordinates
  obtain ⟨k, hk, hd⟩ := fixed_part_from_coordinates P.ray C.v C.e m C.n C.p P.ε
    C.hlen C.he C.hn C.hp (P.z P.j) C.y P.fixed C.coord C.unit C.hc C.hy C.hb
  have ht := local_extension P.ray P.hε m k (P.z P.j) P.fixed P.sectionValue hk hd P.marked
  have unitRest : IsUnit (∏ i ∈ (Finset.univ : Finset (Fin P.d)).erase P.j, P.z i) := by
    have all (s : Finset (Fin P.d)) (h : ∀ i ∈ s, IsUnit (P.z i)) :
        IsUnit (∏ i ∈ s, P.z i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        exact (h i (Finset.mem_insert_self _ _)).mul
          (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))
    exact all _ (fun i hi => other_parameters_units (coordinateDerivation P.B) P.z hz ho P.j P.parameter
      i (Finset.mem_erase.mp hi).1)
  have hprod : (∏ i, P.z i) ^ m ∣ P.fixed * P.sectionValue := by
    rw [← Finset.prod_erase_mul Finset.univ P.z (Finset.mem_univ P.j), mul_pow]
    have hv' : (∏ i ∈ (Finset.univ : Finset (Fin P.d)).erase P.j, P.z i) ^ m ∣ (1 : S) :=
      (unitRest.pow m).dvd
    simpa only [one_mul] using mul_dvd_mul hv' ht
  let x := toricCoordinates P.w P.z (fun k => ↑(P.u k))
  have h := unit_canonical_jacobian (coordinateDerivation P.B) P.w P.z P.u hz ho
  have he := congrArg (fun a : S => a ^ m) h
  simp only [mul_pow] at he
  obtain ⟨y, hy⟩ := hprod
  conv_lhs => rw [P.denominator]
  conv_rhs => rw [P.numerator, top_differential_coefficient, hy, ← mul_assoc, he]
  have hd : (∏ i ∈ P.boundary, x i) ^ m ∣ (∏ i, x i) ^ m := by
    apply pow_dvd_pow_of_dvd
    exact ⟨_, (Finset.prod_mul_prod_compl P.boundary x).symm⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

end Q473Plus.Volume.Cartier
