import Q484.Division.CoordinateField
import Q484.Division.GoodModel
import Q484.Division.Basic
import Q484.Division.Exceptions
import Q484.Division.EtaleIndex
import Q484.Division.Milne

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

/-- Milne (1986), Cor. 20.8, p. 147, on the open U with n inverted.
We use the local-ring consequence of étaleness of the normalization in
the field of the coordinates of all solutions of [n]y = P. Stalks are
localizations of the integer rings at the corresponding primes. -/
def milneNormalization (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [IsGalois K Ω] (A : AbelianVariety K) : Prop :=
  ∀ (U : (Spec (.of (𝓞 K))).Opens), GoodModel A U →
    ∀ P : A.points, ∀ n : ℕ, 0 < n →
    ∀ D : IntermediateField K Ω, ∀ [NumberField D],
      D = IntermediateField.adjoin K
        (fiberCoordinates A.variety n (A.extend Ω P)) →
      ∀ (v : Ideal (𝓞 K)) [hv : v.IsMaximal],
        (⟨v, inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∈ basePrimes U → (n : 𝓞 K) ∉ v →
        ∀ (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v],
          let := Localization.AtPrime.algebraOfLiesOver v w
          Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w)

theorem finite_good_set {U : (Spec (.of (𝓞 K))).Opens} (M : GoodModel A U) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), ∀ hv : v.IsMaximal,
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        (⟨v, inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∈ basePrimes U := by
  obtain ⟨a, ha, hU⟩ := basic_open_inside (basePrimes U) (goodModel_open_nonempty M)
  obtain ⟨S, hs, h⟩ := finite_prime_exceptions a ha
  exact ⟨S, hs, fun q hq hn v hv hqv => hU v inferInstance (h q hq hn v hv hqv)⟩

theorem prime_to_level {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hd : q ∉ n.primeFactors)
    (v : Ideal (𝓞 K)) (hvq : v.LiesOver (Ideal.span {(q : ℤ)})) : (n : 𝓞 K) ∉ v := by
  intro hv
  have h : (n : ℤ) ∈ Ideal.span {(q : ℤ)} := by
    rw [hvq.1]
    change algebraMap ℤ (𝓞 K) (n : ℤ) ∈ v
    rwa [map_natCast]
  have hdiv : (q : ℤ) ∣ (n : ℤ) := Ideal.mem_span_singleton.mp h
  exact hd (Nat.mem_primeFactors.mpr ⟨hq, by exact_mod_cast hdiv, hn.ne'⟩)

/-- One finite set suffices simultaneously for every rational marking and
every positive level. The ambient field is an algebraic closure. -/
theorem milneMarkedField_of_normalization
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    (A : AbelianVariety K) (hg : milneGoodModel A) (het : milneNormalization Ω A) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ P : A.points, milneMarkedField (A := A) Ω P S := by
  obtain ⟨U, ⟨M⟩⟩ := hg
  obtain ⟨S, hS, hs⟩ := finite_good_set M
  refine ⟨S, hS, ?_⟩
  intro P n hn Q hQ D _ hD q hq hex v hv hvq w hw hwv
  have he : D = IntermediateField.adjoin K (fiberCoordinates A.variety n (A.extend Ω P)) := by
    change n • Q = A.extend Ω P at hQ
    rw [hD, markedField_eq_adjoin, hQ]
  have hU := hs q hq (fun h => hex (Finset.mem_union_left _ h)) v hv hvq
  have hi := prime_to_level hn hq (fun h => hex (Finset.mem_union_right _ h)) v hvq
  exact ramificationIdx_one_of_formallyEtale v w (het U M P n hn D he v hU hi w)

end Q484.Division

