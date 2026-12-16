import Q484.Local.PlaceIndex
import Q484.Local.PlaceEmbedding
import Q484.Local.ReceiveScale
import Q484.Local.DualReceiving

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Main Q484.Readout
open NumberField IsDedekindDomain Filter Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Local

private theorem unionFraction {T : Type} [Fintype T] [DecidableEq T]
    {s t : Finset T} {q : ℕ}
    (h : s.card * (2*q) ≤ Fintype.card T ∧ t.card * (2*q) ≤ Fintype.card T) :
    (s ∪ t).card * q ≤ Fintype.card T := by
  have hc := Nat.mul_le_mul_right q (Finset.card_union_le s t)
  rw [add_mul] at hc
  obtain ⟨hs,ht⟩ := h
  rw [mul_left_comm] at hs ht
  omega

set_option maxHeartbeats 3200000 in
theorem dualPlaceTests {K Ω L : Type} [Field K] [NumberField K] [Field Ω]
    [CharZero Ω] [Algebra K Ω] [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [IsAlgClosed L] [IsUltrametricDist L] (p : ℕ) [hp : Fact p.Prime]
    (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (Z : E.total.left.Opens) {J : Type} (Y : J → Γ(E.total.left,Z)) (B : ℝ)
    (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    (k : ℕ) (m : ℕ → ℕ) (F : ℕ → IntermediateField K Ω)
    (R : ∀ r, fieldRows E.total (F r))
    (lab : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (F r))
    (rows : receivingRows E e v Z Y B k m F R lab) :
    ∃ C : ℕ, ∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)] [NumberField (F r)]
      [FiniteDimensional K (F r)],
      ∃ σ : ↥(primesOverFinset place (𝓞 (F r))) → (F r →ₐ[K] L),
      (∀ w a, ‖σ w a‖ = ‖algebraMap (F r) (receiveField (F r) p place w) a‖) ∧
      (∀ w : ↥(receivingPlaces (F r) place), ∀ a : F r,
        let t := (receivingIndex (F r) place).symm w
        w.val a = ‖σ t a‖ ^ (ballWeight p (vPrime (NeZero.ne place) t) *
          (Module.finrank ℚ (F r) : ℝ))) ∧
      ∀ d q : ℕ, d * (n+1) * 2 * C * q ≤ (m r ^ k)^2 →
      ∀ (w : ↥(receivingPlaces (F r) place)) (x : Fin d → FullGrid (Fin n) (m r ^ k)),
      ((univ.filter fun a : Fin d × Option (Fin n) → Fin n → ZMod (m r ^ k) =>
        ¬ receivingGood E Z Y B (R r) (lab r) (σ ((receivingIndex (F r) place).symm w))
          (e ((((m r ^ k : ℕ) : L))⁻¹ • v))
          (x + orderedTorsionEmbed (Fin n) (m r ^ k) d a)) ∪
      (univ.filter fun a : Fin d × Option (Fin n) → Fin n → ZMod (m r ^ k) =>
        ¬ receivingGood E Z Y B 0 (lab r) (σ ((receivingIndex (F r) place).symm w))
          0
          (x + orderedTorsionEmbed (Fin n) (m r ^ k) d a))).card * q ≤
        Fintype.card (Fin d × Option (Fin n) → Fin n → ZMod (m r ^ k)) := by
  obtain ⟨C,h⟩ := dualReceivingFraction E Z Y B e v k m F R lab rows
  refine ⟨C * 2, ?_⟩
  filter_upwards [h] with r hr
  intro inst field fin
  obtain ⟨σ,_,hs⟩ := placeEmbedding K (F r) L p hn place heq
  refine ⟨σ,hs,?_,?_⟩
  · intro w a t
    rw [hs]
    exact (congrArg (fun z : FinitePlace (F r) => z a)
      (receivingIndex_val (F r) place w)).symm.trans (receive_scale (F r) p place t a)

  · intro d q hq w x
    have hh : d * (n+1) * 2 * C * (2*q) ≤ (m r ^ k)^2 := by
      simpa only [mul_assoc] using hq
    exact unionFraction (hr (σ ((receivingIndex (F r) place).symm w)) d (2*q) hh x)

end Q484.Local

